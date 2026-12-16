#!/usr/bin/env python3
"""Regenerate the syntax-tag views and the nominal equality dispatcher."""

# pyright: strict

import re
from argparse import ArgumentParser
from collections import defaultdict
from collections.abc import Callable, Iterator, Sequence
from pathlib import Path
from typing import Literal, TypeAlias, TypeVar

T = TypeVar("T")
R = TypeVar("R")
FieldTypes: TypeAlias = tuple[str, ...]
ParsedEquality: TypeAlias = Literal["Nothing", "Refl"] | tuple[str, str, str, "ParsedEquality"]


def shape(items: Sequence[T], leaf: Callable[[T], R], fork: Callable[[R, R], R]) -> R:
    if len(items) == 1:
        return leaf(items[0])
    middle = len(items) // 2
    return fork(shape(items[:middle], leaf, fork), shape(items[middle:], leaf, fork))


def paths(length: int) -> list[str]:
    return shape(list(range(length)), lambda _: ["SynTagHere"], lambda l, r: [
        *["SynTagLeft (" + p + ")" for p in l],
        *["SynTagRight (" + p + ")" for p in r],
    ])


def tree(tags: Sequence[str]) -> str:
    return shape(tags, lambda t: f"(SynTagLeaf ({t}))", lambda l, r: f"(SynTagFork {l} {r})")


def parse_eq(tokens: Iterator[str]) -> ParsedEquality:
    t = next(tokens)
    if t == "Nothing":
        return t
    if t == "Just":
        assert next(tokens) == "Refl"
        return "Refl"
    assert t == "case"
    cmp, x, y = next(tokens), next(tokens), next(tokens)
    assert next(tokens) == "of"
    results: dict[str, ParsedEquality] = {}
    for _ in range(2):
        branch = next(tokens)
        if branch == "Just":
            assert next(tokens) == "Refl"
        else:
            assert branch == "Nothing"
        assert next(tokens) == "->"
        results[branch] = parse_eq(tokens)
    assert set(results) == {"Just", "Nothing"} and results["Nothing"] == "Nothing"
    return cmp, x, y, results["Just"]


def take_order(clause: str, left: Sequence[str], right: Sequence[str]) -> list[str]:
    tokens = iter(clause.split())
    parsed = parse_eq(tokens)
    assert next(tokens, None) is None
    comparators: list[str] = []
    for x, y in zip(left, right, strict=True):
        assert isinstance(parsed, tuple)
        name, actual_l, actual_r, parsed = parsed
        assert (actual_l, actual_r) == (x, y)
        comparators.append(name)
    assert parsed == "Refl"
    return comparators


FIELD_COMPARATORS: dict[FieldTypes, tuple[str, ...]] = {
    (): (),
    ("(List PrimLit)",): ("eqPrimKeys",),
    ("ExistsFlag",): ("eqExistsFlag",),
    ("IntWidth",): ("eqIntWidth",),
    ("IntWidth", "PrimOp1"): ("eqIntWidth", "eqPrimOp1"),
    ("IntWidth", "PrimOp2"): ("eqIntWidth", "eqPrimOp2"),
    ("LevityVal",): ("eqLevityVal",),
    ("MatchFlag",): ("eqMatchFlag",),
    ("Nat",): ("eqNatMaybe",),
    ("Nat", "Nat"): ("eqNatMaybe", "eqNatMaybe"),
    ("Nat", "Nat", "(List SlotTag)"): ("eqNatMaybe", "eqNatMaybe", "eqTags"),
    ("PrimLit",): ("eqPrimLit",),
    ("PrimTy",): ("eqPrimTy",),
    ("ScalarRep",): ("eqScalarRep",),
    ("SizeSort",): ("eqSizeSort",),
    ("SizeSort", "Nat"): ("eqSizeSort", "eqNatMaybe"),
    ("SortTyCon",): ("eqSortTyCon",),
    ("TermMode",): ("eqTermMode",),
    ("TermMode", "RetVis"): ("eqTermMode", "eqRetVis"),
    ("TermMode", "RetVis", "RetVis"): ("eqTermMode", "eqRetVis", "eqRetVis"),
}

MARKER = "-- | Decide equality of syntax constructor tags."
STATEMENT = "eqSynTag :: foreach (a :: SynTag) (b :: SynTag) -> Maybe (a :~: b)"
BEGIN = "-- BEGIN GENERATED TAG EQUALITY\n"
END = "-- END GENERATED TAG EQUALITY\n"


def inventory(source: str) -> tuple[dict[FieldTypes, list[str]], dict[str, FieldTypes]]:
    data = source.split("\ndata SynTag\n", 1)[1]
    groups: defaultdict[FieldTypes, list[str]] = defaultdict(list)
    fields_by_name: dict[str, FieldTypes] = {}
    for row in data.splitlines():
        m = re.fullmatch(r"    [=|] (\w+)(.*)", row)
        if m is None:
            break
        fields = tuple(re.findall(r"\([^()]+\)|\w+", m[2]))
        assert m[1] not in fields_by_name, m[1]
        groups[fields].append(m[1])
        fields_by_name[m[1]] = fields
    assert fields_by_name and set(groups) == set(FIELD_COMPARATORS), sorted(groups)
    return groups, fields_by_name


def audit_stock(old_source: str, fields_by_name: dict[str, FieldTypes]) -> None:
    """Check constructor coverage and argument order against the original equations."""
    _, old_fields = inventory(old_source)
    assert old_fields == fields_by_name
    old_body = old_source.split(MARKER, 1)[1].split("-- | Embed 'Kind' into 'Tm4'.", 1)[0]
    assert old_body.startswith("\n" + STATEMENT + "\n") and old_body.endswith("eqSynTag _ _ = Nothing\n\n")
    seen: set[str] = set()
    for m in re.finditer(r"^eqSynTag (.*?)\s*=\s*(.*?)(?=^eqSynTag |\Z)", old_body[len(STATEMENT) + 2:], re.M | re.S):
        lhs, rhs = m[1].strip(), m[2].strip()
        if lhs == "_ _":
            assert rhs == "Nothing"
            continue
        nullary = re.fullmatch(r"(\w+) \1", lhs)
        if nullary:
            tag = nullary[1]
            assert fields_by_name[tag] == () and rhs == "Just Refl"
            comparators = ()
        else:
            matches = re.fullmatch(r"\((\w+) ([^)]*)\) \(\1 ([^)]*)\)", lhs)
            assert matches is not None, lhs
            tag = matches[1]
            comparators = tuple(take_order(rhs, matches[2].split(), matches[3].split()))
        assert tag not in seen and comparators == FIELD_COMPARATORS[fields_by_name[tag]], tag
        seen.add(tag)
    assert seen == set(fields_by_name)


def applied(tag: str, parameters: Sequence[str]) -> str:
    return " ".join((tag, *parameters))


def field_checks(
    comparators: Sequence[str],
    left_names: Sequence[str],
    right_names: Sequence[str],
    result: str,
    indent: str,
) -> Iterator[str]:
    for cmp, x, y in zip(comparators, left_names, right_names, strict=True):
        yield f"{indent}case {cmp} {x} {y} of"
        yield f"{indent}    Nothing -> Nothing"
        yield f"{indent}    Just Refl ->"
        indent += "        "
    yield f"{indent}{result}"


def render(groups: dict[FieldTypes, list[str]]) -> str:
    aliases: list[str] = []
    views: list[str] = []
    right_dispatch: list[str] = []
    left_dispatch: list[str] = []
    helpers: list[str] = []
    for fields, names in sorted(groups.items()):
        suffix = "".join(re.sub(r"\W", "", f) for f in fields) or "Nullary"
        view = f"SynTagView{suffix}"
        compare = f"compareSynTag{suffix}"
        alias = f"SynTags{suffix}"
        l = [f"p{i}" for i in range(len(fields))]
        r = [f"q{i}" for i in range(len(fields))]
        retained_type = [f"Is {name}" for name in l]
        left_fields = [f"(Is {name})" for name in l]
        right_fields = [f"(Is {name})" for name in r]
        common_path: Sequence[str | None] = [None]
        t = "(" + applied(names[0], l) + ")"
        if len(names) > 1:
            alias_with_params = " ".join((alias, *l))
            aliases.extend((f"type {alias_with_params} = {tree([applied(n, l) for n in names])}", ""))
            path_ty = f"SynTagPath ({alias_with_params}) t"
            retained_type.append(path_ty)
            common_path = paths(len(names))
            t = "t"
        telescope = " -> ".join(retained_type)
        views.append(f"    {view} :: {telescope} -> SynTagRightView {t}")
        for tag, path in zip(names, common_path, strict=True):
            pat = f"({applied(tag, l)})" if fields else tag
            opt_path = [f"({path})"] if path else []
            right_dispatch.append(" ".join((f"viewSynTag {pat} = {view}", *left_fields, *opt_path)))
            left_dispatch.append(" ".join((f"eqSynTag {pat} = {compare}", *left_fields, *opt_path)))
        if not fields:
            helpers.append(f"{{-# NOINLINE {compare} #-}}")
        helpers.append(f"{compare} :: {telescope} -> foreach (b :: SynTag) -> Maybe ({t} :~: b)")
        lpath, rpath = (["path"], ["other"]) if len(names) > 1 else ([], [])
        helpers.append(" ".join((compare, *left_fields, *lpath, "b = case viewSynTag b of")))
        alternative = "    " + " ".join((view, *right_fields, *rpath)) + " ->"
        helpers.append(alternative)
        if len(names) > 1 and fields:
            helpers.extend(("        case sameSynTagRoute path other of", "            False -> Nothing", "            True ->"))
            indent = "                "
        else:
            indent = "        "
        helpers.extend(field_checks(FIELD_COMPARATORS[fields], l, r, "sameSynTagPath path other" if len(names) > 1 else "Just Refl", indent))
        helpers.extend(("    _ -> Nothing", ""))

    return "\n".join([
        *aliases, "data SynTagRightView t where", *views, "",
        "viewSynTag :: foreach (t :: SynTag) -> SynTagRightView t", *right_dispatch, "",
        *helpers, MARKER, STATEMENT, *left_dispatch,
    ]) + "\n"


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="reject stale generated definitions")
    parser.add_argument("--audit-stock", type=Path, help="compare with the original Syntax.Desc source")
    parser.add_argument("--source", type=Path,
                        default=Path(__file__).resolve().parents[1] / "src/DHCore/Dep/Syntax/Tag.hs")
    args = parser.parse_args()
    source_path: Path = args.source
    historical_path: Path | None = args.audit_stock
    source = source_path.read_text()
    groups, fields_by_name = inventory(source)
    if historical_path is not None:
        audit_stock(historical_path.read_text(), fields_by_name)
    before, remainder = source.split(BEGIN, 1)
    prior, after = remainder.split(END, 1)
    generated = render(groups)
    if args.check:
        if prior != generated:
            parser.error("generated tag equality is stale")
    elif prior != generated:
        source_path.write_text(before + BEGIN + generated + END + after)


if __name__ == "__main__":
    main()
