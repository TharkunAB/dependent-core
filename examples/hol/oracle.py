#!/usr/bin/env python3
"""Replay a one-existential axiom test using named binders."""

from itertools import product
from pathlib import Path
import sys

Row = tuple[int, int, int, int]
Symbol = tuple[str, str | int]

# WitnessGoal has outer binders z and w. Goal has one outer binder z.
historical: list[Row] = [(2, 0, 1, 3), (2, 1, 1, 3), (1, 0, 1, 2)]


def decode(code: int, names: list[str]) -> Symbol:
    if -2 <= code < 0:
        return ("constant", -code - 1)
    if 0 <= code < len(names):
        return ("binder", names[code])
    raise ValueError(f"out of scope: {code} at {names}")


def closes(row: Row) -> bool:
    depth, witness, lhs, rhs = row
    outer = [f"q{i}" for i in reversed(range(depth))]
    selected = decode(witness, outer)
    pre = ["y", "x", *outer]
    removed = ("binder", "x")

    def replace(name: Symbol) -> Symbol:
        return selected if name == removed else name

    return replace(decode(lhs, pre)) == replace(decode(rhs, pre))


def write_rows(path: Path, rows: list[Row]) -> None:
    path.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))


def prepare(area: Path) -> None:
    deck = list(historical)
    for depth in range(3):
        for witness, lhs, rhs in product(range(-2, depth), range(-2, depth + 2), range(-2, depth + 2)):
            row = (depth, witness, lhs, rhs)
            if row not in historical:
                deck.append(row)
    changed = [(2, 0, 1, 2), (2, 1, 1, 2), (1, 0, 1, 2), *deck[3:]]
    assert len(set(deck)) == len(deck)
    assert [closes(row) for row in deck[:3]] == [False, True, True]
    assert [closes(row) for row in changed[:3]] == [True, False, True]
    write_rows(area / "deck", deck)
    write_rows(area / "changed", changed)
    write_rows(area / "invalid", [(2, 2, 1, 3)])
    print(f"{len(deck)} distinct scoped candidates")


def replay(deck: Path, readings: Path, profile: str) -> None:
    rows = [tuple(map(int, row.split())) for row in deck.read_text().splitlines()]
    values = readings.read_text().splitlines()
    if len(values) != len(rows) or (set(values) - {"True", "False"}):
        raise ValueError(f"malformed observations: {len(values)} for {len(rows)} rows")
    got = [value == "True" for value in values]
    expected = [closes(row) for row in rows]
    diffs = [(i, row, was, wanted) for i, (row, was, wanted) in enumerate(zip(rows, got, expected, strict=True)) if was != wanted]
    print(f"{profile}: hits={sum(got)}, named_hits={sum(expected)}, discrepancies={len(diffs)}")
    for difference in diffs:
        print(*difference)
    if profile == "fixed" and diffs:
        raise ValueError("fixed observation disagrees with named substitution")
    if profile == "old" and (rows[:3] != historical or got[:3] != [True, False, False]):
        raise ValueError("old provider fails historical witness control")


if len(sys.argv) == 2:
    prepare(Path(sys.argv[1]))
elif len(sys.argv) == 4:
    replay(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
else:
    raise SystemExit("usage: oracle.py AREA | oracle.py DECK OBSERVATIONS PROFILE")
