#!/usr/bin/env python3
"""Generate the direct commutation proof from the fromShift2 traversals."""

# pyright: strict

import re
from argparse import ArgumentParser
from pathlib import Path

BEGIN = "-- BEGIN GENERATED SHIFT PAIRS\n"
END = "-- END GENERATED SHIFT PAIRS\n"


def render(source: str) -> str:
    lines: list[str] = []
    for line in source.splitlines():
        if not line.startswith("fromShift2"):
            continue
        name, rest = line.replace("fromShift2", "shiftPair").split(" ", 1)
        if rest.startswith("::"):
            signature = re.fullmatch(
                r":: forall \(a :: Nat\) \(b :: Nat\)\. foreach \((\w+) :: (.+)\) -> "
                r".+ :~: (\w+) a \(\3 b \1\)", rest
            )
            if signature is None:
                raise ValueError(f"unsupported shift signature: {line}")
            term, sort, shift = signature.groups()
            if lines:
                lines.append("")
            lines.append(f"-- | Prove the two-shift equation for @{sort}@.")
            lines.append(
                f"{name} :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> "
                f"foreach ({term} :: {sort}) -> "
                f"{shift} a ({shift} i {term}) :~: {shift} i ({shift} c {term})"
            )
            continue

        pattern, body = rest.split(" = ", 1)
        # Only the variable cases need an index proof.
        var = re.fullmatch(r"\((TVar|CoVar|RCoVar|SOrdVar|SSubVar|EVar) _\)", pattern)
        if var and body == "Refl":
            pattern = f"({var[1]} x)"
            body = "case shiftPairVar cuts x of Refl -> Refl"
        body = body.replace("@a @b", "cuts")
        body = body.replace("@(Succ a) @(Succ b)", "(under cuts)")
        body = body.replace("@(Succ (Succ a)) @(Succ (Succ b))", "(under (under cuts))")
        if "@" in body:
            raise ValueError(f"unsupported shift cutoff: {line}")
        cuts = "_" if body == "Refl" else "cuts"
        lines.append(f"{name} {cuts} {pattern} = {body}")
    if not lines:
        raise ValueError("no fromShift2 definitions")
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="reject stale shift proofs")
    args = parser.parse_args()
    dep = Path(__file__).resolve().parents[1] / "src/DHCore/Dep"
    target = dep / "Context.hs"
    before, remainder = target.read_text().split(BEGIN)
    prior, after = remainder.split(END)
    generated = render((dep / "Syntax/DescLaws.hs").read_text())
    if prior != generated:
        if args.check:
            parser.error("generated shift proofs are stale")
        target.write_text(before + BEGIN + generated + END + after)


if __name__ == "__main__":
    main()
