"""Cross-check native observations, GTA order and optional CUDA readouts."""

import ast
from itertools import product
from pathlib import Path
import sys


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def lines(name: Path) -> list[str]:
    return name.read_text().splitlines()


def rank_fields(w: int, left: int, right: int) -> list[bool]:
    return [
        True,
        *(bool((w + 2) & bit) for bit in (2, 1)),
        *(bool((left + 2) & bit) for bit in (4, 2, 1)),
        *(bool((right + 2) & bit) for bit in (4, 2, 1)),
    ]


def main(root: Path, cuda: bool) -> None:
    gta = [ast.literal_eval(row) for row in lines(root / "gta.rows")]
    smaller = [ast.literal_eval(row) for row in lines(root / "gta.narrow")]
    require(gta == [(w, a, b) for a in range(-2, 4) for b in range(-2, 4) for w in range(-2, 2)], "GTA traversal")
    require(smaller == [row for row in gta if row[0] < 1], "GTA scope")
    decoded = gta + [None] * 112
    deck = [tuple(map(int, row.split())) for row in lines(root / "deck")]
    require(len(set(deck)) == len(deck) == 251, "source deck")
    results = []
    for version in ("old", "fixed"):
        run = root / f"{version}-O0"
        wanted = dict(zip(deck, map(ast.literal_eval, lines(run / "deck.actual")), strict=True))
        readings = [ast.literal_eval(row.replace("Just (", "(").replace("Nothing", "None")) for row in lines(run / "native.rows")]
        require([row[0] for row in readings] == list(range(256)), "byte order")
        for (i, fields, triple, bit, exact), expected in zip(readings, decoded, strict=True):
            require(triple == expected, f"{version} rank {i} decoded incorrectly")
            require(fields == (rank_fields(*triple) if triple else [False] * 9), f"{version} rank {i} fields")
            require(bit == exact == (wanted[2, *triple] if triple else False), f"{version} rank {i} outcome")
        small = [ast.literal_eval(row) for row in lines(run / "residual.rows")]
        for row, flags in zip(small, product((False, True), repeat=3), strict=True):
            w, outer, high = map(int, flags)
            require(row[:3] == flags and row[3] == row[4] == wanted[2, w, 1, 2 * outer + high], "residual observation")
        results.append([r[3] for r in readings])
        if cuda:
            for channel, bits in (("admission", [r[1][0] for r in readings]), ("closure", results[-1])):
                observed = [ast.literal_eval(row) for row in lines(root / f"{version}.{channel}.rows")]
                expected_rows = list(enumerate(bits))
                require(observed == expected_rows, f"{version} {channel} CUDA")
                start = 143 if channel == "admission" else 94
                i, j = start, start + 1
                swapped = observed.copy()
                swapped[i], swapped[j] = (i, observed[j][1]), (j, observed[i][1])
                require(swapped != expected_rows and observed[:-1] != expected_rows, "invalid GPU replay accepted")
    old, fixed = results
    changes = [r for r in range(256) if old[r] != fixed[r]]
    require(changes == [90, 94, 95, 110, 134, 135], "substitution regression changed")
    require([i for i in changes if old[i]] == [94, 134], "wrong over-acceptance")
    require(sum(old) == 30 and sum(fixed) == 32, "wrong closure counts")
    print(f"144 scoped candidates, 112 excluded. Historical disagreements {changes}. CUDA {cuda}.")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2:] == ["cuda"])
