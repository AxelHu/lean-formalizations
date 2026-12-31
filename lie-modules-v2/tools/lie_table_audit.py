"""Check how the three certificate tables compare with the pairing test.

This is a reader's diagnostic. It can be run with the standard library.
For a fresh pairing calculation, pass the output of lie_vertex_ranks.py
as the single optional argument. The Lean identifications are independent
of both calculations.
"""
import ast
import re
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def shapes(n, p):
    # Cut a row of n dots into a descending composition.
    for mask in range(1 << (n - 1)):
        cuts = [0] + [i for i in range(1, n) if mask & (1 << (i-1))] + [n]
        parts = [b-a for a, b in zip(cuts, cuts[1:])]
        if parts == sorted(parts, reverse=True) and max(Counter(parts).values()) < p:
            yield parts


def read_table(title):
    directory = ROOT / "formal" / "CommutingLifts"
    records = []
    for path in sorted(directory.glob(f"LieVerticesTable{title}*.lean")):
        text = path.read_text(encoding="utf-8")
        for row in re.findall(r"def u : Entry :=\s*⟨([^\n]+)⟩", text):
            records.append(ast.literal_eval(row))
    return records


def paired(log, n, p):
    items = []
    active = False
    for line in log.splitlines():
        if not line.startswith(" "):
            active = line == f"degree {n}, prime {p}"
        elif active:
            row, dim, mult = line.split()
            items.append(([int(a) for a in row.split(".")], int(dim), int(mult)))
    return items


def label(row):
    return "(" + ",".join(map(str, row)) + ")"


def check(title, n, p, log):
    table = read_table(title)
    rows = [r for r, *_ in table]
    assert rows == sorted(shapes(n, p), reverse=True)
    assert paired(log, n, p) == [(r, d, m) for r, _, d, m, _ in table]
    print(f"Degree {n} in characteristic {p}. All {len(rows)} rows match.")
    for row, profile, d, mult, missing in table:
        heights = [sum(a > c for a in row) for c in range(row[0])]
        assert profile == [t for h in heights for t in range(h)]
        for k in range(n + 1):
            assert sum(t < k for t in profile) == sum(row[:k])
        for other in rows:
            if all(sum(other[:k]) <= sum(row[:k]) for k in range(n+1)):
                assert other <= row
    for u, v in combinations(table, 2):
        if u[2:4] == v[2:4]:
            assert v[1] in u[4]
            print(f"  {label(u[0])} and {label(v[0])} share {u[2:4]}. "
                  "The later column test vanishes on the earlier module.")
    mults = [m for _, _, _, m, _ in table]
    print("  Multiplicities", mults)
    print("  Copies and types in this stratum", sum(mults), sum(m > 0 for m in mults))


if __name__ == "__main__":
    default = ROOT / "evidence" / "lie-vertex-ranks.log"
    log = (Path(sys.argv[1]) if len(sys.argv) > 1 else default).read_text(encoding="utf-8")
    for case in [("Eight", 8, 2), ("Five", 5, 5), ("Nine", 9, 3)]:
        check(*case, log)
