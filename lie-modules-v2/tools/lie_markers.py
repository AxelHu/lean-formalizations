"""Test the column operators on the tabloid quotients in Section 14.

This computation uses neither the small simple-module matrices nor their
stored lists of vanishing markers. It checks every diagonal and every
strictly later test in each of the three tables.
"""
from collections import Counter
from itertools import accumulate

import numpy as np
from scipy.sparse import csr_matrix

from lie_vertex_ranks import partitions, rank_mod, specht, tabloid_basis


def orbit_rows(tabs, shape):
    """Factor the signed block sum as C.T @ C on row tabloids.

    A repeated row within one block gives cancelling pairs of terms, even
    in characteristic two. Every remaining orbit is free. Sort each block
    to choose an orbit representative and give each tabloid the sign of
    the permutation carrying it to the representative.
    """
    heights = [sum(length > c for length in shape) for c in range(shape[0])]
    cuts = list(accumulate(heights, initial=0))
    groups = {}
    rows, columns, signs = [], [], []
    for word, index in tabs.items():
        blocks = []
        inversions = 0
        for start, stop in zip(cuts, cuts[1:]):
            block = word[start:stop]
            if len(set(block)) != len(block):
                break
            blocks.append(tuple(sorted(block)))
            inversions += sum(a > b for i, a in enumerate(block) for b in block[i+1:])
        else:
            rows.append(groups.setdefault(tuple(blocks), len(groups)))
            columns.append(index)
            signs.append((-1) ** inversions)
    return csr_matrix((signs, (rows, columns)), shape=(len(groups), len(tabs)), dtype=np.int64)


def check(n, p):
    shapes = [s for s in partitions(n) if max(Counter(s).values()) < p]
    total = 0
    print(f"Degree {n}, characteristic {p}. Columns start at the displayed shape.")
    for i, source in enumerate(shapes):
        tabs = tabloid_basis(source)
        basis = specht(source, tabs)
        ranks = []
        for marker in shapes[i:]:
            paired = orbit_rows(tabs, marker) @ basis
            gram = (paired.T @ paired).toarray()
            ranks.append(rank_mod(gram, p))
        assert ranks == [1] + [0] * (len(shapes) - i - 1), (source, ranks)
        total += len(ranks)
        print(" ", ".".join(map(str, source)), *ranks)
    print(len(shapes), "diagonal ranks one and", total - len(shapes), "later ranks zero")
    return total


if __name__ == "__main__":
    tests = sum(check(n, p) for n, p in [(8, 2), (5, 5), (9, 3)])
    assert tests == 178
    print(tests, "signed block tests passed")
