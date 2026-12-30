"""Compute the first two off-row ranks directly over finite fields.

Rows and columns are point differences, standard rectangular polytabloids
or oriented triangles. We use the pairing with the transpose of the bracket
map. This avoids forming a group algebra with n! entries. The passage from
these simple ranks to a maximal summand uses the composition factors
specified in the paper. Run with assertions and with NumPy and python-flint.
"""

from itertools import combinations
from math import comb

import numpy as np
from flint import nmod_mat


def primes(n):
    for p in range(2, n + 1):
        if n % p == 0 and all(p % i for i in range(2, p)):
            yield p


def basis_data(n, family):
    """Return the tabloid list and short signed column descriptions."""
    if family == "point":
        slots = [(i,) for i in range(n)]
        columns = [[(i, 1), (0, -1)] for i in range(1, n)]
        return slots, columns
    slots = list(combinations(range(n), 2))
    index = {s: i for i, s in enumerate(slots)}
    columns = []
    if family == "triangle":
        for i, j in combinations(range(1, n), 2):
            columns.append([(index[0, i], 1), (index[i, j], 1), (index[0, j], -1)])
        assert len(columns) == comb(n - 1, 2)
    else:
        assert family == "rectangle"
        for i, j in slots:
            if i == 0 or j < 3:
                continue
            a, b = [t for t in range(4) if t not in (i, j)][:2]
            columns.append([
                (index[i, j], 1), (index[a, j], -1),
                (index[tuple(sorted((i, b)))], -1), (index[a, b], 1)
            ])
        assert len(columns) == len(slots) - n
    return slots, columns


def dynkin_pairing(n, family):
    slots, columns = basis_data(n, family)
    index = {s: i for i, s in enumerate(slots)}
    basis = np.zeros((len(slots), len(columns)), dtype=np.int64)
    for j, column in enumerate(columns):
        for i, sign in column:
            basis[i, j] = sign
    # The j-cycle in the left group-ring convention shifts the initial j
    # indices backwards. On coordinate vectors use its inverse.
    value = basis
    assert n <= 56  # At most 2^(n-1) summands per entry before the final pairing.
    for j in range(n, 1, -1):
        rows, signs = [], []
        for slot in slots:
            t = tuple((a + 1) % j if a < j else a for a in slot)
            key = tuple(sorted(t))
            signs.append(-1 if family == "triangle" and t != key else 1)
            rows.append(index[key])
        value = value - np.array(signs)[:, None] * value[rows]
    return np.array([sum(sign * value[i] for i, sign in column) for column in columns])


def rank(table, p):
    return nmod_mat((table % p).tolist(), p).rank()


def run():
    count = 0
    for n in [*range(4, 33), 36, 45, 49]:
        points = dynkin_pairing(n, "point")
        pairs = dynkin_pairing(n, "rectangle")
        if n & (n - 1):
            hooks = dynkin_pairing(n, "triangle")
        for p in primes(n):
            a, t = 0, n
            while t % p == 0:
                t //= p
                a += 1
            point_rank = rank(points, p)
            pair_rank = rank(pairs, p)
            pair = pair_rank + (2 if p == 2 else 1) * point_rank
            if p == 2:
                ordered = 2 * pair
            else:
                ordered = pair + rank(hooks, p) + 2 * point_rank
            assert 1 - point_rank == (t == 1)
            losses = ((n - 1) // 2 - pair, n - 1 - ordered)
            if t == 1:
                assert losses == (1, 2 if a == 1 else 3), (n, p, losses)
            else:
                assert losses == (0, int(p == 2)), (n, p, losses)
            count += 1
            print(f"n={n:2d} p={p:2d} ranks={point_rank},{pair},{ordered} losses={losses}")
    print(count, "pairs (degree, characteristic) verified")


if __name__ == "__main__":
    run()
