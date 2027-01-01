"""Cartesian powers. Exact small-order checks for two levels of partitions.

Run with Python 3.10 or newer, without -O. No external packages.
The first entries in both loss tables are the order-zero losses.
The two output tables use the same rows apart from the last U entry.
"""
from fractions import Fraction as F
from itertools import product


def partitions(n, start=1):
    """Integer partitions in nondecreasing order."""
    if n == 0:
        yield ()
    for first in range(start, n + 1):
        for tail in partitions(n - first, first):
            yield (first, *tail)


def groupings(n, start=()):
    """Unlabelled pairs of partitions; the entries of a group are class sizes."""
    if n == 0:
        yield ()
    for size in range(1, n + 1):
        for block in partitions(size):
            if block >= start:
                for rest in groupings(n - size, block):
                    yield (block, *rest)


def compressed(groups):
    """Numbers of copies in each orbit under permutations preserving the partitions."""
    types = sorted({(g, v) for g in groups for v in g})
    counts = tuple(groups.count(g) * g.count(v) * v for g, v in types)
    caps = {g: tuple(g.count(v) if h == g else 0 for h, v in types)
            for g in groups}
    return counts, caps


def l_rows(counts):
    # Concavity is not assumed. Keep every possible number from each orbit.
    return [row for row in product(*(range(m + 1) for m in counts)) if any(row)]


def dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), F(0))


def maximize(rows, limits, weights):
    """Nonnegative variables, Ax <= b, b >= 0. Verify both certificates."""
    d, m = len(weights), len(rows)
    nonbasic = list(range(d))
    basis = list(range(d, d + m))
    # x_B = rhs - mat x_N. No matrix of slack columns is stored.
    mat = [list(map(F, row)) for row in rows]
    rhs = list(map(F, limits))
    red = list(map(F, weights))
    assert all(v >= 0 for v in rhs)
    while True:
        # Bland's rule also handles zero right hand sides.
        j = min((j for j, v in enumerate(red) if v > 0),
                default=None, key=nonbasic.__getitem__)
        if j is None:
            break
        i = min((i for i, row in enumerate(mat) if row[j] > 0),
                key=lambda i: (rhs[i] / mat[i][j], basis[i]))
        pivot = mat[i][j]
        mat[i][j] = F(1)
        mat[i] = [v / pivot for v in mat[i]]
        rhs[i] /= pivot
        for p, row in enumerate(mat):
            if p == i or row[j] == 0:
                continue
            t, row[j] = row[j], F(0)
            mat[p] = [v - t * w for v, w in zip(row, mat[i], strict=True)]
            rhs[p] -= t * rhs[i]
        t, red[j] = red[j], F(0)
        red = [v - t * w for v, w in zip(red, mat[i], strict=True)]
        basis[i], nonbasic[j] = nonbasic[j], basis[i]

    x, y = [F(0)] * d, [F(0)] * m
    for i, v in zip(basis, rhs, strict=True):
        if i < d:
            x[i] = v
    for j, v in zip(nonbasic, red, strict=True):
        if j >= d:
            y[j - d] = -v
    value = dot(weights, x)
    assert all(v >= 0 for v in x + y)
    assert all(dot(row, x) <= b for row, b in zip(rows, limits, strict=True))
    assert all(dot(col, y) >= c for col, c in zip(zip(*rows), weights, strict=True))
    assert value == dot(limits, y)
    return value, x, y


def solve(g, L, U):
    w, caps = compressed(g)
    subsets = l_rows(w)
    rows = list(caps.values()) + subsets
    limits = [U[len(h)] for h in caps] + [L[sum(v)] for v in subsets]
    return maximize(rows, limits, w)


def checks(L, U):
    assert L[0] == U[0] == 0 and L[1] <= 1
    assert len(L) == len(U)
    for n in range(1, len(L)):
        assert 0 <= U[n] <= L[n] <= n
        assert U[n-1] <= U[n] and L[n-1] <= L[n]
        for k in range(1, n):
            assert k * L[n] <= n * L[k]
            assert U[n] <= U[k] + U[n-k]
            q, r = divmod(n, k)
            for j in range((q + 1) * r, n):
                assert ((q + 1) * k - j) * U[n] <= (
                    (k - r) * L[j] + (q + 1) * (n - j) * U[k])


def tables(L, U):
    checks(L, U)
    for n in range(1, len(L)):
        worst = U[n]
        tight = []
        count = 0
        for g in groupings(n):
            count += 1
            value, x, y = solve(g, L, U)
            if len(g) == 1:
                assert value >= U[n]
            if value < worst:
                worst = value
                tight = [g]
            elif value == worst:
                tight.append(g)
        print(f"n={n}  tests={count}  target={U[n]}  minimum={worst}  tight={len(tight)}")
        if worst < U[n]:
            print("  minimum attained by", tight)
        yield worst


def fractions(s):
    return tuple(map(F, s.split()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to verify the primal and dual certificates.")
    L = fractions("0 1 2 5/2 3 15/4 9/2 9/2")
    U = fractions("0 1 5/4 9/4 9/4 13/4 7/2 9/2")
    opt = tuple(tables(L, U))
    assert opt[:6] == U[1:7]
    print("corrected last loss:", opt[-1])
    assert tuple(tables(L, (F(0), *opt))) == opt
