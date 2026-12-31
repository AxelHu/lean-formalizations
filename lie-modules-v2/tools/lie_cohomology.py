"""Test the twisted cohomology formulas by integral Smith forms.

Build translation matrices directly on affine simplex cycles, independently
of the relative-building recursion. Also test actual Lie lattices in small
degrees, using left-normed word bases. Use python-flint and NumPy.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product
from math import factorial, prod

import numpy as np
from flint import fmpz_mat, nmod_mat

from lie_sylow import free_subgroups, mul


def eye(n):
    return np.eye(n, dtype=np.int64)


def power(matrix, j):
    return np.linalg.matrix_power(matrix, j)


def translation_matrices(p, a):
    points = tuple(product(range(p), repeat=a))
    forms = [(u, k) for u in points[1:] for k in range(p)]
    planes = {
        frozenset(x for x in points if sum(i * j for i, j in zip(u, x)) % p == k)
        for u, k in forms
    }

    @cache
    def simplices(flat):
        root = min(flat)
        if len(flat) == 1:
            return [(root,)]
        # At each step use the complement projection away from root.
        parts = {h & flat for h in planes if root not in h} - {frozenset()}
        assert len(parts) == len(flat) - 1
        return [s + (root,) for h in sorted(parts, key=sorted) for s in simplices(h)]

    @cache
    def span(vertices):
        return frozenset.intersection(frozenset(points), *(h for h in planes if vertices <= h))

    def flag(simplex):
        return tuple(span(frozenset(simplex[:i])) for i in range(1, a + 1))

    basis = simplices(frozenset(points))
    pivots = {flag(s): i for i, s in enumerate(basis)}
    assert len(pivots) == len(basis) == prod(p**j - 1 for j in range(1, a + 1))

    @cache
    def cycle(s):
        result = {}
        for perm in permutations(range(a + 1)):
            sign = (-1) ** sum(x > y for i, x in enumerate(perm) for y in perm[i + 1 :])
            key = flag(tuple(s[i] for i in perm))
            assert key not in result
            result[key] = sign
        for i in range(a):
            face = Counter()
            for f, sign in result.items():
                face[f[:i] + f[i + 1 :]] += sign
            assert not any(face.values())
        return result

    coordinates = [cycle(s) for s in basis]
    actions = []
    for j in range(a):
        shift = {x: tuple((xi + (i == j)) % p for i, xi in enumerate(x)) for x in points}
        matrix = np.zeros_like(eye(len(basis)))
        for col, s in enumerate(basis):
            target = cycle(tuple(shift[x] for x in s))
            residual = Counter(target)
            for f in set(pivots) & target.keys():
                coeff = target[f]
                row = pivots[f]
                matrix[row, col] = coeff
                for u, v in coordinates[row].items():
                    residual[u] -= coeff * v
            assert not any(residual.values())
        actions.append(matrix)
    return actions


def lie_actions(gens):
    n = len(gens[0])
    basis = {(0,) + w: i for i, w in enumerate(permutations(range(1, n)))}
    result = []
    for g in gens:
        action = np.zeros_like(eye(len(basis)))
        for w, i in basis.items():
            v = {(): 1}
            for j in w:
                b = (g[j],)
                v = {u + b: c for u, c in v.items()} | {(b + u): -c for u, c in v.items() if u}
            for u, c in v.items():
                if u[0] == 0:
                    action[basis[u], i] += c
        result.append(action)
    return result


def compositions(n, a):
    if a == 1:
        yield (n,)
    else:
        for k in range(n + 1):
            for tail in compositions(n - k, a - 1):
                yield (k,) + tail


def operations(p, actions):
    identity = eye(len(actions[0]))
    result = []
    for g in actions:
        assert np.array_equal(power(g, p), identity)
        for h in actions:
            assert np.array_equal(g @ h, h @ g)
        result.append((g - identity, sum(power(g, j) for j in range(p))))
    return result


def differential(ops, i):
    # Tensor product of cyclic resolutions. The source is cochain degree i.
    a = len(ops)
    n = len(ops[0][0])
    columns = list(compositions(i, a))
    rows = {r: j for j, r in enumerate(compositions(i + 1, a))}
    matrix = np.zeros((n * len(rows), n * len(columns)), dtype=np.int64)
    for j, c in enumerate(columns):
        for k in range(a):
            r = c[:k] + (c[k] + 1,) + c[k + 1 :]
            s = rows[r]
            matrix[n * s : n * (s + 1), n * j : n * (j + 1)] = (
                (-1) ** sum(c[:k]) * ops[k][c[k] % 2]
            )
    return matrix


def twist(p, actions, char):
    if not any(char):
        return actions
    root = np.roll(eye(p - 1), 1, axis=0)
    root[:, -1] = -1
    return [np.kron(x, power(root, k)) for x, k in zip(actions, char)]


def factors(p, a, twisted, degree):
    # F and G count p and pi. At p=2 we only compare the sum.
    if not a:
        return (0, 0)
    P = [1] + [0] * degree
    for j in range(a):
        P = [p**j * c + sum(P[:i]) for i, c in enumerate(P)]
    Q = [0]
    for i in range(degree):
        Q.append(P[i] - Q[-1])
    if not twisted:
        return Q[degree], 0
    fixed = prod(p**j - 1 for j in range(1, a))
    G = Q[degree - 1]
    F = Q[degree] - G + (-1) ** degree * fixed
    assert min(F, G) >= 0
    return F, G


def run(p, label, actions, char, sources, degrees):
    # The torsion of coker d^{i-1} equals the torsion of H^i: its quotient
    # by H^i embeds in a free group. Count elementary divisors twice, over
    # the integers and after reduction in the residue field.
    twisted = any(char)
    mult = p - 1 if twisted else 1
    ops = operations(p, twist(p, actions, char))
    mod = operations(p, actions)
    counts = []
    last = None
    for degree in range(1, degrees + 1):
        d = fmpz_mat(differential(ops, degree - 1).tolist())
        if last is not None:
            assert (d * last).is_zero()
        last = d
        diag = d.snf()
        factors_z = Counter(abs(int(diag[i, i])) for i in range(min(diag.nrows(), diag.ncols())))
        assert set(factors_z) <= {0, 1, p}
        rank, rem = divmod(factors_z[1] + factors_z[p], mult)
        assert not rem
        mod_rank = nmod_mat(differential(mod, degree - 1).tolist(), p).rank()
        f = g = 0
        for a, nontriv, m in sources:
            u, v = factors(p, a, nontriv, degree)
            f += m * u
            g += m * v
        assert rank - mod_rank == f + g
        assert factors_z[p] == f * mult + g
        counts.append(f"{f}+{g}" if twisted and p != 2 else str(f + g))
    print(f"{label} p={p} character={char} H^1..H^{degrees} " + " ".join(counts))
    return degrees


def lie_sources(p, gens, char):
    # In these tests the acting group T is elementary abelian. Each subgroup
    # is therefore normal, so d_T(V)=|T|/|V|.
    n = len(gens[0])
    weights = {}
    for exponents in product(range(p), repeat=len(gens)):
        x = tuple(range(n))
        for h, j in zip(gens, exponents):
            for _ in range(j):
                x = mul(h, x)
        weights[x] = sum(i * j for i, j in zip(exponents, char)) % p
    assert len(weights) == p ** len(gens)
    classes, letters = free_subgroups(p, n, gens, set(weights))

    def y(b):
        t, rem = divmod(n, p**b)
        if rem:
            return 0
        return p ** (b * (b - 1) // 2 + b * (t - 1)) * factorial(t - 1)

    out = []
    for b, orbit in classes:
        (v,) = orbit
        higher = sum(v < q for c, (q,) in classes if c == b + 1)
        m, rem = divmod(y(b) - (p - 1) * higher * y(b + 1), len(weights) // len(v))
        assert m >= 0 and not rem
        out.append((b, any(weights[letters[g]] for g in v), m))
    return out


def main():
    count = 0
    for p, a, d in [(2, 1, 7), (2, 2, 7), (2, 3, 4), (3, 1, 7), (3, 2, 6), (5, 1, 7)]:
        actions = translation_matrices(p, a)
        for t in (0, 1):
            char = (t,) + (0,) * (a - 1)
            count += run(p, f"affine rank={a}", actions, char, [(a, bool(t), 1)], d)
    cases = [
        (2, [(1, 0, 3, 2), (2, 3, 0, 1)], 6),
        (2, [(1, 0, 2, 3), (0, 1, 3, 2)], 6),
        (2, [(1, 0, 3, 2, 5, 4), (2, 3, 0, 1, 4, 5)], 2),
        (3, [(1, 2, 0, 3, 4, 5), (0, 1, 2, 4, 5, 3)], 1),
    ]
    for p, gens, degrees in cases:
        actions = lie_actions(gens)
        for char in product(range(p), repeat=len(gens)):
            if p == 3 and char not in [(0, 0), (1, 0), (1, 1)]:
                continue
            sources = lie_sources(p, gens, char)
            count += run(p, f"Lie({len(gens[0])}) gens={gens}", actions, char, sources, degrees)
    print(f"verified {count} cohomology groups")


if __name__ == "__main__":
    main()
