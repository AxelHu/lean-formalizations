"""Independent integer checks for AdelicFlags.tex. Python >= 3.10, no packages.

The examples use actual rectangular Walsh arrays, not a determinant bound
computed from the proposed elementary divisors. The large-n test is on the
closed formula only. Run without -O.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, prod, sqrt, pi
from random import Random


def det(a):
    """Fraction-free elimination with exact divisions and row pivoting."""
    a = [list(row) for row in a]
    n = len(a)
    den, sign = 1, 1
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                x = a[i][k] * a[j][j] - a[i][j] * a[j][k]
                a[i][k], rem = divmod(x, den)
                assert not rem
        den = a[j][j]
    return den * sign


def corner_test():
    rng = Random(20270101)
    trials = ties = 0
    for n in range(1, 10):
        labels = range(n)
        for _ in range(140):
            a, b = ([rng.randrange(-2, 3) for _ in labels] for _ in range(2))
            c, d = ([[rng.randint(-3, 3) if f[i] >= f[j] else 0 for j in labels]
                     for i in labels] for f in (a, b))
            dc = [[sum(d[i][k] * c[k][j] for k in labels) for j in labels] for i in labels]
            for level in sorted({b[i] - a[i] for i in labels}):
                selected = [i for i in labels if b[i] - a[i] <= level]

                def minor(x):
                    return det([[x[i][j] for j in selected] for i in selected])

                assert minor(dc) == minor(d) * minor(c)
                trials += 1
                ties += sum(b[i] - a[i] == level for i in labels) > 1
    print("two-flag corners", trials, "including tied cutoffs", ties)


def graded_interchange():
    # Group C2 x C2. Every copy has total degree zero. The nonscalar
    # bicharacter chi(g,h) is (-1)^(g_0 h_1 + g_1 h_0 + g_0 h_0).
    def cross(g, h):
        return ((g & 1) * ((h >> 1) + (h & 1)) + (g >> 1) * (h & 1)) & 1

    words = [(x, y, x ^ y) for x in range(4) for y in range(4)]
    count = odd = 0
    for batch in product(words, repeat=4):
        original = local = 0
        for u, v in combinations(range(4), 2):
            running = 0
            for j in range(3):
                running ^= batch[u][j]
                original += sum(cross(x, batch[v][j]) for x in batch[u][j+1:])
                local += cross(running, batch[v][j])
        assert (original - local) % 2 == 0
        count += 1
        odd += original % 2
    print("graded interleavings", count, "nontrivial signs", odd)


def dyadic_profile(rows, n, allow_zero=False):
    """DVR elimination modulo 2^(n+2). Zero tails require explicit permission.

    Select a pivot with minimum order on the whole remaining rectangle.
    Its odd part is a unit. Clear the column by integral operations.
    Clear the row implicitly and recurse on the literal trailing matrix.
    """
    modulus = 1 << (n + 2)
    a = [[x % modulus for x in row] for row in rows]
    nr, nc = len(a), len(a[0])
    answer = []
    for t in range(min(nc, nr)):
        pivot = min((
            ((x & -x).bit_length()-1, i, j)
            for i in range(t, nr) for j in range(t, nc) if (x := a[i][j])
        ), default=None)
        if pivot is None:
            assert allow_zero
            break
        order, row, col = pivot
        assert order <= n
        answer.append(order)
        a[t], a[row] = a[row], a[t]
        if col != t:
            for line in a:
                line[t], line[col] = line[col], line[t]
        inv = pow(a[t][t] >> order, -1, modulus)
        for i in range(t + 1, nr):
            scale = ((a[i][t] >> order) * inv) % modulus
            assert (a[i][t] - scale * a[t][t]) % modulus == 0
            if scale:
                for j in range(t + 1, nc):
                    a[i][j] = (a[i][j] - scale * a[t][j]) % modulus
    assert sorted(answer) == answer
    return Counter(answer)


def binary_slices():
    count = 0
    for n in range(1, 10):
        all_words = range(1 << n)
        for k in range(n + 1):
            cols = [y for y in all_words if y.bit_count() == k]
            a = [[(-1) ** ((x & y).bit_count()) for y in cols] for x in all_words]
            actual = dyadic_profile(a, n)
            l = min(k, n-k)
            expect = Counter({j: comb(n, j) - (comb(n, j-1) if j else 0)
                              for j in range(l + 1)})
            assert actual == expect, (n, k, actual, expect)
            correction = Fraction(sum(comb(n, j) for j in range(l)), len(cols))
            mean = Fraction(sum(j * m for j, m in actual.items()), len(cols))
            assert l - mean == correction
            # Check the generating function at two exact values.
            for z in (Fraction(1, 2), Fraction(2, 3)):
                val = sum(m * z**j for j, m in actual.items())
                assert val == z**l * len(cols) + (1-z) * sum(comb(n, j)*z**j for j in range(l))
            count += 1
    print("Walsh rectangular slices", count, "through n=9, independent dyadic elimination")
    for n in (50, 200, 800, 3200):
        k = n // 2
        delta = Fraction(2**n - comb(n, k), 2*comb(n, k))
        print("balanced n", n, "slope difference / sqrt(n)", float(delta)/sqrt(n))
    print("limit", sqrt(pi/8))


def weighted_slices():
    """Check the sorted-weight standard subsets, including rank drops."""
    rng = Random(1743)
    count = lost = 0
    for n in range(1, 8):
        trials = [[rng.randrange(5) for _ in range(n)] for _ in range(3)]
        trials += [[n-i for i in range(n)], [None if i % 3 == 0 else i % 3 for i in range(n)]]
        for weights in trials:
            bound = sum(x for x in weights if x is not None)
            c = [1 if x is None else 1 + (1 << x) for x in weights]
            d = sorted(weights, key=lambda x: float("inf") if x is None else x, reverse=True)
            for k in range(n+1):
                cols = [y for y in range(1 << n) if y.bit_count() == k]
                for width in {n, min(k, n-k), min(2, n)}:
                    rows = [x for x in range(1 << n) if x.bit_count() <= width]
                    table = [[prod(c[i] for i in range(n) if ((x & y) >> i) & 1)
                              for y in cols] for x in rows]
                    out = Counter()
                    for j in range(min(k, n-k, width)+1):
                        for indices in combinations(range(n), j):
                            if all(i+1 >= 2*(p+1) for p,i in enumerate(indices)):
                                if all(d[i] is not None for i in indices):
                                    out[sum(d[i] for i in indices)] += 1
                    # Compute the rational rank separately for rank-deficient tables.
                    actual = dyadic_profile(table, bound, allow_zero=True)
                    assert actual == out, (weights, k, width, actual, out)
                    if sum(out.values()) < min(len(rows), len(cols)):
                        assert rational_rank(table) == sum(out.values())
                        lost += 1
                    count += 1
    print("weighted slices", count, "rank below min dimensions", lost)


def rational_rank(rows):
    a = [r.copy() for r in rows]
    rank = 0
    for j in range(len(a[0])):
        r = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if r is None:
            continue
        a[rank], a[r] = a[r], a[rank]
        for i in range(rank+1, len(a)):
            if not a[i][j]:
                continue
            b, c = a[rank][j], a[i][j]
            g = gcd(b, c)
            a[i] = [(b//g)*x - (c//g)*y for x,y in zip(a[i], a[rank])]
        rank += 1
    return rank


def word_hadamard():
    # The active component has four unit entries indexed by x,z; the extra
    # component contributes one disjoint unit entry. Fixed count k of
    # active copies gives a recovered endpoint matrix computed directly.
    total = 0
    for n in range(1, 5):
        for k in range(n+1):
            words = [w for w in product(range(3), repeat=n) if w.count(2) == n-k]
            matrix = [[prod((0 if x != z else 1) if 2 in (x,z) else (-1)**(x*z)
                            for x,z in zip(u,v)) for u in words] for v in words]
            size = comb(n,k)*2**k
            assert len(words) == size
            assert sum(x*x for row in matrix for x in row) == size * 2**k
            assert abs(det(matrix)) == 2**(size*k//2)
            total += 1
    print("graded four-site contracted matrices", total, "through n=4")


def fourier_minors():
    # In the three-letter example the top two input and output axes are
    # the Hadamard block. Check all nonzero minors at every sign marking.
    # Test also a nondiagonal two-by-two endpoint change that prevents
    # equality for the unbalanced prescribed mean.
    n = 0
    a = [[1, 1, 0], [1, -1, 0], [0, 0, 1]]
    for l in product((-1, 1), repeat=3):
        for r in product((-1, 1), repeat=3):
            m = [[l[i]*x*r[j] for j,x in enumerate(row)] for i,row in enumerate(a)]
            for k in (2, 3):
                axes = list(combinations(range(3), k))
                for rows in axes:
                    for cols in axes:
                        val = abs(det([[m[i][j] for j in cols] for i in rows]))
                        assert val <= 2
                        assert (val == 2) == (rows == cols == axes[0])
                        n += 1
    print("marked coordinate minors", n)
    # Tilt gives columns of squared lengths 2 and 2/9. The largest
    # squared entry is 1; the norm squared on the top line is 2.
    b = [[1, Fraction(1,3)], [1, Fraction(-1,3)]]
    assert max(x*x for row in b for x in row) == 1
    gram = [[sum(row[i]*row[j] for row in b) for j in range(2)] for i in range(2)]
    assert gram == [[2,0], [0,Fraction(2,9)]]
    print("coordinate obstruction at mean 1/10 confirmed")


if __name__ == "__main__":
    assert __debug__
    corner_test()
    graded_interchange()
    word_hadamard()
    fourier_minors()
    binary_slices()
    weighted_slices()
