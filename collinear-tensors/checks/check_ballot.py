"""Exact checks of the sharp relaxation bound on binary slices.

The bound is checked by exhibiting a rational tilt with low enough cost.
The other direction is checked by coefficient inclusion (all terms
nonnegative). The chain map is checked separately on labelled sets.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, prod


def erase_unmatched(n, chosen):
    stack = []
    retained = []
    for i in range(n):
        if i not in chosen:
            stack.append(i)
        elif stack:
            stack.pop()
            retained.append(i)
    return tuple(retained), stack


def check_chains():
    total = 0
    for n in range(1, 16):
        for l in range(n//2 + 1):
            seen = set()
            for cols in combinations(range(n), l):
                retained, _ = erase_unmatched(n, cols)
                assert retained not in seen
                seen.add(retained)
                assert all(i+1 >= 2*j for j,i in enumerate(retained, start=1))
                again, holes = erase_unmatched(n, retained)
                assert again == retained
                assert set(retained).union(holes[:l-len(retained)]) == set(cols)
                total += 1
            assert len(seen) == comb(n, l)
    print("injective chain deletions with inverse", total, "through n=15")


def polys(z):
    # Integer numerators, with a common denominator 4**j in degree j.
    full, ballot = [1], [1]
    for i,x in enumerate(z, start=1):
        full.append(0)
        ballot.append(0)
        for j in range(i, 0, -1):
            full[j] += x*full[j-1]
            if j*2 <= i:
                ballot[j] += x*ballot[j-1]
            assert 0 <= ballot[j] <= full[j]
    return full, ballot


def witness(z, l):
    if sum(Q(x, 4+x) for x in z) <= l:
        return Q(1)
    if min(z) == 4:
        return Q(l, len(z)-l)
    lo, hi = Q(0), Q(1)
    for _ in range(12):
        t = (lo+hi)/2
        if sum(Q(x*t, 4+x*t) for x in z) < l:
            lo = t
        else:
            hi = t
    return hi


def check_prices():
    total = constrained = sharp = 0
    for n in range(1, 11):
        for z in combinations_with_replacement((0,1,2,3,4), n):
            full, ballot = polys(z)
            for l in range(1, n//2+1):
                value = sum(Q(ballot[j], 4**j) for j in range(l+1))
                assert value >= Q(full[l], 4**l)
                prob = Q(comb(n,l)*l**l*(n-l)**(n-l), n**n)
                t = witness(z,l)
                cost = prod(1+t*x/4 for x in z)/t**l
                assert prob*cost <= value <= cost
                assert (prob*cost == value) == (min(z) == 4)
                sharp += prob*cost == value
                constrained += t < 1
                total += 1
    print("exact rational tilt certificates", total, "tilt < 1", constrained,
          "sharp", sharp, "through n=10")


def check_actual_columns():
    # Use actual primitive columns, in unrelated row bases, allowing
    # different reduction ranks and pairs already dependent in Q.
    from collections import Counter
    from random import Random
    from check_adelic import dyadic_profile, rational_rank

    rng = Random(20270101)
    normalized_pairs = [
        ((1, 0), (0, 1)), ((3, 2), (7, 4)), ((1, 3), (1, 7)),
        ((1, -3), (3, -9)), ((0, 1), (4, -1)), ((1, 1), (3, 11)),
        ((2, 3), (3, -2)), ((3, 1), (-3, -1)),
    ]

    def order(pair):
        (a,b),(c,d) = pair
        det = abs(a*d-b*c)
        return (det & -det).bit_length()-1 if det else None

    tested = deficient = 0
    for n in range(1, 8):
        for case in range(12):
            seq = ([normalized_pairs[case]]*n if case < 8
                   else rng.choices(normalized_pairs, k=n))
            vals = sorted(map(order, seq), key=lambda x: n+100 if x is None else x, reverse=True)
            bound = sum(x for x in vals if x is not None)
            for k in range(n+1):
                cols = [y for y in range(1 << n) if y.bit_count() == k]
                matrix = [[prod(pair[(y >> i) & 1][(x >> i) & 1]
                                for i,pair in enumerate(seq)) for y in cols]
                          for x in range(1 << n)]
                actual = dyadic_profile(matrix, bound, allow_zero=True)
                expected = Counter()
                for j in range(min(k,n-k)+1):
                    for indices in combinations(range(n),j):
                        if all(i+1 >= 2*t and vals[i] is not None
                               for t,i in enumerate(indices, start=1)):
                            expected[sum(vals[i] for i in indices)] += 1
                assert expected == actual
                if sum(actual.values()) < len(cols):
                    assert rational_rank(matrix) == sum(actual.values())
                    deficient += 1
                tested += 1
    print("primitive pair matrices", tested, "deficient", deficient)


if __name__ == "__main__":
    assert __debug__
    check_chains()
    check_prices()
    check_actual_columns()
