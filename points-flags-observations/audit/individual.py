"""Individual optimal gaps for the two-price inverse problem.

The coefficients (a,b,c) represent the positive root with negative
derivative of a + b*x + c*x*x. A perfect-square discriminant is reduced
to a rational. Comparisons and all decisions in the default run are
exact. The independent optional check uses SciPy.
"""
from collections import Counter
from functools import cache
from math import gcd, isqrt
import sys
from cutoffs import ideals, feasible

ONE = (1, -1, 0)


@cache
def crossing(a, b, c=0):
    """First loss of nonnegativity, capped at one. Assumes positivity at zero."""
    assert a > 0
    if c == 0:
        if -b <= a:
            return ONE
        g = gcd(a, -b)
        return a//g, b//g, 0
    disc = b*b - 4*a*c
    if disc <= 0 or (c > 0 and b >= 0):
        return ONE
    if a + b + c >= 0 and (c < 0 or b + 2*c <= 0):
        return ONE
    s = isqrt(disc)
    if s*s == disc:
        return crossing(2*a, b-s)
    g = gcd(a, b, c)
    return a//g, b//g, c//g


def above(root, num, den):
    """Strict comparison with a nonnegative rational."""
    a, b, c = root
    if c > 0 and 2*c*num >= -b*den:
        return False
    return (a*den+b*num)*den+c*num*num > 0


@cache
def smaller(x, y):
    # Distinct canonical roots are distinct real numbers.
    if x == y:
        return x
    num, den = 1, 2
    while True:
        left = above(x, num, den)
        right = above(y, num, den)
        if left != right:
            return y if left else x
        num = 2*num + (1 if left else -1)
        den *= 2


def minimum(values):
    out = ONE
    for x in values:
        out = smaller(out, x)
    return out


def decimal(x):
    a, b, c = x
    return 2*a/(-b+(b*b-4*a*c)**.5)


def graph(rows):
    d = len(rows)
    edges = [(j, j-1, 0, 0) for j in range(1, d)]
    edges += [(j-1, j, 1, 0) for j in range(1, d) if rows[j] == j]
    for h, lo in enumerate(rows):
        edges += [(h, k, -1, 0) for k in range(lo)]
        edges += [(k, h, 1, 1) for k in range(lo, h)]
    return edges


def walks(d, edges, start):
    """Minimize the integer part for each endpoint and discount count."""
    prev = [{} for _ in range(d)]
    prev[start][0] = 0
    for length in range(1, d+1):
        curr = [v.copy() for v in prev]
        for u, v, delta, mark in edges:
            out = curr[v]
            for m, n in prev[u].items():
                if n + delta < out.get(m + mark, d+1):
                    out[m + mark] = n + delta
        if length < d:
            prev = curr
    return prev, curr[start]


def cut_gaps(rows):
    d = len(rows)
    edges = graph(rows)
    data = [walks(d, edges, s) for s in range(d)]
    flag = minimum(crossing(n, -m)
                   for _, cycles in data for m, n in cycles.items() if m)
    gaps = [flag]*(d+1)
    for i in range(1, d):
        if rows[i] == i:
            continue
        dist = data[i-1][0]
        best = flag
        for m, n in dist[i].items():
            best = smaller(best, crossing(n, -m-1))
            for M, N in dist[0].items():
                best = smaller(best, crossing(n, N-n-m, m-M))
        gaps[i] = best
    return gaps


def exceptional(d, m):
    """Rightmost 2m vertices, their neighbours and the second short chain."""
    start = d - 2*m
    row = list(range(d))
    for h in range(start+1, d):
        row[h] = h-1
    for h in range(start+3, d, 2):
        row[h] = h-2
    return tuple(row), d-1


def survey(max_d=9, lp=False):
    cases = verified = 0
    for d in range(2, max_d+1):
        counts = Counter()
        examples = {}
        for row in ideals(d):
            gaps = cut_gaps(row)
            for i, root in enumerate(gaps):
                cases += 1
                examples.setdefault(root, (row, i))
                counts[root] += 1
                if lp and d <= 6:
                    g = decimal(root)
                    assert feasible(row, i, g-1e-6), (row, i, root)
                    if root != ONE:
                        assert not feasible(row, i, g+1e-6), (row, i, root)
                    verified += 1
        first = minimum(counts)
        second = minimum(x for x in counts if x != first)
        print('d', d, 'gaps', len(counts), 'min', first, counts[first],
              'next', second, counts[second], 'example', examples[second])
        print(' ', ' '.join(f'{a},{b},{c}:{counts[a,b,c]}'
              for a, b, c in sorted(counts, key=decimal)))
        assert first == ((1,-2,0) if d == 2 else crossing(1,-d,1))
        assert counts[first] == 1
        assert examples[first] == (tuple(range(d-1))+(d-2,), d-1)
        assert all(a == 1 for a, _, _ in counts)
        if d > 2:
            beta = (1, 1-d, 0)
            below = {x for x in counts if x != beta and smaller(x, beta) == x}
            expected = {crossing(1, -d, m): exceptional(d, m)
                        for m in range(1, d//2+1)}
            assert len(expected) == d//2 and below == set(expected)
            for x, cut in expected.items():
                assert counts[x] == 1 and examples[x] == cut
    print('PASS', cases, 'exact gaps,', verified, 'independent numerical LP checks')


if __name__ == '__main__':
    survey(lp='--lp' in sys.argv[1:])
