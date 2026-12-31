"""Classify the possible inverse gaps, independently of the cut enumeration.

A potential is (n,m) for n - m*delta. All decisions, including sorting
and the two-price test, are exact. By default build the first examples
up to dimension 48. Recompute all gaps from the examples through 16
using the separate path algorithm. With --all-cuts, compare with every
cut through dimension nine as well.
"""

from collections import Counter
from functools import cmp_to_key, cache
from math import isqrt
import sys

from individual import cut_gaps, ideals

ORIGIN = (0, 0)
UNIT = (1, 0)
SHORT = (1, 1)
GAP = (0, -1)


def spectrum(d):
    """Root codes (b,c) stand for X^2 - bX + c, with X the larger root."""
    assert d >= 2
    for b in range(1, max(d, 3)):
        yield b, 0
    for b in range(3, d + 1):
        for m in range(1, min(b - 2, d//2) + 1):
            yield b, m
        for h in range(1, (d - b - 1)//2 + 1):
            disc = b*b + 4*h
            rad = isqrt(disc)
            if rad*rad == disc:
                continue
            k = (b + rad)//2
            if h <= ((b - 1)//2)*(k - 1) - b % 2:
                yield b, -h


def birth(b, c):
    if c > 0:
        return max(b, 2*c)
    if c == 0:
        return 2 if b <= 2 else b + 1
    return b - 2*c + 1


def diff(x, y):
    return x[0] - y[0], x[1] - y[1]


def move(x, step):
    n, m = x
    return n + (1 if step == '+' else -1), m + (step == '+')


def sig(x):
    return (x > 0) - (x < 0)


@cache
def sign(b, c, n, m):
    # sign(n - m*delta) = sign(n*X - m). Use a single squaring
    # only when the rational and radical terms have opposite signs.
    if c == 0:
        return sig(n*b - m)
    linear = n*b - 2*m
    if n == 0 or sig(linear) == sig(n):
        return sig(linear)
    return sig(n)*sig(n*n*(b*b - 4*c) - linear*linear)


def paths(b, c):
    if c > 0:
        length = b - c - 1
        t = min(length, c - 1)
        return '-'*t + '+'*t + '+-'*(c - 1 - t) + '+', '-'*length
    if c == 0:
        return '+', '+' + '-'*(b-1)
    k = (b + isqrt(b*b - 4*c))//2
    groups = (b-1)//2
    right = '+-'
    if b % 2 == 0:
        right += '-'
    left = -c
    for j in range(groups):
        pairs = min(left, k-1-int(j == 0 and b % 2 == 1))
        left -= pairs
        right += '-+'*pairs + '-'
        if j+1 < groups:
            right += '-'
    assert left == 0
    return '+', right


def example(b, c):
    """Check the potential and return the ideal and point prefix at first occurrence."""
    d = birth(b, c)
    if c == 0 and b <= 2:
        return ((0, 1), 0) if b == 1 else ((0, 0), 1)
    p, q = paths(b, c)
    vertices = {ORIGIN}

    def trace(word):
        curr = ORIGIN
        for ch in word:
            curr = move(curr, ch)
            vertices.add(curr)
        return curr

    u = trace(p)
    low = trace(q)
    assert len(vertices) == d, (b, c, p, q)
    # U = 1-m*delta, R = -N + M*delta. The two path tests give an
    # identical polynomial to the one being tested, also for c = 0.
    assert u[0] == 1
    assert 1 + u[1] - low[0] == b
    assert u[1] - low[1] == c

    def compare(x, y):
        return sign(b, c, *diff(x, y))

    values = sorted(vertices, key=cmp_to_key(compare))
    assert values[0] == low
    i = values.index(ORIGIN) + 1
    assert values[i] == u
    assert compare(u, GAP) >= 0 and compare(diff(u, low), UNIT) >= 0
    assert all(compare(v, w) < 0 for v, w in zip(values, values[1:]))
    rows = []
    for h, y in enumerate(values):
        first = h
        for j, x in enumerate(values[:h]):
            width = diff(y, x)
            if compare(width, SHORT) <= 0:
                first = min(first, j)
            else:
                assert compare(width, UNIT) >= 0, (b, c, width)
        assert not rows or first >= rows[-1]
        rows.append(first)
    return tuple(rows), i


def check(top=48, full=16, all_cuts=False):
    # For every new value, test every pair of potential values and both
    # extremal paths. No earlier values are removed in larger dimensions.
    seen = set()
    recomputed = 0
    for d in range(2, top+1):
        entries = set(spectrum(d))
        assert seen <= entries
        for b, c in sorted(entries - seen):
            assert birth(b, c) == d
            # Except for the integer code, no reducible quadratic occurs.
            if c:
                disc = b*b - 4*c
                assert isqrt(disc)**2 != disc
            rows, i = example(b, c)
            assert len(rows) == d
            if d <= full:
                assert cut_gaps(rows)[i] == (1, -b, c), (b, c, rows, i)
                recomputed += 1
        if all_cuts and d <= 9:
            counts = Counter(x for row in ideals(d) for x in cut_gaps(row))
            assert set(counts) == {(1, -b, c) for b, c in entries}
            print('all cuts', d, sum(counts.values()), 'values', len(counts))
        if d <= 12 or not d % 8:
            print('dimension', d, 'values', len(entries), 'new', len(entries - seen))
        seen = entries
    print('PASS', len(seen), 'births through', top,
          'including', recomputed, 'path recomputations through', full)


if __name__ == '__main__':
    check(all_cuts='--all-cuts' in sys.argv[1:])
