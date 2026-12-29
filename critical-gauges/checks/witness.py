"""Exact checks for the triangular examples at s = 8/7, using rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

assert __debug__


def times(g, h):
    a, c, b = g
    d, f, e = h
    return a*d, a*f+c*e, b*e


def cost_sign(g):
    """Sign of phi^(8/7)(g) - 1 for a positive-diagonal triangular matrix."""
    a, c, b = g
    trace = a*a + c*c + b*b
    det = a*b
    assert det > 0
    disc = trace**2 - 4*det**2
    assert disc >= 0
    # Seven times the log cost equals the log of sigma_1^6 det.
    # Eight times sigma_1^6 det minus eight equals u + v sqrt(disc).
    u = det*(trace**3 + 3*trace*disc) - 8
    v = det*(3*trace**2 + disc)
    if u > 0:
        return 1
    w = v**2 * disc - u**2
    return (w > 0) - (w < 0)


def positive_lengths(signs, last):
    matrices = [(Q(2)**x, Q(2)*z, Q(2)**y)
                for x, y, z in product((-1, 1), (-1, 1), signs)]
    level = [(Q(1), Q(0), Q(1))]
    for length in range(1, last+1):
        level = [times(g, h) for g, h in product(matrices, level)]
        counts = Counter(cost_sign(x) for x in level)
        assert len(level) == len(matrices)**length
        assert (counts[-1] > 0) == (length == last)
        print(len(matrices), 'letters', length, 'steps',
              counts[-1], 'strict savings', counts[0], 'ties', counts[1], 'larger')


positive_lengths([1], 3)
positive_lengths([-1, 1], 2)
# 4^(-7/8)(1+sqrt(5)) < 1, by eighth powers.
def eighth(a, b):
    for _ in range(3):
        a, b = a*a + 5*b*b, 2*a*b
    return a, b


p, q = eighth(1, 1)
assert 4**7 - p > 0 and (4**7-p)**2 > 5*q**2
assert times((Q(1,2), 2, Q(1,2)), (Q(1,2), -2, Q(1,2))) == (Q(1,4), 0, Q(1,4))
print("PASS, contraction bound and opposite off-diagonal cancellation")
