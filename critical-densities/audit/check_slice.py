"""Independent small-slice checks and exact rational arithmetic for Chapter 10.

Python 3.11+, standard library. Assertions required. The tests of identities
on small slices are regression checks, not a proof for arbitrary n.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb

assert __debug__


def mean(values):
    values = list(values)
    return sum(values, F(0)) / len(values)


def variance(values):
    values = list(values)
    avg = mean(values)
    return mean((v - avg) ** 2 for v in values)


def contrast_check(n, m):
    sites = range(n)
    pairs = list(combinations(sites, 2))
    triples = list(combinations(sites, 3))
    words = list(map(frozenset, combinations(sites, m)))
    # Inhomogeneous quadratic weights, missing edges, and a genuine
    # third-order term. The first differences at zero are all equal.
    c = {(i, j): (3*i + j*j + i*j) % 7 for i, j in pairs}
    t = {v: (2*v[0] + v[1] + 4*v[2]) % 5 for v in triples}
    s = [sum(c[v] for v in pairs if i in v) for i in sites]
    C = sum(c.values())
    d = max(2*sum(t[v] for v in triples if i in v) for i in sites)
    alpha = F(comb(n-4, m-2), comb(n, m))

    def Q(S):
        return sum(c[v] for v in combinations(sorted(S), 2))

    def f(S):
        return sum(t[v] for v in combinations(sorted(S), 3))

    def R(S):
        return (Q(S) - F(m-1, n-2)*sum(s[i] for i in S)
                + F(m*(m-1), (n-1)*(n-2))*C)

    def contrast(S, i, j):
        def X(i):
            return int(i in S)
        rest = [k for k in sites if k != i and k != j]
        return sum((X(i)-X(l))*(X(j)-X(k))
                   for k in rest for l in rest if k != l)

    for S in words:
        total = sum(c[i, j]*contrast(S, i, j) for i, j in pairs)
        assert R(S)*(n-1)*(n-2) == total
    assert mean(map(R, words)) == 0
    assert all(sum(R(S) for S in words if i in S) == 0 for i in sites)
    projection = (sum(v*v for v in s) - F(2*C*C, n-1))/(n-2)
    assert variance(map(R, words)) == alpha*(sum(v*v for v in c.values())-projection)
    assert variance(Q(S)-R(S) for S in words) == (
        F(m-1, n-2)**2 * F(m*(n-m), n*(n-1)) * n * variance(s))
    assert mean(R(S)*f(S) for S in words) >= -2*alpha*(n-3)*C*d/((n-1)*(n-2))
    assert variance(map(f, words)) <= F(m*d*d, 4)
    return len(words)


def bounds():
    M = 1000001
    a, b, r, k = F(5, 6), F(75, 101), F(84, 100), 1-F(6, M)
    # Moments of x^j with weights 1, j and j^2, respectively.
    def m0(x):
        return 1/(1-x)
    def m1(x):
        return x*m0(x)**2
    def m2(x):
        return x*(1+x)*m0(x)**3

    def sums(c, x, y, z):
        mass = c*(m0(x)+m0(y)+z*m1(r))
        loss = mass+c*(m1(x)+m1(y)+z*m2(r))
        squares = c**2*(m0(x*x)+m0(y*y)+2*m0(x*y)
                        + 2*z*(m1(x*r)+m1(y*r))+z*z*m2(r*r))
        return mass, loss, squares

    lm, _, l2 = sums(F("24.994")*10**12/M**2, k*a, k*b, F(0))
    um, ub, u2 = sums(F("25.006")*10**12/M**2, a, b, 20/(M*r))
    assert l2 >= F("6714.55") and u2 <= F("6721.52")
    assert 2*(um-lm) <= F(".29") and um <= 248 and ub <= 1280
    assert F("24.994")*2*10**12/M**2 <= 51
    n = 10**6
    x, y, h = F(".207647"), F(".207650"), F(1, n)
    assert x <= F(".20764864052")-h < F(".20764864061")+h <= y
    amin, amax = F(".0270696"), F(".027071")
    assert amin <= x*(x-h)*(1-y)*(1-y-h)
    assert y*y*(1-x)**2/((1-h)*(1-2*h)*(1-3*h)) <= amax
    assert 4*amax*248*F(".29")*n/(n-1) <= 10
    assert 51*1280 + F(n*(2*248)**2, n-2) <= 312000
    assert y/(1-2*h) <= F(".21") and y*(1-x)/(1-h) <= F(".17")
    assert F(".21")**2*F(".17")*2*248*1280 <= 5000
    lower = amin*(F("6714.55")-312000*h)-10*h
    upper = amax*F("6721.52")+10*h+2*(5000*h+y*F(".29")**2/4)
    assert F("181.75") < lower < upper < F("181.98")
    print("Scaled lower and upper at the worst bounds:", lower, upper)
    print("PASS population, geometric series, row loss, covariance and endpoints")


if __name__ == "__main__":
    trials = [contrast_check(n, m) for n in range(4, 12) for m in range(2, n-1)]
    print("PASS", len(trials), "slices,", sum(trials), "subsets")
    bounds()
