"""Independent checks for PairingPrices.tex. Python 3.10+, no dependencies.

Use actual p-power cyclotomic arithmetic for the endpoint maps. Rational
powers of the uniformizer enter only as shifts of the resulting order.
The recovery test takes a rank of the entire piecewise function table.
Run in the same directory as check_cyclic.py.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from check_cyclic import Cyclotomic, exponent


def delta(p, j):
    return Q(1, (p - 1) * p ** (j - 1))


def digit(p, e, j):
    return delta(p, j) + Q(e - j, p**j)


def root_product(ring, factors):
    """Ascending coefficients of the product of Y^stride - zeta^a."""
    v = [ring.one]
    for stride, a in factors:
        w = [ring.zero] * (len(v) + stride)
        for j, c in enumerate(v):
            w[j] = ring.sub(w[j], ring.shift(c, a))
            w[j+stride] = ring.add(w[j+stride], c)
        v = w
    return v


def monic(ring, K, L, l, h):
    return root_product(ring, (
        [(1, a) for a in range(K)]
        + [(1, a) for _ in range(l) for a in range(L)]
        + [(ring.p, ring.p * a) for a in range(h * L)]
    ))


def check_endpoint(p, e):
    ring = Cyclotomic(p, e)
    n = ring.n
    gauss = ring.gaussian(p)
    entries = pivots = offdiag = 0
    for m in range(1, e+1):
        L = p**(e-m)
        upper = delta(p, m)
        lower = delta(p, m+1) if m < e else Q(0)
        trials = [(upper + lower) / 2]
        if m > 1:
            trials.append(upper)
        r = ring.one
        for i in range(1, L):
            r = ring.sub(r, ring.shift(r, i))
        ord_r, res_r = ring.initial(r)
        assert ord_r == ring.phi * Q(e-m, p**m)
        assert ring.initial(ring.sub(ring.shift(ring.one, L), ring.one)) == (L, 1)
        for degree in range(n):
            hl, K = divmod(degree, L)
            h, l = divmod(hl, p)
            poly = monic(ring, K, L, l, h)
            assert len(poly) == degree+1 and poly[-1] == ring.one
            d_low = ring.nodes(K, K, 1)
            d_high = ring.nodes(h*L*p, h*L, p)
            ord_d, res_d = ring.initial(ring.mul(d_low, d_high))
            assert ord_d == exponent(p, K) + p*exponent(p, h*L)
            for j in range(p):
                coeff = [(x, ring.mul(c, gauss[x % p][j]))
                         for x, c in enumerate(poly) if x % p >= j and c != ring.zero]
                for s in range(n):
                    u, kappa = divmod(s, L)
                    actual = ring.zero
                    # Evaluate directly in the input basis, with no use of
                    # the Newton coefficient or staggered valuation proof.
                    for x, t in coeff:
                        actual = ring.add(actual, ring.shift(t, s*x))
                    order, residue = ring.initial(actual)
                    for c in trials:
                        scale = ord_d + l*ord_r + (l-j)*ring.phi*c
                        assert order >= scale, (p, e, m, degree, j, s, c, order, scale)
                        got = residue if order == scale else 0
                        kink = c == upper
                        coeff_j = comb(l, j)*pow(u, l-j, p) if kink and j <= l else int(j == l)
                        want = res_d*res_r**l*comb(kappa, K)*comb(u, h)*coeff_j % p
                        assert got == want, (p, e, m, degree, j, s, c, got, want)
                        entries += 1
                        pivots += bool(got)
                        offdiag += bool(got) and l != j
    ring.initial.cache_clear()
    return entries, pivots, offdiag


def rank_mod(rows, p):
    pivots = {}
    for row in rows:
        a = [v % p for v in row]
        for j in sorted(pivots):
            if a[j]:
                a = [(x-a[j]*y) % p for x, y in zip(a, pivots[j])]
        if any(a):
            j = next(i for i,v in enumerate(a) if v)
            scale = pow(a[j], -1, p)
            pivots[j] = [x*scale % p for x in a]
    return len(pivots)


def two_digits(p):
    determinants = 0
    total = 0
    for r in range(p+1):
        for J in combinations(range(p), r):
            total += 1
            selected = set()
            for d in range(2*p-1):
                ds = range(max(0, d-p+1), min(d+1, p))
                rows = [j for j in J if j in ds]
                cols = ds[:len(rows)]
                if rows:
                    assert rank_mod([[comb(j, i) for i in cols] for j in rows], p) == len(rows)
                    determinants += 1
                selected.update((i,d-i) for i in cols)
            assert len(selected) == p*r
            for i,j in selected:
                assert not i or (i-1, j) in selected
                assert j == p-1 or (i, j+1) in selected
    return total, determinants


def marker(p, e, f):
    """Jumps of each rational common parameter as theta moves from 0 to 1."""
    top = delta(p, 1)
    breaks = {Q(0), top}
    breaks.update(delta(p, j) for j in range(2, e+1))
    breaks.update(top-delta(p, j) for j in range(2, f+1))
    breaks = sorted(breaks)
    changes = defaultdict(int)
    prev = Q(0)
    for left, right in zip(breaks, breaks[1:]):
        c = (left + right)/2
        m = max(j for j in range(1,e+1) if c < delta(p,j))
        n = max(j for j in range(1,f+1) if top-c < delta(p,j))
        u = Q(e-m,p**m)
        v = Q(f-n,p**n)
        K = u+v+top
        start = (left+u)/K
        end = (right+u)/K
        assert prev <= start < end <= 1
        changes[start,K] += 1
        changes[end,K] -= 1
        prev = end
    assert prev == 1
    return {k:Q(v) for k,v in changes.items() if v}


def rank_over_rationals(columns):
    pivots = {}
    for col in columns:
        v = dict(col)
        while v:
            j = min(v)
            if j not in pivots:
                pivots[j] = {k:x/v[j] for k,x in v.items()}
                break
            a = v[j]
            for k,x in pivots[j].items():
                v[k] = v.get(k,Q(0))-a*x
                if not v[k]:
                    del v[k]
    return len(pivots)


def recover(p, bound):
    columns = {(e,f): marker(p,e,f)
               for e in range(1,bound+1) for f in range(1,bound+1)}
    rank = rank_over_rationals(columns.values())
    assert rank == bound**2 - int(p == 2)
    if p == 2:
        small = [columns[i,j] for i,j in ((1,1),(2,2),(1,2),(2,1))]
        for term in set().union(*small):
            a,b,c,d = [m.get(term,0) for m in small]
            assert a+b == c+d
    return rank


if __name__ == "__main__":
    total = [0,0,0]
    for prime, levels in ((2,5),(3,3),(5,2),(7,2)):
        for e0 in range(1,levels+1):
            counts = check_endpoint(prime, e0)
            print("cyclotomic", prime, e0, counts, flush=True)
            total = [x+y for x,y in zip(total,counts)]
    print("tested, nonzero, off-diagonal", total)
    for prime in (2,3,5,7,11,13):
        subsets, minors = two_digits(prime)
        print("two-digit", prime, "subsets", subsets, "minors", minors, flush=True)
    for prime in (2,3,5,7,11):
        print("marker rank", prime, recover(prime,16), "of 256 columns", flush=True)
