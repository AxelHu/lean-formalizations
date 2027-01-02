"""Finite test of the cyclic interpolation lemma. Python 3, no packages.

The arithmetic is over Z[zeta_n], not a numerical approximation to the
price. We choose the largest admissible charge difference on the tested
side to expose boundary terms. All k, j and all n translations are tested.
"""
from functools import lru_cache
from fractions import Fraction
from math import comb


def exponent(p, k):
    """Numerator phi(p^e) w_e(k), independent of e for k < p^e."""
    total = k
    q = 1
    while q * p <= k:
        total += (p - 1) * q * (k // (p*q))
        q *= p
    return total


class Cyclotomic:
    """Work modulo X^n-1, reducing modulo Phi_n only for valuation tests."""

    def __init__(self, p, e):
        self.n = n = p**e
        self.p = p
        self.phi = n - n//p
        self.zero = (0,) * n
        self.one = (1,) + (0,) * (n-1)

    def shift(self, a, power):
        k = power % self.n
        return a[-k:] + a[:-k]

    @staticmethod
    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    @staticmethod
    def sub(a, b):
        return tuple(x-y for x, y in zip(a, b))

    def mul(self, a, b):
        if a == self.one:
            return b
        if b == self.one:
            return a
        out = [0]*self.n
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(self.shift(b, i)):
                    out[j] += x*y
        return tuple(out)

    @lru_cache(maxsize=32768)
    def initial(self, a):
        """Order at pi = zeta-1 and residue after division by pi^order."""
        p, d, stride = self.p, self.phi, self.n//self.p
        # Eliminate the last block using 1 + X^stride + ... = 0.
        coef = [a[i]-a[d + i % stride] for i in range(d)]
        # Taylor shift X=1+pi. The d possible orders are distinct mod d.
        best = float("inf"), 0
        for i in range(d):
            b = sum(comb(j, i)*coef[j] for j in range(i, d))
            if b:
                j = 0
                while b % p == 0:
                    b //= p
                    j += 1
                # Phi_n(1)=p gives p/pi^d = -1 mod pi.
                best = min(best, (d*j+i, (b*(-1)**j) % p))
        return best

    def gaussian(self, m):
        """Rows of the integral Newton evaluation matrix for order m."""
        step = self.n//m
        rows = [[self.one] + [self.zero]*(m-1)]
        for _ in range(1, m):
            prev = rows[-1]
            rows.append([self.one] + [
                self.add(prev[j-1], self.shift(prev[j], step*j))
                for j in range(1, m)])
        return rows

    def nodes(self, base, count, step):
        out = self.one
        for a in range(count):
            out = self.sub(self.shift(out, base), self.shift(out, step*a))
        return out


def test(p, e, r):
    ring = Cyclotomic(p, e)
    n, m = p**e, p**r
    L = n//m
    assert L > 1 and m > 1
    full, small = ring.gaussian(n), ring.gaussian(m)
    for k in range(n):
        d = ring.nodes(k, k, 1)
        assert ring.initial(d)[0] == exponent(p, k)
        for s in range(n):
            value = ring.nodes(s, k, 1)
            assert ring.initial(ring.sub(value, ring.mul(d, full[s][k])))[1] == 0
            val, u = ring.initial(full[s][k])
            assert (u if val == 0 else 0) == comb(s, k) % p

    # All valuations are in units 1/phi(n). Test equal exponents on
    # both sides at the left endpoint of the allowed geometric interval.
    s0 = e-r
    theta = Fraction(s0*(p-1)+1, 2*s0*(p-1)+p)
    alpha = [(1-theta)*L*exponent(p, j)+(1-2*theta)*s0*j*ring.phi/m
             for j in range(m)]
    # The clipping estimate alone allows this larger non-geometric split.
    envelope = [L*exponent(p, j)-j*(L//p) for j in range(m)]
    tested = hits = max_drop = 0
    for k in range(n):
        K, a = divmod(k, L)
        assert exponent(p, k) == (exponent(p, a)+L*exponent(p, K)
                                   +(e-r)*K*(n-n//p)//m)
        residues = [[] for _ in range(m)]
        for s in range(n):
            # Newton coefficients by forward substitution, using no
            # estimate from the proof and no coefficient field division.
            coeff = []
            for h in range(m):
                v = full[(s+L*h) % n][k]
                for b, t in enumerate(coeff):
                    v = ring.sub(v, ring.mul(t, small[h][b]))
                coeff.append(v)
                val, ini = ring.initial(v)
                required = alpha[h] - alpha[K]
                assert val >= required, (p,e,r,k,h,s,val,required)
                if h > K:
                    assert val >= envelope[h] - envelope[K] >= required
                if (p,e,r,k,h,s) == (2,3,2,2,2,0):
                    # The envelope has a surviving off-diagonal term
                    # on the first low row, across a multiple of p.
                    assert val == 3 == envelope[h]-envelope[K]
                    assert required == 2
                residues[h].append(ini if val == required else 0)
                if h > K and val == required:
                    assert a > 0
                    assert not any(t % p == 0 for t in range(K+1,h+1))
                    hits += 1
                    max_drop = max(max_drop, h-K)
                tested += 1
        for h, row in enumerate(residues):
            assert row == row[:L]*m
            # Ordinary differences give the leading binomial coefficient.
            diff = row[:L]
            for order in range(L):
                if order >= a:
                    assert diff[0] == int(order == a and h == K), (p,e,r,k,h,order)
                diff = [(y-x) % p for x, y in zip(diff, diff[1:])]
    print(f"p={p} e={e} r={r} checked={tested} boundary={hits} max-jump={max_drop}")
    ring.initial.cache_clear()
    return tested, hits


def check_profiles():
    """Raw polynomial coefficients distinguish all one-pair levels."""
    for p in (2, 3, 5, 7):
        for e in range(1, 7):
            if p**e > 256:
                break
            earlier = [2*exponent(p, k) for k in range(p**e)]
            for r in range(1, e+1):
                L = p**(e-r)
                now = [2*exponent(p,k)-L*exponent(p,k//L) for k in range(p**e)]
                assert now[:L] == earlier[:L] and now[L] < earlier[L]
                assert all(a < b for a,b in zip(now, now[1:]))
                assert all(a <= b for a,b in zip(now,earlier))
                earlier = now
    print("Profiles strictly ordered, first change at p^(e-r), n <= 256.")


if __name__ == "__main__":
    assert __debug__, "Run without -O."
    rows = [test(p,e,r) for p, top in [(2,5),(3,3),(5,2),(7,2)]
            for e in range(2, top+1) for r in range(1,e)]
    check_profiles()
    print(f"TOTAL {sum(a for a,b in rows)} coefficients, "
          f"{sum(b for a,b in rows)} nonzero boundary terms.")
