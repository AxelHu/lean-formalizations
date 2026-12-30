"""Independent exact checks for the exponential approximation of Lie powers.

This file uses no representation theory library.  'd = 0' means the
multilinear calculation, with a factorial denominator at each degree.
Integer coefficients only.  Assertions must be enabled.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, gcd, log10


def exact(x, y):
    q, r = divmod(x, y)
    assert not r
    return q


@cache
def divisors(n):
    return [j for j in range(1, n + 1) if n % j == 0]


@cache
def mu(n):
    return 1 if n == 1 else -sum(mu(j) for j in divisors(n) if j < n)


def power(n, p):
    while n % p == 0:
        n //= p
    return n == 1


def lie(n, d):
    if not d:
        return factorial(n - 1)
    return exact(sum(mu(k) * d ** (n // k) for k in divisors(n)), n)


@cache
def binomial(n, i):
    return comb(n, i)


def generators(N, d, p):
    """Small generators A, full generators D, and omitted primitives E.

    For the latter two we keep the degree-one space in E. Thus H counts
    its entire symmetric algebra, and 1-D=(1-dz)H. Use the log derivative
    of H to determine H_n apart from the as yet unknown linear term E_n.
    """
    b = [0]
    a, large, omitted = [0], [0], [0]
    h, dh = [1], [0]
    for n in range(1, N + 1):
        if d:
            b.append(d * comb(d+n-2, n-1) - comb(d+n-1, n))
            known = sum(j * omitted[j] for j in divisors(n) if j < n)
            total = d * h[n-1]
        else:
            b.append(n - 1)
            known = 0
            total = n * h[n-1]
        part = b[n] if n % p else 0
        for i in range(1, n):
            coefficient = 1 if d else binomial(n, i)
            known += coefficient * dh[i] * h[n-i]
            if i % p == 0:
                part += coefficient * b[i] * a[n-i]
        a.append(part)
        change = total - exact(known, n)
        assert change >= 0
        omitted.append(change if power(n, p) else 0)
        large.append(change - omitted[n])
        h.append(total - large[n])
        dh.append(n*h[n] - sum(
            (1 if d else binomial(n, i)) * dh[i] * h[n-i] for i in range(1, n)
        ))
        assert 0 <= large[n] + omitted[n] <= lie(n, d)
        assert not a[n] or n % p
    return b, a, large, omitted


def necklaces(A, d):
    """Scaled primitive degree word sums and all words divided by length.

    The logarithmic derivative gives integer tables T_k. With the alphabet
    letter of weight i now counted A_i**k times, invert proper powers on
    the length of the *word*, not on the degrees of individual vectors.
    """
    N = len(A) - 1
    kept, all_words = [0]*(N+1), [0]*(N+1)
    for k in range(1, N+1):
        if not mu(k):
            continue
        c, t = [0], [0]
        for m in range(1, N//k+1):
            coefficient = 1 if d else exact(factorial(k*m), factorial(m)**k)
            c.append(coefficient * A[m]**k)
            t.append(m*c[m] + sum(
                (1 if d else binomial(k*m, k*i)) * c[i] * t[m-i]
                for i in range(1, m)
            ))
            kept[k*m] += mu(k)*t[m]
            if k == 1:
                all_words[m] = t[m]
    return [0] + [exact(kept[n], n) for n in range(1, N+1)], all_words


def parse(word):
    """Return the increasing prefix length and block lengths."""
    ends = []
    i = len(word) - 2
    end = len(word)
    while i >= 0:
        if word[i] > word[i+1]:
            ends.append(end-i)
            end = i
            i -= 1
        i -= 1
    return end, tuple(reversed(ends))


def groups(blocks, p):
    lengths = []
    for b in blocks:
        if b % p:
            lengths.append(b)
        elif lengths:
            lengths[-1] += b
    return tuple(lengths)


def repeated(word):
    return any(word == word[:j] * (len(word)//j) for j in divisors(len(word))[:-1])


def direct(d, p, N):
    """Direct disjoint counts of the two exceptional types in the paper."""
    b, a, _, _ = generators(N, d, p)
    kept, logarithm = necklaces(a, d)
    for n in range(2, N+1):
        counts = Counter()
        for word in product(range(d), repeat=n):
            start, blocks = parse(word)
            if start:
                continue
            if len(blocks) == 1:
                counts['block'] += 1
            lengths = groups(blocks, p)
            if not lengths:
                counts['zero'] += Fraction(n, len(blocks))
            elif blocks[0] % p:
                counts['generator'] += len(lengths) == 1
                typ = 'power' if repeated(lengths) else 'primitive'
                counts[typ] += Fraction(n, len(lengths))
        assert counts['block'] == b[n] and counts['generator'] == a[n]
        assert counts['primitive'] == n*kept[n]
        assert counts['primitive'] + counts['power'] == logarithm[n]
        assert d + counts['zero'] + logarithm[n] == d**n


def switches():
    """Verify the eleven-position switch in every short adjacent context."""
    count = 0
    outside = [w for j in range(3) for w in product(range(4), repeat=j)]
    outside += [(3, 0)*4, (2, 0, 1)*3, (3, 2, 1, 0, 3), (3, 0, 1, 1)]
    for p, u, v in [(2, 3, 5), (3, 2, 4), (5, 2, 3), (7, 2, 3)]:
        for a, b in product(outside, repeat=2):
            for lo, hi in product(range(9), product((2, 3), repeat=3)):
                low = (0,)*lo + (1,)*(8-lo)

                def state(t):
                    word = list(low)
                    for i, h in zip((0, t, u+v), hi):
                        word.insert(i, h)
                    prefix, blocks = parse(a + tuple(word) + b)
                    return prefix, blocks, groups(blocks, p)

                left, A, x = state(u)
                right, B, y = state(v)
                assert left == right and len(A) == len(B) and len(x) == len(y)
                i, j = (t for t in range(len(A)) if A[t] != B[t])
                assert j == i+1 and A[i:j+1] == (u, v) and B[i:j+1] == (v, u)
                k, l = (t for t in range(len(x)) if x[t] != y[t])
                assert l == k+1 and x[k] == u and y[k] == v
                assert x[l]-v == y[l]-u >= 0
                count += 1
    print(count, "switch pairs, including prefixes and trailing divisible blocks")


def trace_checks():
    count, proper = 0, 0
    for p in (2, 3, 5, 7):
        for n in range(2*p, 201, p):
            m = n//p
            for s in range(1, m):
                def term(b):
                    return comb(m//b, s//b) * p**(s//b)

                terms = [mu(b)*term(b) for b in divisors(gcd(m, s)) if b % p]
                trace = exact(-sum(terms), n)
                assert -3*n*trace >= 2*term(1)
                proper += int(len(terms) > 1)
                count += 1
    print(count, "cycle traces,", proper, "with additional candidate divisors")


def series(d, p, N):
    b, a, large, missing = generators(N, d, p)
    qa, log_a = necklaces(a, d)
    qd, log_d = necklaces(large, d)
    _, log_b = necklaces([v if i % p == 0 else 0 for i, v in enumerate(b)], d)
    for n in range(1, N+1):
        tensor = d**n if d else factorial(n)
        assert tensor == (d if d else int(n == 1)) + log_b[n] + log_a[n]
        correction = (sum(j*missing[j] for j in divisors(n)) if d else n*missing[n])
        assert tensor == correction + log_d[n]
        dim = lie(n, d)
        assert 0 <= qa[n] <= dim and 0 <= qd[n] <= dim-missing[n]
        assert (tensor-n*qa[n])*101**n <= 560*n*tensor*100**n
        if n % p and n > 1:
            assert missing[n] == 0
    dim = lie(N, d)

    def ratio(lost):
        return 'zero' if lost == 0 else f'{log10(lost)-log10(dim):.4f}'

    print(f'd={d or "labels"} p={p} n={N} log10 relative dimension losses '
          f'A={ratio(dim-qa[N])} D={ratio(dim-qd[N])} E={ratio(missing[N])}')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for d, N in [(2, 14), (3, 9)]:
        for p in [2, 3, 5]:
            direct(d, p, N)
    print("Block and weighted primitive-word identity verified by enumeration")
    switches()
    trace_checks()
    for d in [2, 3, 0]:
        for p, N in [(2, 512), (3, 243), (5, 125)]:
            series(d, p, N)
