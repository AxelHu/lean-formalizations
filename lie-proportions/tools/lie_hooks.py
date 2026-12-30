"""Full hook calculation and checks independent of the recursion.

Hook labels are leg lengths starting at zero. The tests evaluate the
contraction followed by exterior multiplication on super Lyndon brackets.
Use NumPy, SciPy and python-flint. No files are needed besides this script.
"""

from functools import cache, lru_cache
from itertools import combinations
from math import comb

import numpy as np
from flint import nmod_mat
from scipy.sparse import csr_matrix


@cache
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in range(1, n) if n % d == 0)


def hooks(n):
    """Ordinary Lie multiplicities, by the Witt character on exterior powers."""
    previous = 0
    row = []
    for j in range(n+1):
        numerator = sum(
            mu(d) * (-1)**(j-j//d) * comb(n//d, j//d)
            for d in range(1, n+1) if n % d == j % d == 0
        )
        assert numerator % n == 0
        previous = numerator//n - previous
        assert previous >= 0
        row.append(previous)
    assert row.pop() == 0
    return row


def recurrence(n, p):
    """Return ordinary hooks, missing hooks, ordinary-square ranks,
    and the two restricted ranks (listed only at even indices)."""
    assert p > 2 and all(p % k for k in range(2, p))
    ordinary = hooks(n)
    loss = [0]*n
    center, free, plus = [0]*(n+1), [0]*(n+1), [0]*(n+1)
    if n % p:
        for j in range(0, n, 2):
            plus[j] = ordinary[j]
        return ordinary, loss, center, free, plus
    m = n//p
    small, _, _, f, g = recurrence(m, p)
    if m % p:
        for j, value in enumerate(small):
            pos = p*j+1 if not j % 2 else p*(j+1)-2
            loss[pos] += value
    else:
        for e in range(0, m+1, 2):
            # Both short and long ranges are closed at the left.
            if f[e]:
                assert 0 <= p*e-2 < p*e+2 <= n
                for j in range(p*e-2, p*e+2):
                    loss[j] += f[e]
            if g[e] - f[e]:
                assert g[e] > f[e] and p*(e+2) <= n
                for j in range(p*e+1, p*(e+2)-1):
                    loss[j] += g[e]-f[e]
    for j in range(n):
        center[j+1] = ordinary[j] - loss[j] - center[j]
        assert center[j+1] >= 0, (n, p, j)
        if j % 2 == 0:
            free[j] = center[j] + (0 if j % p else f[j//p])
            plus[j] = ordinary[j] + (0 if j % p else g[j//p])
            assert 0 <= free[j] <= plus[j], (n, p, j)
    if n % 2 == 0:
        free[n] = center[n] + f[m]
        plus[n] = g[m]
    assert center[n] == free[n] == plus[n] == 0
    return ordinary, loss, center, free, plus


def is_lyndon(s):
    return all(s < s[j:] for j in range(1, len(s)))


def pivots(n, j):
    for chosen in combinations(range(n), j):
        word = bytearray(n)
        for i in chosen:
            word[i] = 1
        w = bytes(word)
        if is_lyndon(w):
            yield w
        elif n % 2 == 0 and j % 4 == 2 and w[:n//2] == w[n//2:] and is_lyndon(w[:n//2]):
            yield w


@lru_cache(maxsize=160)
def bracket(w):
    """Integer expansion in binary words. A square of an odd word is halved."""
    if len(w) == 1:
        return {int(w[0]): 1}
    a = next(i for i in range(1, len(w)) if is_lyndon(w[i:]))
    left, right = w[:a], w[a:]
    sign = -(-1)**(sum(left)*sum(right))
    output = {}
    for i, x in bracket(left).items():
        for j, y in bracket(right).items():
            k = (i << len(right)) | j
            output[k] = output.get(k, 0) + x*y
            if left != right:
                k = (j << len(left)) | i
                output[k] = output.get(k, 0) + sign*x*y
    return {k: v for k, v in output.items() if v}


def encoded(w):
    return sum(b << i for i, b in enumerate(reversed(w)))


def matrix(rows, N):
    data, cols, ends = [], [], [0]
    for row in rows:
        for k, v in row.items():
            data.append(v)
            cols.append(k)
        ends.append(len(data))
    return csr_matrix((np.array(data, dtype=np.int64), cols, ends), shape=(len(ends)-1, N))


def contraction(n, x):
    """Annihilate one occupied place and create at any empty place.

    The signs count occupied slots with smaller binary index. Using the
    reverse order in both maps does not change their composite.
    """
    out = {}
    for i in range(n):
        if not x & (1 << i):
            continue
        y = x ^ (1 << i)
        for k in range(n):
            if y & (1 << k):
                continue
            exponent = (y % (1 << i)).bit_count() + (y % (1 << k)).bit_count()
            z = y | (1 << k)
            out[z] = out.get(z, 0) + (-1)**exponent
    return out


def direct(n, j, p):
    assert p <= 251
    words = list(pivots(n, j))
    ordinary, loss, center, _, _ = recurrence(n, p)
    size = len(words)
    assert size == ordinary[j] + ordinary[j-1]
    if not size:
        assert center[j] == 0
        return 0
    # Only pivot and one-step-neighbor coordinates enter the product.
    # This avoids matrices with 2**n columns at large n.
    rows = [contraction(n, encoded(w)) for w in words]
    keys = {k for row in rows for k in row}
    cols = {k: j for j, k in enumerate(keys)}
    def compress(vectors):
        return matrix(({cols[k]: v for k, v in r.items() if k in cols} for r in vectors), len(keys))

    def relevant(w):
        vector = bracket(w)
        assert vector[encoded(w)] == 1 and min(vector) == encoded(w)
        return vector

    assert 2**(n-1)*n*n < 2**63
    op = compress(rows)
    table = np.empty((size, size), dtype=np.uint8)
    for start in range(0, size, 48):
        end = min(size, start+48)
        basis = compress(relevant(w) for w in words[start:end])
        table[:, start:end] = (op @ basis.T).toarray() % p
    ans = nmod_mat(table.tolist(), p).rank()
    assert ans == center[j], (n, p, j, ans, center[j], loss)
    return ans


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for p in [3, 5, 7, 11]:
        for m in range(1, 65):
            recurrence(m*p, p)
    print("Arithmetic constraints passed")
    for n, p, top in [(3,3,2), (5,5,4), (6,3,5), (7,7,6), (9,3,8), (10,5,9),
                      (11,11,10), (12,3,11), (13,13,12), (14,7,13), (15,3,14), (15,5,14), (18,3,17),
                      (25,5,4), (27,3,4)]:
        print("checking", n, p, "losses", recurrence(n,p)[1], flush=True)
        print("ranks", [direct(n, j, p) for j in range(1, top+1)], flush=True)
        bracket.cache_clear()
