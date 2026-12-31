"""Exact ranks on simple symmetric group modules via the tabloid pairing."""

from collections import Counter
from itertools import permutations, product
from math import factorial, prod

import numpy as np
from scipy.sparse import csc_matrix


def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for size in range(min(n, cap or n), 0, -1):
        for tail in partitions(n - size, size):
            yield (size,) + tail


def tableaux(shape, word=()):
    """Standard tableaux encoded by the row containing each letter."""
    if len(word) == sum(shape):
        yield word
        return
    for row, size in enumerate(shape):
        filled = word.count(row)
        if filled < size and (row == 0 or filled < word.count(row - 1)):
            yield from tableaux(shape, word + (row,))


def hook_dimension(shape):
    hooks = prod(
        length - col + sum(t > col for t in shape[row + 1 :])
        for row, length in enumerate(shape)
        for col in range(length)
    )
    return factorial(sum(shape)) // hooks


def tabloid_basis(shape):
    """All row words, including the nonstandard tabloids."""

    def fill(rows, word=()):
        if not any(rows):
            yield word
            return
        for row, left in enumerate(rows):
            if left:
                rows[row] -= 1
                yield from fill(rows, word + (row,))
                rows[row] += 1

    return {t: i for i, t in enumerate(fill(list(shape)))}


def signed_permutations(height):
    for perm in permutations(range(height)):
        inv = sum(y < x for j, x in enumerate(perm) for y in perm[j + 1 :])
        yield perm, (-1) ** inv


def columns(t, width):
    return [tuple(i for i, r in enumerate(t) if t[:i].count(r) == c) for c in range(width)]


def specht(shape, tabs):
    """Sparse columns of the integral standard polytabloid basis."""
    standard = list(tableaux(shape))
    assert len(standard) == hook_dimension(shape)
    signs = [list(signed_permutations(sum(r > c for r in shape))) for c in range(shape[0])]
    row_ids, values, boundaries = [], [], [0]
    for t in standard:
        cols = columns(t, shape[0])
        for arrangement in product(*signs):
            word = list(t)
            sign = 1
            for (perm, parity), col in zip(arrangement, cols):
                for i, row in zip(col, perm):
                    word[i] = row
                sign *= parity
            row_ids.append(tabs[tuple(word)])
            values.append(sign)
        boundaries.append(len(values))
    return csc_matrix(
        (values, row_ids, boundaries), shape=(len(tabs), len(standard)), dtype=np.int64
    )


def rank_mod(matrix, p):
    a = matrix.copy() % p
    r = 0
    for col in range(a.shape[1]):
        nz = np.flatnonzero(a[r:, col])
        if nz.size == 0:
            continue
        i = int(nz[0]) + r
        a[[i, r]] = a[[r, i]]
        v = a[r, col:] * pow(int(a[r, col]), -1, p) % p
        block = a[r + 1 :, col:]
        block[:] = (block - block[:, :1] * v[None, :]) % p
        r += 1
    return r


def major_count(shape):
    n = sum(shape)
    count = 0
    for t in tableaux(shape):
        index = sum(i for i in range(1, n) if t[i] > t[i - 1])
        count += index % n == 1 % n
    return count


def apply_dynkin(tabs, source, n):
    # Apply the factors from the largest cycle downwards. Its permutation
    # sends 1 to j and 1<i<=j to i-1. Taking inverse row indices implements
    # the action on columns of tabloid coordinates.
    out = source
    for j in range(n, 1, -1):
        preimage = np.array([tabs[t[j - 1 : j] + t[: j - 1] + t[j:]] for t in tabs])
        out = out - out[preimage, :]
    return out


def ranks(shape, primes):
    n = sum(shape)
    tabs = tabloid_basis(shape)
    basis = specht(shape, tabs)
    gram = (basis.T @ basis).toarray()
    image = apply_dynkin(tabs, basis, n)
    middle = (basis.T @ image).toarray()
    again = apply_dynkin(tabs, image, n)
    assert (again - n * image).nnz == 0
    # In characteristic zero the major-index multiplicity agrees.
    # The prime below gives a deterministic lower bound on the rank over Q.
    major = major_count(shape)
    assert rank_mod(middle, 1000003) == major
    for p in primes:
        dim = rank_mod(gram, p)
        assert (dim > 0) == (max(Counter(shape).values()) < p)
        if dim:
            r = rank_mod(middle, p)
            assert r <= min(major, dim)
            yield p, dim, r


def report():
    data = {}
    for n in range(1, 10):
        primes = [2, 3] + [p for p in (5, 7) if n in (1, p)]
        records = {p: [] for p in primes}
        for shape in partitions(n):
            if max(Counter(shape).values()) >= max(primes):
                continue
            for p, dim, r in ranks(shape, primes):
                records[p].append((shape, dim, r))
        for p, rows in records.items():
            print(f"degree {n}, prime {p}")
            for shape, dim, r in rows:
                print(" ", ".".join(map(str, shape)), dim, r)
            data[n, p] = {shape: r for shape, dim, r in rows if r}
            if n % p == 0:
                assert bool(data[n, p]) == (n >= 5)
    for n, p in [(4, 2), (8, 2), (9, 3), (16, 2), (25, 5), (27, 3), (49, 7)]:
        t = n
        total = types = 0
        while t % p == 0:
            t //= p
            parts = data[t, p]
            print(f"Lie_{p}({n}) order {n // t}:", parts)
            total += sum(parts.values())
            types += len(parts)
        print("nonprojective terms", total, "distinct", types)


if __name__ == "__main__":
    report()
