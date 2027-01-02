"""Integer and combinatorial cross-checks for the binary stencils.

Use CPython 3.11 or newer without -O. All arithmetic here is exact.
"""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import gcd, prod
from operator import xor


def sign(word):
    return (-1) ** word.count(0)


def syndrome(word):
    return reduce(xor, (i for i, a in enumerate(word, 1) if a), 0)


def cosets(q):
    r = q - 1
    buckets = [{} for _ in range(q)]
    for x in product(range(2), repeat=r):
        buckets[syndrome(x)][x] = sign(x)
    assert all(len(row) * q == 2**r for row in buckets)
    return buckets


def offset(stencil):
    return {tuple(3 * x - 1 for x in a): w for a, w in stencil.items()}


def add(target, stencil, coefficient):
    for x, w in stencil.items():
        target[x] += coefficient * w


def summed(stencils):
    result = Counter()
    for stencil in stencils:
        add(result, stencil, 1)
    return result


def tensor(parts):
    for terms in product(*(p.items() for p in parts)):
        yield sum((point for point, _ in terms), ()), prod(w for _, w in terms)


def accumulate(result, parts, coefficient):
    for x, w in tensor(parts):
        result[x] += coefficient * w


def verify_coefficients(n, stencil, value):
    """Expand every actual point in the monomial basis, including lower terms."""
    assert all(len(x) == n and all(t in (-1, 0, 1, 2) for t in x) for x in stencil)
    # Sequential tensor contraction. Merge equal remaining suffixes at
    # each step, without forming the full point-by-monomial matrix.
    rows = {(0, x): w for x, w in stencil.items() if w}
    for i in range(n):
        nxt = Counter()
        for (code, point), w in rows.items():
            if w:
                tail = point[1:]
                nxt[code, tail] += w
                nxt[code | (1 << i), tail] += w * point[0]
        rows = nxt
    assert rows[(1 << n) - 1, ()] == value
    assert all(c == 0 or j == (1 << n) - 1 for (j, _), c in rows.items())
    return 1 << n


def two_adic_stencil(stencil, n, d):
    """Combine two integer formulas without dividing the answer in Q."""
    unit = {(0,): -1, (1,): 1}
    pair = {(0, 0): 1, (1, 1): -2, (2, 2): 1}
    other = 2 ** (n // 2)
    assert gcd(d, other) == 2
    a = pow(d // 2, -1, other // 2)
    b = (2 - a * d) // other
    assert a * d + b * other == 2
    result = Counter()
    add(result, stencil, a)
    accumulate(result, [pair] * (n // 2) + [unit] * (n % 2), b)
    assert sum(w != 0 for w in result.values()) * (n + 1) >= 2 ** (n + 1)
    return verify_coefficients(n, result, 2)


def check_cosets():
    tests = 0
    for q in (4, 8):
        n = q - 1
        b = 3 ** (q // 2 - 1)
        d = b * (3 ** (q // 2) - 1) // q
        assert d % 4 == 2
        for f in cosets(q):
            g = Counter(offset(f))
            add(g, f, -b)
            tests += verify_coefficients(n, g, d)
            tests += two_adic_stencil(g, n, d)
    # Separate Walsh transform using no polynomial expansion.
    n = 15
    v = [int(syndrome(tuple((j >> i) & 1 for i in range(n))) == 0) for j in range(1 << n)]
    for i in range(n):
        for j in range(len(v)):
            if not j & (1 << i):
                k = j | (1 << i)
                v[j], v[k] = v[j] + v[k], v[j] - v[k]
    assert v[0] == 2**11
    assert Counter(j.bit_count() for j, c in enumerate(v) if c) == {0: 1, 8: 15}
    assert all(c in (0, v[0]) for c in v)
    return tests, len(v)


def check_packing():
    # Enumerate all base representatives and test actual disjointness in both boxes.
    n, side = 3, 9
    code = cosets(n + 1)[0]
    reps = {(0,) * n} | {tuple(int(i == j) for i in range(n)) for j in range(n)}
    seen = set()
    count = 0
    for v in product(range(1, side - 2), repeat=n):
        if tuple(i % 2 for i in v) not in reps:
            continue
        for box, st in enumerate((code, offset(code))):
            for c in st:
                point = tuple(i + j for i, j in zip(v, c))
                assert all(0 <= x < side for x in point)
                assert (box, point) not in seen
                seen.add((box, point))
        count += 1
    assert count == (side - 3) ** n // len(code)
    return count, len(seen)


def outer(q, p):
    # The p+1 check columns are (1,a) and (0,1).
    m, h = p + 1, q // p
    code = []
    for z in product(range(p), repeat=m):
        if sum(z[:-1]) % p or (sum(i * z[i] for i in range(p)) + z[-1]) % p:
            continue
        for y in product(range(h), repeat=m - 1):
            digits = y + ((-sum(y)) % h,)
            code.append(tuple(a * h + b for a, b in zip(z, digits)))
    assert len(code) == p ** (m - 2) * h ** (m - 1)
    mult = Counter()
    for c in code:
        for i in range(m):
            for a in range(q):
                mult[c[:i] + (a,) + c[i + 1 :]] += 1
    exc = {x: 1 - mult[x] for x in product(range(q), repeat=m) if mult[x] != 1}
    good_inside = (p**m - p ** (m - 2)) * h**m
    # A row with one leftover digit can still meet a line.
    good_outside = (q - p * h) * m * len(code)
    assert len(exc) == q**m - good_inside - good_outside
    return code, exc


def full_correction(q, p):
    m = p + 1
    r = q - 1
    n = r * (m + 1)
    b = 3 ** (q // 2 - 1)
    d = b * (3 ** (q // 2) - 1) // q
    f = cosets(q)
    g = [offset(h) for h in f]
    h0 = Counter(g[0])
    add(h0, f[0], -b)
    E = summed(f)
    code, exc = outer(q, p)
    result = Counter()
    for c in code:
        accumulate(result, [g[i] for i in c] + [E], 1)
        accumulate(result, [f[i] for i in c] + [E], -(b**m))
    # Remove the second-order remainder by the pair of earliest differences.
    # Each pair can choose its own two syndromes. The others are left intact.
    for i, j in combinations(range(m), 2):
        left, right = (i + 1) % q, (j + 2) % q
        delta_i = Counter(g[left])
        delta_j = Counter(g[right])
        add(delta_i, f[left], -b)
        add(delta_j, f[right], -b)
        compressed = Counter(
            tuple(a for k, a in enumerate(c) if k != i and k != j) for c in code
        )
        for labels, count in compressed.items():
            entries = iter(labels)
            parts = []
            for k in range(m):
                if k == i:
                    parts.append(delta_i)
                elif k == j:
                    parts.append(delta_j)
                else:
                    parts.append((f if k < j else g)[next(entries)])
            accumulate(result, parts + [E], -count * b ** (j - 1))
    for x, c in exc.items():
        accumulate(result, [f[i] for i in x] + [h0], c * b ** (m - 1))
    value = b ** (m - 1) * d
    tests = verify_coefficients(n, result, value)
    tests += two_adic_stencil(result, n, value)
    return n, len(code), len(exc), tests


def check_outer_sharing(q, p):
    """Check simultaneous service, counting complete boxes rather than just points."""
    m, h = p + 1, q // p
    labels = tuple(product(range(q), repeat=m))
    classes = {}
    for x in product(range(h * p), repeat=m):
        z = tuple(a // h for a in x)
        key = (sum(z[:-1]) % p, (sum(i * z[i] for i in range(p)) + z[-1]) % p, sum(x) % h)
        classes.setdefault(key, []).append(x)
    assert len(classes) == p * p * h
    recipes = []
    loads = Counter()
    base_code, base_exc = outer(q, p)
    group_size = len(base_code)
    for shift in labels:
        seen = set()
        for cl in classes.values():
            code = [tuple((i + j) % q for i, j in zip(c, shift)) for c in cl]
            assert len(code) == group_size
            assert not seen.intersection(code)
            seen.update(code)
            lines = Counter()
            for i in range(m):
                for c in code:
                    for a in range(q):
                        lines[c[:i] + (a,) + c[i + 1 :]] += 1
            missed = {x for x in labels if lines[x] != 1}
            assert len(missed) == len(base_exc)
            loads.update(missed)
            recipes.append(code)
    assert min(loads.values()) == max(loads.values()) == len(classes) * len(base_exc)
    # Give each exception a free letter on the spare block.
    slots = [divmod(i, q) for i in range(max(loads.values()))]
    assert len(set(slots)) == len(slots) and len(slots) % q == 0
    # For the higher-order correction, combine projected centers before labelling the pair.
    assert len(recipes) % q**2 == 0
    for i, j in combinations(range(m), 2):
        seen = set()
        for k, cl in enumerate(recipes):
            batch, slot = divmod(k, q * q)
            letter_i, letter_j = divmod(slot, q)
            projected = {
                tuple(
                    letter_i if a == i else letter_j if a == j else x for a, x in enumerate(c)
                )
                for c in cl
            }
            for x in projected:
                assert (batch, x) not in seen
                seen.add((batch, x))
    return len(recipes), len(recipes) // q**2, max(loads.values())


def check_matrix_bound():
    # A three-row local example with no zero columns. Its raw term count
    # is less than twice the rank. The full-pass term in the estimate matters.
    triples = [((1, 0), (1, 0)), ((1, 2), (0, 1)), ((1, 0), (1, -1))]
    assert [[sum(u[i] * v[j] for u, v in triples) for j in range(2)] for i in range(2)] == [
        [2, 0],
        [0, 2],
    ]

    # Enumerate parity rank-one terms, checking the joint-support bound
    # without extending the field. Bits encode a vector of length two.
    def rank(values):
        return min(2, len(set(values) - {0}))

    def outer_product(u, v):
        return (v if u & 1 else 0) | ((v << 2) if u & 2 else 0)

    terms = list(product(range(1, 4), repeat=2))
    count = 0
    for rows in product(terms, repeat=4):
        rels = []
        for coeff in product(range(2), repeat=len(rows)):
            if (
                reduce(xor, (outer_product(u, v) for r, (u, v) in zip(coeff, rows) if r), 0)
                == 0
            ):
                rels.append(coeff)
        covered = [t for i, t in enumerate(rows) if any(v[i] for v in rels)]
        assert sum(rank(x) for x in zip(*covered)) <= len(covered)
        count += 1
    return count


def check_parameters():
    count = 0
    for a in range(2, 13):
        q = 2**a
        r, w = q - 1, q // 2
        assert (pow(3, w, 4 * q) - 1) % (4 * q) == 2 * q
        main = 2 * 2 ** (r - a)
        correction = 2 * 3 ** (r // 2)
        assert (main + correction) * (r + 1) >= 2 ** (r + 1)
        assert (main + correction) * (r + 1) <= 6 * 2**r
        count += 1
    return count


if __name__ == "__main__":
    assert __debug__
    print("coset monomials, independent Walsh entries", check_cosets())
    print("packed bases, actual queries", check_packing())
    for prime in (2, 3):
        print("outer correction n, centers, exceptions, monomials", full_correction(4, prime))
    for q, prime in ((8, 3), (8, 5), (16, 3), (32, 2)):
        centers, exceptions = outer(q, prime)
        print("incidence q, p, centers, exceptions", q, prime, len(centers), len(exceptions))
    for prime in (2, 3):
        print("shared recipes, boxes per pair and peak repairs", check_outer_sharing(4, prime))
    print("joint binary rank cases", check_matrix_bound())
    print("parameter cases", check_parameters())
