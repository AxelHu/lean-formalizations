"""Small exact checks for Sections 2–4. Run this file without Python -O."""

from itertools import combinations_with_replacement, product


def directions(prime, dimension):
    for v in product(range(prime), repeat=dimension):
        if next((a for a in v if a), 0) == 1:
            yield v


def support_tests(p, d):
    """Scalar multiples and row permutations do not affect either count."""
    pts = list(directions(p, d))
    vals = [
        tuple(int(bool(sum(a * b for a, b in zip(x, y)) % p)) for y in pts)
        for x in pts
    ]
    w = [sum(bool(a) for a in x) for x in pts]
    matrices = 0
    for k in range(2 * d + 1):
        for rows in combinations_with_replacement(range(len(pts)), k):
            assert any(
                sum(vals[i][j] for i in rows) <= (k // d) * w[j]
                for j in range(len(pts))
            )
            matrices += 1
    print("field", p, "coordinates", d, "nonzero row multisets", matrices)


def counts(src, dst, initial):
    width = initial
    for a, b in zip(src, dst):
        width = a * width // b
    return width


def minimum(src, dst):
    need = 1
    for a, b in reversed(list(zip(src, dst))):
        need = (b * need + a - 1) // a
    return need


def arity_tests():
    samples = list(product((1, 2, 3, 4), repeat=4))
    failures = 0
    for src in samples:
        for dst in samples:
            c = minimum(src, dst)
            assert counts(src, dst, c) > 0
            assert counts(src, dst, c - 1) == 0
            a = b = 1
            for x, y in zip(src, dst):
                a *= x
                b *= y
                if a < b:
                    break
            else:
                failures += int(c > 1)
    print(len(samples) ** 2, "tree pairs,", failures,
          "with sufficient level counts but no one-copy full-prefix solution")
    # Even the homogeneous capacities can all fit and yet integrality fails.
    assert minimum((3, 2), (2, 3)) == 2


def prepaid(d):
    """h_j = floor(log_2((b/q)^j)), no floating point, even observations."""
    q, b = 3 ** d, 4 ** d
    power, target, h = 1, 1, 0
    src, dst = [], []
    for j in range(1, 4097):
        power *= q
        target *= b
        old = h
        h = (target // power).bit_length() - 1
        assert power << h <= target < power << (h + 1)
        src.append(q << (h - old))
        dst.append(b)
        if j in (4, 16, 64, 256, 1024, 4096):
            c = minimum(src, dst)
            assert counts(src, dst, c) > 0
            assert counts(src, dst, c - 1) == 0
            print("d", d, "last even depth", 2 * j, "min copies", c)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for pair in [(2, 3), (3, 2), (5, 2)]:
        support_tests(*pair)
    arity_tests()
    for dimension in (1, 2, 3):
        prepaid(dimension)
