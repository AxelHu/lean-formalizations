"""Exact small tests and compressed multiplicity checks for the two large bases."""

from collections import Counter
from fractions import Fraction
from math import comb, gcd

TAGS = {
    2: (55, 3, 3, 3, 3, 3, 3, 0, 1, 2, 6, 6, 3, 1, 36),
    3: tuple(3 * t for t in (201, 19, 3, 5, 7, 2, 6, 3, 2, 3, 6, 74, 7, 49, 342)),
}
DIGITS = {2: ((0, 1), (0, 2), 4), 3: ((0, 1, 3), (0, 4, 8), 12)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def difference_counts(row, col):
    return Counter(x - y for x in row for y in col)


def component_sizes(row, col):
    adjacency = {x: {x - y for y in col} for x in row}
    left = set(row)
    sizes = []
    while left:
        cloud = {left.pop()}
        while True:
            step = {x for x in left if any(adjacency[x] & adjacency[y] for y in cloud)}
            if not step:
                break
            cloud.update(step)
            left.difference_update(step)
        sizes.append(len(cloud))
    return sorted(sizes)


def contact():
    col = (0, -1, -2)
    first, second = (0, 1, 4), (0, 2, 4)
    for row, sizes in ((first, [1, 2]), (second, [3])):
        counts = difference_counts(row, col)
        require(sorted(counts) == list(range(7)), "some base-seven digit is absent")
        require(sorted(counts.values()) == [1] * 5 + [2] * 2, "base-seven frequencies")
        require(component_sizes(row, col) == sizes, "base-seven sectors")
        print("base 7", row, "counts", [counts[i] for i in range(7)], "components", sizes)


def posterior_kernel(row, col):
    counts = difference_counts(row, col)
    return [
        [
            sum(Fraction(1, len(col) * counts[x - y]) for y in col if other - (x - y) in col)
            for other in row
        ]
        for x in row
    ]


def predictive_bound():
    row = (0, 2, 4)
    col = (0, -1, -2)
    kernel = posterior_kernel(row, col)
    vectors = ((6, (1, 1, 1)), (5, (1, 0, -1)), (3, (1, -2, 1)))
    for value, vec in vectors:
        for i, out in enumerate(kernel):
            left = sum(r * v for r, v in zip(out, vec, strict=True))
            require(6 * left == value * vec[i], "posterior eigenvalue")
    require(21**15 > 2 * 20**15, "convexity bound")
    for x, bound in ((2, 649), (1, 310)):
        require(Fraction(x, 3) ** 16 < Fraction(bound, 1000) ** 15, "component estimate")
    loss = Fraction(41, 1000)
    require(loss + loss**2 / 2 > Fraction(1, 24), "agreement exponent")
    print("connected table posterior spectrum: 1, 5/6, 1/2. Exponent > 1/48.")


def polynomial(coeffs, a):
    return sum(c * a**j for j, c in enumerate(coeffs))


def verify_axis(prime):
    p = prime
    src, alt, rad = DIGITS[p]
    tag = TAGS[p]
    masses = [Fraction(t, p**7) for t in tag]
    require(len(masses) == 15 and all(x >= 0 for x in masses), "tag signs")
    require(sum(masses) == 1, "tag total")
    require(sum(j * u for j, u in enumerate(masses)) == 3 * p, "derivative")
    require(polynomial(masses, 1 - Fraction(p - 1, p * p)) == Fraction(1, p), "moment")
    ordinary, sparse = difference_counts(src, src), difference_counts(src, alt)
    require(len(src) == len(alt) == p and ordinary[0] == p, "digit counts")
    require(sorted(ordinary.values()) == [1] * (p * p - p) + [p], "Sidon difference")
    require(sorted(sparse.values()) == [1] * (p * p), "sparse differences")
    digits = set(ordinary) | set(sparse)
    require(
        len(digits) == len({i % rad for i in digits}),
        "internal difference residues must be distinct",
    )
    high = p**7
    require((high - 1) * high < p**14, "row flags")
    # The high difference a*high-b lies in an interval of length high^2-1.
    # The remaining 14 digits give a difference range of diameter at most rad^14-1.
    span = (high**2 - 1) * rad**14 + (max(digits) - min(digits)) * sum(
        rad**i for i in range(14)
    )
    require(4 * span < p**48, "natural strong separation")

    # coefficients[i] counts output labels of multiplicity p^i.
    coefficients = [
        high
        * sum(
            t * comb(j, i) * (p * p - p) ** (j - i) * p ** (2 * (14 - j))
            for j, t in enumerate(tag)
            if j >= i
        )
        for i in range(15)
    ]
    inputs = p**42
    outputs = sum(coefficients)
    require(inputs == polynomial(coefficients, p), "total edge count")
    require(outputs == p**41, "total difference count")
    info_lost = Fraction(sum(i * n * p**i for i, n in enumerate(coefficients)), inputs)
    require(info_lost == 3, "entropy loss in base-p units")
    moment = Fraction(polynomial(coefficients, p * p), inputs)
    require(moment > 1, "missing repeated difference")
    dimensions = (Fraction(21, 48), Fraction(21, 48), Fraction(41, 48), (42 - info_lost) / 48)
    print(
        "base", p, "^48", "dimensions", *(str(x) for x in dimensions), "one-relation J", moment
    )
    return dimensions, moment


def main():
    contact()
    predictive_bound()
    d2, j2 = verify_axis(2)
    d3, j3 = verify_axis(3)
    require(d2 == d3, "marginal dimensions")
    require(gcd(2**48, 3**48) == 1, "power relation")
    require(j2 != j3, "one-relation witness")
    print("All integer and rational checks passed.")


if __name__ == "__main__":
    main()
