"""Check the common tangent on a correlated two-position array by exact Taylor arithmetic.

We compare a two-step posterior experiment and the experiment built
after marginalizing to one position. They have the same value and
first variation, but in general the quadratic coefficients differ.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


@dataclass(frozen=True)
class Jet:
    value: Fraction = Fraction(0)
    first: Fraction = Fraction(0)
    second: Fraction = Fraction(0)

    def __add__(self, other):
        return Jet(
            self.value + other.value, self.first + other.first, self.second + other.second
        )

    def __mul__(self, other):
        return Jet(
            self.value * other.value,
            self.value * other.first + self.first * other.value,
            self.value * other.second + self.first * other.first + self.second * other.value,
        )

    def __truediv__(self, other):
        value = self.value / other.value
        first = (self.first - value * other.first) / other.value
        second = (self.second - first * other.first - value * other.second) / other.value
        return Jet(value, first, second)


ONE = Jet(Fraction(1))
ZERO = Jet()
CELLS = ((0, 2), (1, 2))


def normalize(law):
    total = sum(law.values(), ZERO)
    return {k: w / total for k, w in law.items()}


def initial():
    law = {}
    words = list(product((0, 1), repeat=2))
    for arr in product(words, repeat=4):
        weight = ONE
        for x in arr[:2]:
            for y in arr[2:]:
                # A pair tilt that interacts across positions. Given all
                # columns, the two rows are still independent, and conversely.
                slope = (x[0] - y[1]) ** 2 + 2 * x[1] * y[0] + y[1] * x[0] * x[1]
                weight *= Jet(Fraction(1), Fraction(slope))
        law[arr] = weight
    return normalize(law)


def retain(arr, cell):
    i, j = cell
    other = tuple(word for pos, word in enumerate(arr) if pos not in cell)
    output = tuple(x - y for x, y in zip(arr[i], arr[j], strict=True))
    return other, output


def run(law):
    paths = {(arr,): w for arr, w in law.items()}
    for cell in CELLS:
        classes = defaultdict(dict)
        for arr, w in law.items():
            classes[retain(arr, cell)][arr] = w
        posterior = {key: normalize(fiber) for key, fiber in classes.items()}
        steps = {}
        for history, w in paths.items():
            for new, p in posterior[retain(history[-1], cell)].items():
                steps[history + (new,)] = w * p
        paths = steps
    return paths


def at_site(arr, i):
    return tuple((word[i],) for word in arr)


def project(law, observable):
    out = defaultdict(Jet)
    for key, w in law.items():
        out[observable(key)] += w
    return out


def check_site(law, paths, i):
    local = project(law, lambda arr: at_site(arr, i))
    cell = project(local, lambda arr: (arr[0], arr[2]))
    row = project(local, lambda arr: arr[0])
    col = project(local, lambda arr: arr[2])
    for arr, w in local.items():
        a, b, c, d = arr
        r = sum(row[x].first for x in (a, b)) * 2
        s = sum(col[y].first for y in (c, d)) * 2
        pair = sum(
            4 * cell[x, y].first - 2 * row[x].first - 2 * col[y].first
            for x in (a, b)
            for y in (c, d)
        )
        if w.first != w.value * (r + s + pair):
            raise ArithmeticError("one-cell decomposition failed")

    actual = project(paths, lambda history: tuple(at_site(arr, i) for arr in history))
    predicted = run(local)
    if actual.keys() != predicted.keys():
        raise ArithmeticError("projected support mismatch")
    for path, w in actual.items():
        v = predicted[path]
        if (w.value, w.first) != (v.value, v.first):
            raise ArithmeticError("linear term mismatch")
    changed = sum(abs(w.second - predicted[path].second) for path, w in actual.items())
    print("position", i, "records", len(actual), "L1 of quadratic discrepancy", changed)
    return changed


def main():
    law = initial()
    paths = run(law)
    if sum(paths.values(), ZERO) != ONE:
        raise ArithmeticError("unnormalized record law")
    print("two-bit rows and columns,", len(law), "arrays,", len(paths), "records")
    changed = sum(check_site(law, paths, i) for i in range(2))
    if changed == 0:
        raise ArithmeticError("no interaction detected at second order")
    print("Common first variations verified. Exact marginal simulation fails.")


if __name__ == "__main__":
    main()
