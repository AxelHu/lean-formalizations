"""Numerical companion to the rank two theorem. Uses only the standard library.

Coordinates are heights, with total height one. Pass the shorter side p,
the lower information rate s and the upper rate r. The default output
compares the sharp formula with a dyadic discretization of the original
optimization. These floating point checks play no role in the proofs.
"""
from __future__ import annotations

import argparse
from math import exp, isclose, log, log1p, sqrt


def rates(s: float, r: float) -> tuple[float, float]:
    if not 0 <= s <= r <= 1:
        raise ValueError("need 0 <= s <= r <= 1")
    return 1 - s, (r - s) / r if r else 1.0


def short_side(p: float) -> float:
    if not 0 < p < 1:
        raise ValueError("the side must lie strictly between zero and one")
    return min(p, 1 - p)


def uncapped_value(a: float) -> float:
    """Four times the area when neither side length is constrained."""
    return 4 * a * a / (1 + 2 * a + sqrt(1 + 4 * a * (1 - a)))


def history(t: float, a: float, b: float, p: float) -> tuple[float, float]:
    """B(qt) and its derivative with respect to t."""
    if a == b or not t:
        return 0.0, 0.0
    # First index j >= 1 with b q^j t <= p. Either choice at equality works.
    log_q = log1p(-b / a) if 2 * b <= a else log((a - b) / a)
    count = max(0, int(log(p / (b * t)) / log_q))
    first = exp((count + 1) * log_q)
    linear = p * (a - b - a * first) if count else 0.0
    quadratic = (a * first) ** 2 * b / (2 * a - b)
    value = linear * t - count * p * p / 2 + quadratic * t * t / 2
    return value, linear + quadratic * t


def area_and_slope(t: float, a: float, b: float, p: float) -> tuple[float, float]:
    z = 1 - t
    x = b * t + z
    m = uncapped_value(a)
    value, slope = history(t, a, b, p)
    middle = x * x / 4 if x <= 2 * p else p * (x - p)
    value += middle - (2 - m) * z * z / 4
    slope += (b - 1) * min(x / 2, p) + (2 - m) * z / 2
    return value, slope


def spectrum(p: float, s: float, r: float) -> tuple[float, float | None]:
    """Return the normalized supremum and the optimal joining time."""
    a, b = rates(s, r)
    p = short_side(p)
    if not b:
        return 0.0, None
    if b == 1:
        return 1.0, 1.0
    low, high = max(1 / (1 + b), 1 - p), 1.0
    for _ in range(60):
        t = (low + high) / 2
        if t in (low, high):
            break
        if area_and_slope(t, a, b, p)[1] > 0:
            low = t
        else:
            high = t
    t = (low + high) / 2
    return area_and_slope(t, a, b, p)[0] / (p * (1 - p)), t


def one_rate(p: float, s: float) -> float:
    """The closed form without the upper information restriction."""
    p = short_side(p)
    a, _ = rates(s, 1)
    m = uncapped_value(a)
    if m <= 2 * p * a:
        return m / (4 * p * (1 - p))
    return (a - p * a * a / m) / (1 - p)


def equal_sides(s: float, r: float) -> float:
    """The closed form at equal heights."""
    a, b = rates(s, r)
    if not b:
        return 0.0
    m = uncapped_value(a)
    linear_slope = b * (a - b) ** 2 / (2 * a - b)
    denominator = 1 + 2 * b - b * b - m - 2 * linear_slope
    return m - 1 + (1 + b - m) ** 2 / denominator


def grid(p: float, s: float, r: float, n: int) -> float:
    """Optimize all partitions on an n-grid by the original area formula."""
    a, b = rates(s, r)
    p = short_side(p)
    values = [0.0]
    for j in range(1, n + 1):
        t = j / n
        best = 0.0
        for i, previous in enumerate(values):
            h = min(a * (j - i) / n, b * t)
            remaining = 1 - t + h
            u = min(p, remaining / 2)
            v = remaining - u
            # Inclusion-exclusion in the original upper triangle.
            area = (h * h - max(0.0, h - u) ** 2 - max(0.0, h - v) ** 2) / 2
            best = max(best, previous + area)
        values.append(best)
    return values[-1] / (p * (1 - p))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=float, nargs="?")
    parser.add_argument("s", type=float, nargs="?")
    parser.add_argument("r", type=float, nargs="?", default=1.0)
    args = parser.parse_args()
    if args.p is not None and args.s is not None:
        print(spectrum(args.p, args.s, args.r))
        return
    if args.p is not None or args.s is not None:
        parser.error("provide both p and s")
    print("       p        s        r        T*       sharp     grid256    grid1024")
    cases = [(0.5, 0.25, 0.5), (0.5, 0.5, 1.0),
             (log(2) / log(6), 0.25, 1.0), (log(2) / log(6), 0.5, 0.75),
             (0.09, 0.1, 0.8), (0.037, 0.05, 0.07),
             (0.21, 0.6, 0.625), (0.04, 0.4, 1.0)]
    for p, s, r in cases:
        value, t = spectrum(p, s, r)
        low, high = grid(p, s, r, 256), grid(p, s, r, 1024)
        assert low <= high + 1e-11 and high <= value + 1e-11
        assert value - high < 0.003
        print(f"{p:8.5f} {s:8.5f} {r:8.5f} {t:9.6f} "
              f"{value:11.8f} {low:11.8f} {high:11.8f}")
    count = 0
    for i in range(101):
        s = i / 100
        for j in range(1, 51):
            p = j / 100
            assert isclose(spectrum(p, s, 1)[0], one_rate(p, s), abs_tol=1e-12)
            count += 1
        for j in range(i, 101):
            r = j / 100
            assert isclose(spectrum(0.5, s, r)[0], equal_sides(s, r), abs_tol=1e-12)
            count += 1
    print(f"Closed-form comparisons passed: {count}")


if __name__ == "__main__":
    main()
