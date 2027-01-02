"""Exact tests of the two binary lifts for 4 <= e <= 8 in PairingPrices.tex.

The default checks the quarter-turn construction of Section 5. Pass --linear
for the corrected power basis in Section 6.6 at each fixed opposite bit.

Requires Python 3.10+ and NumPy. In the ring with zeta^(2^(e-1)) = -1 all
coefficient arithmetic is modulo 2^32. Orders < 32 (v(2) = 1) are exact.
We check unnormalized corrections directly, before division by either
the row normalizer or the short-bit factor of two. No asymptotic floats.
"""
import argparse
from fractions import Fraction as Q
from math import comb

import numpy as np

from check_cyclic import exponent


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exponent", type=int, choices=range(4, 9), default=8, nargs="?")
    parser.add_argument("--linear", action="store_true",
                        help="check the alternative linear correction")
    return parser.parse_args()


if __name__ == "__main__":
    options = arguments()
    E = options.exponent
else:
    E = 8
N = 1 << E
D = N // 2
G = N // 4
WORD = 32
DT = np.uint32
MOD = 1 << WORD
S = np.arange(N)[:, None]
J = np.arange(D)[None, :]
TAYLOR = np.array(
    [[comb(i, j) % MOD for j in range(D)] for i in range(D)],
    dtype=DT, order="F",
)


def one(count):
    out = np.zeros((count, D), dtype=DT)
    out[:, 0] = 1
    return out


def shift(a, degree):
    """Multiply each row by a monomial, with negacyclic wrap."""
    k = J - degree
    b = np.take_along_axis(a, k % D, axis=-1)
    return np.where((k // D) % 2, -b, b)


def product(stop, stride=1):
    """Evaluate prod_{0 <= j < stop}(Y^stride - zeta^(stride*j))."""
    b = one(N)
    for j in range(stop):
        b = shift(b, stride*S) - shift(b, stride*j)
    return b


def constant(turn, stride):
    """(zeta^turn - 1) times prod_{1 <= j < G}(1 - zeta^(stride*j))."""
    b = one(1)
    for j in range(1, G):
        b = b - shift(b, stride*j)
    return shift(b, turn) - b


def multiply(b):
    """Matrix of multiplication by a constant on row vectors."""
    k = J - J.T
    vals = b[0, k % D]
    return np.asfortranarray(np.where((k // D) % 2, -vals, vals))


def orders(a):
    """Min over all evaluation points, in units of 1/D."""
    coeff = np.bitwise_or.reduce(a @ TAYLOR, axis=-2)
    # For each Taylor power, OR gives the minimum bit index over all s.
    # Distinct powers give orders distinct modulo D.
    return [min([WORD*D] + [
        j + D*((int(x) & -int(x)).bit_length()-1)
        for j, x in enumerate(row) if x
    ]) for row in np.atleast_2d(coeff)]


def half_difference(a):
    return np.roll(a, D, axis=-2) - a


def table(m, linear=False):
    """Direct evaluations for all K, ell and h of the two monic bases."""
    data = {}
    for h in range(2):
        for ell in range(2):
            # In the power basis the low factor is always P_k, even in
            # the presence of an extra P_G at the first digit.
            start = G*ell if m == 1 and not linear else 0
            if h == 0:
                b = product(G*ell)
            else:
                factor = product(2*G) if m == 1 else product(G, 2)
                b = factor
                for j in range(G*ell):
                    b = shift(b, S) - shift(b, j)
            seq = np.empty((G, N, D), DT)
            for k in range(G):
                seq[k] = b
                b = shift(b, S) - shift(b, start+k)
            data[ell, h] = seq
    return data


def check(m, linear=False):
    data = table(m, linear)
    a = constant(G if linear else -G, 1)
    b = constant(2*G, 2)
    assert orders(a)[0] == D * (Q(E-2, 4) + Q(1, 2))
    assert orders(b)[0] == D * Q(E, 2)
    assert min(orders(a) + orders(b)) >= D
    ma = multiply(a)
    mb = multiply(b)
    knots = [Q(1, 4), Q(1, 2)] if m == 2 else [Q(1, 2), Q(3, 4), Q(1)]
    gaps = {c: [WORD, WORD] for c in knots}
    for (ell, h), values in data.items():
        # The linear test fixes j = t + d'. At j = 1 the corrected
        # argument is s, the target s-G. Expand BOTH corrected factors
        # at s before dividing by the original row normalizer.
        error = np.roll(values, G, axis=1) - values
        if linear:
            error = -error
        if ell:
            error -= data[0, h] @ ma
        if m == 2 and h:
            error -= data[ell, 0] @ mb
            if ell:
                cross = (data[0, 0] @ ma) @ mb
                error += cross if linear else -cross
        measured = [
            orders(t) for t in
            (values, half_difference(values), error, half_difference(error))
        ]
        for c in knots:
            r = 1-c
            low = Q(E-2, 4) + min(c, Q(1, 2))
            high = Q(E, 2) if m == 2 else Q(E-1, 2)+c
            for k, (v, dv, ve, dve) in enumerate(zip(*measured)):
                w = Q(exponent(2, k), D) + ell*low + h*high
                plain = min(Q(v, D), Q(dv, D)-r) - w
                gain = min(Q(ve, D), Q(dve, D)-r) - w
                assert w + r + 1 < WORD
                assert plain >= 0, (m, c, k, ell, h, "height", plain)
                if linear:
                    # At j=0 there is no error. At j=2 the corrections
                    # vanish and the error is a half turn. A second half
                    # difference multiplies this one by -2.
                    half_gain = min(Q(dv, D), Q(dv, D) + 1 - r) - w
                    gain = min(gain, half_gain)
                assert gain >= min(Q(1, 4), r), (m, c, k, ell, h, "gain", gain)
                gaps[c][0] = min(gaps[c][0], plain)
                gaps[c][1] = min(gaps[c][1], gain)
    for c, (plain, gain) in gaps.items():
        print(f"m={m} c={c}  rows={N} s={N}  min height={plain}  min error height={gain}")
    # All required thresholds are affine between consecutive knots.


if __name__ == "__main__":
    print(f"v(2)=1, e={E}, precision={WORD}, quarter={G}")
    if options.linear:
        print("linear correction, j = 0, 1, 2, both values of the opposite bit")
    for m in (2, 1):
        check(m, options.linear)
    print("OK: every row and translation, both basis charts and all c in their ranges.")
