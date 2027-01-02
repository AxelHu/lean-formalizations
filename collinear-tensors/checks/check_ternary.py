"""Exercise the threshold e=5 at p=3 in the odd-prime proof.

Python 3.10+ and NumPy. Exact modular cyclotomic arithmetic. We evaluate
all generators of the power basis at all character symbols. We take mixed
forward differences on both right digits, which is unit triangular to
interpolation by degree. All height inequalities are affine in the two
allocations on each chart. Check the vertices of closed polygons, including
the ternary corner at which the product estimate needs cancellation.
"""
from fractions import Fraction as Q
from math import comb

import numpy as np

from check_cyclic import exponent


P = 3
E = 5
N = P**E
G = N // P**2
STEP = N // P
D = N - STEP
PREC = 15
MOD = P**PREC
DT = np.int64
assert D * (MOD-1)**2 < 2**63
S = np.arange(N)[:, None]
J = np.arange(N)[None, :]
TAYLOR = np.array(
    [[comb(i, j) % MOD for j in range(D)] for i in range(D)],
    dtype=DT,
    order="F",
)
B = Q(1, P*(P-1))
A = P*B


def one(count):
    out = np.zeros((count, N), dtype=DT)
    out[:, 0] = 1
    return out


def shift(a, power):
    return np.take_along_axis(a, (J - power) % N, axis=-1)


def constant(stride, turn):
    """R_g times a single root difference."""
    b = one(1)
    for j in range(1, G):
        b = (b - shift(b, stride*j)) % MOD
    return (shift(b, turn) - b) % MOD


def order(a):
    """Least pi-order over every index except the last (zeta coefficients)."""
    # Work with redundant coefficients until the last step. Remove the
    # highest block via the cyclotomic polynomial, then expand at zeta=1+pi.
    coeff = (a[..., :D] - a[..., D + np.arange(D) % STEP]) % MOD
    values = (coeff.reshape(-1, D) @ TAYLOR) % MOD
    for j in range(PREC):
        hit = np.flatnonzero(np.any(values % P != 0, axis=0))
        if len(hit):
            return j*D + int(hit[0])
        values //= P
    return PREC*D


def diff_s(a):
    return np.roll(a, -STEP, axis=-2) - a


def generators():
    # m=1 and m=2 share the low factors and the l-digit correction.
    a = one(N)
    for k in range(P*G+1):
        if k < G:
            yield f"K{k}", a, None
        if k == G:
            yield "L", a, constant(1, G)
        if k == P*G:
            yield "H1", a, None
        a = (shift(a, S) - shift(a, k)) % MOD
    a = one(N)
    for j in range(G):
        a = (shift(a, P*S) - shift(a, P*j)) % MOD
    yield "H2", a, constant(P, STEP)


def measurements(poly, correction):
    """s denotes the target s-gt. The real argument has an extra g*(t+d')."""
    plain = []
    a = poly
    for _ in range(P):
        plain.append(Q(order(a), D))
        a = diff_s(a)
    error = []
    acc = np.zeros((1, N), dtype=DT)
    for m in range(2*P-1):
        # m=t+d'. Multiplying by [m]_xi implements (Z-1)/(xi-1)
        # without division, and is valid also when m crosses p.
        err = np.roll(poly, -G*m, axis=0) - poly - acc
        error.append(err)
        if correction is not None:
            acc = acc + shift(correction, STEP*m)
    a = np.stack(error)
    mixed = []
    for j in range(P):
        b = a[:P]
        for k in range(P):
            mixed.append((j, k, Q(order(b), D)))
            b = diff_s(b)
        a = np.diff(a, axis=0)
    return plain, mixed


def weight(name, x):
    if name == "L":
        return Q(E-2, P**2) + min(x, 1)*B
    if name == "H1":
        return Q(E-1, P) + x*B
    if name == "H2":
        return Q(E-2, P) + A
    return Q(exponent(P, int(name[1:])), D)


def check_chart(label, table, chart, vertices, excluded):
    """Closed vertices prove weak inequalities by convexity. Strictness
    follows when each equality face is confined to one excluded edge."""
    minima = {v: (Q(PREC), "") for v in vertices}
    count = 0
    for name, (plain, mixed) in table.items():
        if name.startswith("H") and name != f"H{chart}":
            continue
        for x, y in vertices:
            r = A - B*x
            w = weight(name, x)
            assert w + (P-1)*(r+B*y) < PREC
            for k, value in enumerate(plain):
                assert value >= w+k*r, ("basis", name, x, k, value)
        for j, k, value in mixed:
            zeroes = []
            for x, y in vertices:
                w = weight(name, x)
                r = A - B*x
                delta = value - w - j*B*y - k*r
                assert delta >= 0, ("error", name, x, y, j, k, delta)
                if delta == 0:
                    zeroes.append((x, y))
                minima[x, y] = min(minima[x, y], (delta, f"{name}[{j},{k}]"))
            assert not zeroes or any(all(test(x, y) for x, y in zeroes) for test in excluded), (
                name, j, k, zeroes,
            )
            count += 1
    print(label, "mixed inequalities", count)
    for (x, y), (gap, at) in minima.items():
        print(f"  x={x} y={y}  min gap={gap} at {at}")


if __name__ == "__main__":
    print(f"p={P} e={E} n={N} pi denominator={D} v(p)=1 precision={PREC}")
    table = {name: measurements(a, corr) for name, a, corr in generators()}
    print(len(table), "generators, all", N, "target characters and every t, d', u'")
    h = Q(1, 2)
    t = Q(1, 3)
    check_chart("m=2, y<=1/3", table, 2, [(h,0), (1,0), (1,t), (h,t)],
                [lambda x,y: x == h, lambda x,y: not y])
    check_chart("m=2, y>=1/3, x+y<=1", table, 2, [(h,t), (2*t,t), (h,h)],
                [lambda x,y: x == h])
    check_chart("m=1, y<=1/3, x+2y<=3", table, 1, [(1,0), (3,0), (3-2*t,t), (1,t)],
                [lambda x,y: x + 2*y == 3, lambda x,y: not y])
    print("OK: integral target and strict agreement on the stated open boundaries.")
