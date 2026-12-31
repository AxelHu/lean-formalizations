"""Independent checks of the parity caps, exact count and dimension jumps.

Run in this audit directory with python3 -B count.py. All checks use integers.
The last table alone uses decimal arithmetic, to illustrate the asymptotic.
"""

from decimal import Decimal, localcontext
from math import isqrt

from gap_types import spectrum


def capacity(b):
    q, parity = divmod(b - 1, 2)
    return 3*q*q if parity else 3*q*q - q - 1


def with_floor(b, h):
    k = (b + isqrt(b*b + 4*h))//2
    return h + b % 2 <= (b-1)//2 * (k-1)


def choose_two(n):
    return n*(n-1)//2 if n >= 2 else 0


def missed(r, linear, constant):
    """Sum the positive part of r - 3q^2 - linear*q - constant, q >= 1."""
    if r <= constant:
        return 0
    n = (isqrt(linear*linear + 12*(r-constant)) - linear)//6
    return (n*(r-constant) - n*(n+1)*(2*n+1)//2
            - linear*n*(n+1)//2)


def square_count(d):
    # X=b+j, with b>=2j+3 once capacity is imposed.
    total = 0
    j = 1
    while 6*j*j + 8*j + 4 <= d:
        total += (d-1-2*j*j)//(2*j+1) - 2*j - 2
        j += 1
    return total


def parts(d):
    assert d >= 2
    r, e = divmod(d, 2)
    integral = max(2, d-1)
    positive = r*(2*d-r-3)//2
    before = choose_two(r-1) + choose_two(r-2+e)
    lost = missed(r, 0, 0) + missed(r, 1, 2-e)
    return integral, positive, before-lost, square_count(d)


def total(d):
    i, p, n, s = parts(d)
    return i+p+n-s


def divisor_loss(d):
    m = 2*d-3
    return sum(1 for a in range(3, isqrt((m-1)//3)+1, 2) if m % a == 0)


def by_birth(d):
    # For b=d-1-2h the cap decreases with h within this parity.
    assert d >= 3
    r = d//2
    if d % 2:
        qmax = max(0, r-2)
        qmin = (isqrt(1+12*(r-2)) - 1)//6 + 1 if r >= 2 else 1
    else:
        qmax = r-2
        qmin = isqrt((r-1)//3) + 1
    quadratic = r + (r-2 if d % 2 == 0 else 0)
    return int(d >= 4) + quadratic + max(0, qmax-qmin+1) - divisor_loss(d)


def bernoulli(x):
    y = x % 1
    return y*y - y + Decimal(1)/6


def profile(x):
    return Decimal(29)/12 + 3*bernoulli(x) + 3*bernoulli(x - Decimal(1)/6)


def residual(d):
    n = total(d)
    with localcontext() as ctx:
        ctx.prec = 42
        y = Decimal(d)
        x = (y/6).sqrt()
        correction = Decimal(8*n-5*d*d)/8 + 4*x**3 + y*y.ln()/4
        gamma = Decimal("0.577215664901532860606512090082402431042159")
        coefficient = Decimal(1)/12 - (y % 2)/4 - (Decimal(8)/3).ln()/4 - gamma/2
        return (correction - coefficient*y)/x, profile(x)


def check():
    for b in range(3, 220):
        cap = capacity(b)
        for h in range(1, cap + 2*b + 1):
            assert with_floor(b, h) == (h <= cap), (b, h)
    for b in range(3, 100001):
        cap = capacity(b)
        assert with_floor(b, cap) and not with_floor(b, cap+1)
    print("PASS parity cap: dense b=3..219, two endpoints through b=100000")
    for d in range(2, 161):
        entries = list(spectrum(d))
        i, p, n, s = parts(d)
        assert i == sum(c == 0 for b, c in entries)
        assert p == sum(c > 0 for b, c in entries)
        assert n-s == sum(c < 0 for b, c in entries)
        assert total(d) == len(entries)
    print("PASS exact counts vs. independent root enumeration through dimension 160")
    previous = total(2)
    for d in range(3, 30001):
        assert square_count(d)-square_count(d-1) == divisor_loss(d)
        assert total(d)-previous == by_birth(d), (d, total(d)-previous, by_birth(d))
        previous = total(d)
    print("PASS exact increments and divisor correction through dimension 30000")
    print("d=2..12", *(total(d) for d in range(2, 13)))
    print("d, observed residual in units of sqrt(d/6), periodic profile, difference")
    for scale in (100, 1000, 10000, 100000, 300000):
        for phase in (0, 1/6, 1/3, 7/12, 0.75, 0.95):
            d = round(6*(scale + phase)**2)
            observed, predicted = residual(d)
            print(d, *(format(a, ".7f") for a in
                       (observed, predicted, observed-predicted)))


if __name__ == "__main__":
    check()
