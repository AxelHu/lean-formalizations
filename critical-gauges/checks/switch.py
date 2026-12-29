"""Rigorous comparisons for the two rational matrices. Standard Python only."""
from fractions import Fraction as Q
from math import floor, prod

assert __debug__
EPS = Q(1, 1000001)
X = (5, 1, 1)
Y = (1, 5, 5)
A = (Q(1), Q(5, 6), Q(75, 101))
INV = tuple(1/a for a in A)
FACTOR = 1 + EPS * sum(x*y/a for x, y, a in zip(X, Y, A))
B11 = 1 + EPS * X[0] * Y[0]
BINV33 = INV[2] - EPS * X[2] * Y[2] * INV[2]**2 / FACTOR
UNIT = 10**24


def check_cones():
    for diagonal, error in [
        (A, EPS**2 * sum(t*t for t in X) * sum(t*t for t in Y)),
        (INV, (EPS/FACTOR)**2 * sum((t/a)**2 for t, a in zip(X,A))
            * sum((t/a)**2 for t, a in zip(Y,A))),
    ]:
        assert error < Q(1, 10000)**2
        d, other, _ = sorted(diagonal, reverse=True)
        assert d >= 1 and d - other > Q(14, 100)
        scale, radius = Q(1, 10**4), Q(1, 10**3)
        assert other*radius + scale*(1+radius) < radius*(d-scale*(1+radius))
        assert 2*scale*(1+radius**2) < Q(1,1000)*d*(1-radius**2)
    assert 1 < FACTOR < 1 + Q(1, 5000)


def log_series(y):
    assert 1 <= y <= 2
    t = (y-1)/(y+1)
    low = 2*sum(t**(2*i+1)/(2*i+1) for i in range(20))
    return low, low + 2*t**41/(41*(1-t*t))


LN2 = log_series(Q(2))
assert LN2[0] > Q(2, 3)


def rounded_log(x):
    """Binary log enclosed by the return value plus or minus 1e-20."""
    assert isinstance(x, Q) and x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    a, b = log_series(x)
    lo = k + a/LN2[1]
    hi = k + b/LN2[0]
    y = Q(floor(lo*UNIT), UNIT)
    assert y <= lo <= hi < y + Q(1,10**20)
    return y


def difference(p, j):
    """The total absolute log-error is below 30 times 1e-20."""
    entropy = -p*rounded_log(p) - (1-p)*rounded_log(1-p)
    s = rounded_log(prod(A)) + p*rounded_log(FACTOR)
    largest = p*rounded_log(B11)
    inverse = (1-p)*rounded_log(INV[2]) + p*rounded_log(BINV33)
    thresholds = (s+3*inverse, 3*largest-s, 2*(largest+inverse))
    error = (3, 3, 4)[j]*2*p*Q(1,10**7) + Q(30,10**20)
    val = entropy-thresholds[j]
    return val-error, val+error


def main():
    check_cones()
    for j, left in enumerate((144440,185717,282462)):
        low = Q(left, 10**6)
        high = Q(left+1, 10**6)
        a = difference(low, j)[1]
        b = difference(high, j)[0]
        assert a < -Q(1,10**7) < 0 < Q(1,10**7) < b
        print("PJT"[j], low, high, "strict sign margins in units of 1e-9:",
              (-a)*10**9 // 1, b*10**9 // 1)
    print("PASS two cones, three rational brackets and six entropy signs")


if __name__ == "__main__":
    main()
