"""Independent certificate via the two-run formula. No filtering code.
Use the geometric series for -ln(1-x) on [0,1/2]."""
from fractions import Fraction
from functools import cache

assert __debug__
N = 112
L = 15


@cache
def minus_log(x):
    assert 0 <= x <= Fraction(1, 2)
    lower = sum(x**i / i for i in range(1, N+1))
    return lower, lower + x**(N+1)/((N+1)*(1-x))


@cache
def log2(n):
    exponent = n.bit_length()-1
    lower, upper = minus_log(1-Fraction(2**exponent, n))
    a, b = minus_log(Fraction(1, 2))
    return exponent+lower/b, exponent+upper/a


def expression(side):
    # Two independent geometric runs. Conditional on their total, the
    # split is uniform, with n choices when the total is n - 1.
    return Fraction(61*127**2, 128**2) * sum(
        n*log2(n)[side]/128**n for n in range(2, L+1))


def decimals(x, places=21):
    return str(int(10**places*x)).zfill(places+1)[:-places]+"."+str(
        int(10**places*x)).zfill(places+1)[-places:]


def verify():
    # n log_2 n <= n^2 and ratio of successive upper bounds <= 4/128.
    remainder = Fraction(61*(L+1)**2,128**(L+1))*Fraction(32,31)
    loss_lo, loss_hi = expression(0), expression(1)+remainder
    first_charge = Fraction(122, 128**2)
    assert first_charge < loss_lo
    assert first_charge > Fraction(997, 1000) * loss_hi
    # The A subalphabet has conditional entropy 6-61/64 log2(61).
    lo = 4 - Fraction(61,128)*log2(61)[1] - loss_hi
    hi = 4 - Fraction(61,128)*log2(61)[0] - loss_lo
    assert Fraction("1.1661646289908281") < lo < hi < Fraction("1.1661646289908282")
    assert hi-lo < Fraction(1,10**27)
    assert decimals(lo) == decimals(hi)
    assert decimals(loss_lo) == decimals(loss_hi)
    print("Strict bounds verified by the two-run series through", L)
    print("First 21 decimal places, truncated")
    print("Entropy loss", decimals(loss_lo))
    print("Affine rate", decimals(lo))
    print("The two-letter charge accounts for more than 99.7% of the loss")


if __name__ == "__main__":
    verify()
