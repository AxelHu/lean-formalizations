"""Certified exact-product entropy in the example. Python 3, standard library."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import product
from math import gcd, prod

assert __debug__
# Conditional A-letter multiplicities, in the order 0, 1, A_11, z.
weights = (61, 1, 1, 1)
base = sum(weights)
bits, terms, limit = 130, 46, 72
unit = 1 << bits


def natural_log_bounds(a, b):
    """Scaled integer bounds for log(a/b), with 1 <= a/b <= 2."""
    assert 0 < b <= a <= 2*b
    x, y = a-b, a+b
    numerator, denominator = x, y
    lower = 0
    for i in range(terms):
        lower += (2*unit*numerator) // ((2*i+1)*denominator)
        numerator *= x*x
        denominator *= y*y
    # The omitted tail is at most 2 z^(2L+1) / (1-z^2), z <= 1/3.
    error = terms + (9*unit*numerator)//(4*denominator) + 1
    return lower, lower+error


ln2_lo, ln2_hi = natural_log_bounds(2, 1)


@cache
def binary_log_bounds(n, m):
    assert n >= m > 0
    exponent = n.bit_length()-m.bit_length()
    if n < (m << exponent):
        exponent -= 1
    lo, hi = natural_log_bounds(n, m << exponent)
    return (unit*exponent + unit*lo//ln2_hi,
            unit*exponent + unit*hi//ln2_lo + 1)


@cache
def entropy(nums):
    """Scaled integer enclosure for entropy of normalized integer weights."""
    mass = sum(nums)
    assert mass > 0
    lo = hi = 0
    for n in nums:
        if n:
            a, b = binary_log_bounds(mass, n)
            lo += n*a
            hi += n*b
    return lo//mass, hi//mass+1


def transitions(previous):
    """One row per emitted (integer, u-indicator), columns by next carry."""
    z, a, b, u = weights
    left, right = previous
    yield (z*left, b*left)           # (0,0)
    yield (a*left+z*right, b*right)  # (1,0)
    yield (a*right, 0)               # (2,0)
    yield (u*left, 0)                # (0,1)
    yield (u*right, 0)               # (1,1)


def step(states):
    """A state key is a reduced likelihood pair. Its value counts copies."""
    new = Counter()
    lo = hi = 0
    for state, copies in states.items():
        rows = tuple(transitions(state))
        probs = tuple(map(sum, rows))
        assert sum(probs) == base*sum(state)
        lower, upper = entropy(probs)
        lo += copies*sum(state)*lower
        hi += copies*sum(state)*upper
        for pair in rows:
            factor = gcd(*pair)
            if factor:
                new[(pair[0]//factor, pair[1]//factor)] += copies*factor
    return new, lo, hi


def brute(length):
    # Derive the output directly from the translation contributions.
    counts = Counter()
    for word in product(range(4), repeat=length):
        ordinary = [0]*(length+1)
        extra = [0]*length
        for i, letter in enumerate(word):
            if letter == 1:
                ordinary[i] += 1
            elif letter == 2:
                ordinary[i+1] += 1
            elif letter == 3:
                extra[i] = 1
        counts[tuple(ordinary), tuple(extra)] += prod(weights[i] for i in word)
    assert sum(counts.values()) == base**length
    return len(counts), entropy(tuple(counts.values()))


def decimals(lower, upper, places=16):
    scale = 10**places
    def digit(n):
        return f"{n//scale}.{n%scale:0{places}d}"
    a = (lower*scale).__floor__()
    b = (upper*scale).__ceil__()
    return f"[{digit(a)}, {digit(b)}]"


def compute():
    states = Counter({(1, 0): 1})
    accumulated = [F(0), F(0)]
    bound = [F(1), F(1)]
    for j in range(1, limit+1):
        states, lo, hi = step(states)
        assert sum(n*sum(state) for state,n in states.items()) == base**j
        end = [0, 0]
        for state, n in states.items():
            for side, v in enumerate(entropy(state)):
                end[side] += v*n*sum(state)
        block = []
        for side, increment in enumerate((lo, hi)):
            accumulated[side] += F(increment, base**(j-1)*unit)
            h = accumulated[side] + F(end[side], base**j*unit)
            block.append(h)
            bound[side] += h / 2**(j+2)
        if j <= 7:
            count, direct = brute(j)
            assert F(direct[0], unit) <= block[1] and F(direct[1],unit) >= block[0]
            print(f"A^{j} exact labels {count} of {4**j}, H_j {decimals(*block)}")
    # H_j <= 2 j, sum_{j>L} j*2^(-j-1) = (L+2)/2^(L+1).
    bound[1] += F(limit+2, 2**(limit+1))
    assert bound[1]-bound[0] < F(1,10**19)
    raw = tuple(F(1) + F(h, 2*unit) for h in entropy(weights))
    print("A/B entropy 1 bit. Letter entropy", decimals(*raw))
    print("Exact affine product rate", decimals(*bound))
    print("Loss to exact overlaps", decimals(raw[0]-bound[1],raw[1]-bound[0]))
    c, eps = F(3,10), F(1,10**6)
    assert 3*(c+eps) < 1 < bound[0] < bound[1] < raw[0] < raw[1] < 4*(c-eps)
    print("Gauge dimension budget at d=4, c=3/10, eps=10^-6",
          decimals(bound[0]/(c+eps),bound[1]/(c-eps),12))
    print("PASS exact integer/rational checks. Cutoff",limit,"terms",terms,"bits",bits)


if __name__ == "__main__":
    compute()
