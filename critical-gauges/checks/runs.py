"""Exact finite-word tests of the carry normal form and the two-run formula.

O, L, R, Z, B denote digits 0, A_11, 1, z and the separator.
No approximate arithmetic. The last check compares linear combinations of
logarithms as rational coefficients on logs of primes.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

assert __debug__
alphabet = "OLRZB"
weights = dict(zip(alphabet, [3, 2, 5, 1, 4]))
base = sum(weights.values())


def label(word):
    """The actual coefficients, the z markers, B markers and final carry."""
    coefficients = [0] * (len(word) + 1)
    for i, letter in enumerate(word):
        if letter == "R":
            coefficients[i] += 1
        elif letter == "L":
            coefficients[i + 1] += 1
        elif letter == "Z":
            coefficients[i] += 3
        elif letter == "B":
            coefficients[i] += 5
    return bytes(coefficients)


def normal_form(word):
    while "LO" in word:
        word = word.replace("LO", "OR")
    return word


def fibres(length):
    """Compare the partitions by raw coefficients and by the rewriting rule."""
    seen = {}
    masses = Counter()
    counts = Counter()
    for letters in product(alphabet, repeat=length):
        word = "".join(letters)
        normal = normal_form(word)
        key = label(word)
        assert seen.setdefault(key, normal) == normal
        assert label(normal) == key
        counts[normal] += 1
        masses[normal] += prod(weights[t] for t in word)
    assert len(masses) == len(seen)
    assert sum(masses.values()) == base**length
    for word, multiplicity in counts.items():
        i, expected, mass = 0, 1, 1
        while i < length:
            if word[i] != "O":
                mass *= weights[word[i]]
                i += 1
                continue
            i += 1
            start = i
            while i < length and word[i] == "R":
                i += 1
            m = i - start
            expected *= m + 1
            mass *= weights["O"] * sum(split_masses(m))
        assert multiplicity == expected
        assert masses[word] == mass
    return masses


def split_masses(m):
    return [weights["L"]**a * weights["R"]**(m-a) for a in range(m+1)]


@cache
def factors(n):
    assert n > 0
    result = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] += 1
            n //= p
        p += 1
    if n > 1:
        result[n] += 1
    return result


def add_log(out, coefficient, n):
    for p, power in factors(n).items():
        out[p] += coefficient * power


def raw_loss(n, masses):
    """n H(letter) - H(observed product), with log base terms cancelled."""
    out = Counter()
    for mass, count in Counter(masses.values()).items():
        add_log(out, Fraction(mass * count, base**n), mass)
    for weight in weights.values():
        add_log(out, -Fraction(n * weight, base), weight)
    return out


def geometric(length, letter):
    q = Fraction(weights[letter], base)
    return [q**i * (1-q) for i in range(length)] + [q**length]


def two_runs(n):
    expected = Counter()
    for i in range(n):
        for a, left in enumerate(geometric(i, "L")):
            for b, right in enumerate(geometric(n-1-i, "R")):
                expected[a+b] += Fraction(weights["O"], base) * left * right
    out = Counter()
    for m, count in expected.items():
        parts = split_masses(m)
        total = sum(parts)
        add_log(out, count, total)
        for weight in parts:
            add_log(out, -count * Fraction(weight, total), weight)
    return out


if __name__ == "__main__":
    for n in range(1, 8):
        masses = fibres(n)
        assert raw_loss(n, masses) == two_runs(n)
        print(n, "letters,", len(alphabet)**n, "words,", len(masses), "distinct products")
    print("PASS normal forms, fibre sizes, biased masses and finite entropy losses")
