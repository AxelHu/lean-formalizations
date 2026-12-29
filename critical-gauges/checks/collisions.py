"""Exact checks of the sharp collision bounds and the variable-length example.

Run with Python 3.10 or later, with assertions enabled. The finite counts
check the examples. The proofs for arbitrary lengths are in Section 24.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

assert __debug__


def concatenate(left, right):
    """(d, b) represents x -> (x + b) / d. Read the left word first."""
    d, b = left
    e, c = right
    return d * e, b * e + c


def digit_map(digits, base):
    item = (1, 0)
    for digit in digits:
        item = concatenate(item, (base, digit))
    return item


def sharp_counts(j):
    """Count fibres at equal weights. Different first digits never collide."""
    length = 2 * j - 1
    base = length + 1
    alphabet = [(1,), (length,)]
    alphabet.extend((i, i + 1) for i in range(1, length))
    maps = [digit_map(token, base) for token in alphabet]
    k = len(maps)
    assert k == 2 * j == len(set(maps))
    limit = 2 * j if j <= 3 else j + 1
    total = Counter()
    distinct = Counter()
    losses = Counter()
    largest = Counter()
    # Keep just one first digit at a time to limit memory use.
    for first in range(1, base):
        current = Counter(m for token, m in zip(alphabet, maps) if token[0] == first)
        for n in range(1, limit + 1):
            if n > 1:
                prefix_counts = current
                current = Counter()
                for prefix, count in prefix_counts.items():
                    for token in maps:
                        current[concatenate(prefix, token)] += count
            total[n] += sum(current.values())
            distinct[n] += len(current)
            largest[n] = max(largest[n], max(current.values()))
            for multiplicity, count in Counter(current.values()).items():
                bits = multiplicity.bit_length() - 1
                assert multiplicity == 2**bits
                losses[n] += count * multiplicity * bits
            if first == 1 and n == j:
                assert current[digit_map(range(1, base), base)] == 2
    charge = Fraction(2, k**j)
    for n in range(1, limit + 1):
        assert total[n] == k**n
        assert Fraction(losses[n], k**n) == max(n - j + 1, 0) * charge
        assert largest[n] == 2**(n // j)
        if n < j:
            assert distinct[n] == k**n
        if n == j:
            assert distinct[n] == k**n - 1
    print(f"j={j}, first loss {charge} bit, loss at j+1 {2*charge} bit, checked through n={limit}")


def variable_length():
    """Two distinct spellings of a block, with unique parsing after merging."""
    a = digit_map((0,), 2)
    double = digit_map((0, 0), 2)
    separator = digit_map((1,), 2)
    assert concatenate(double, separator) == concatenate(a, concatenate(a, separator))
    seen = set()
    for length in range(1, 6):
        for letters in product(range(7), repeat=length):
            result = (1, 0)
            for zeros in letters:
                result = concatenate(result, (2**(zeros + 1), 1))
            assert result not in seen
            seen.add(result)
            d, b = result
            binary = format(b, f"0{d.bit_length() - 1}b")
            assert binary.endswith("1")
            assert tuple(map(len, binary[:-1].split("1"))) == letters
    print(f"Binary example, {len(seen)} distinct lists decoded")


if __name__ == "__main__":
    for first_collision in range(2, 6):
        sharp_counts(first_collision)
    variable_length()
    print("PASS")
