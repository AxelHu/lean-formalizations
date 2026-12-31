"""Compare all five row moves, the product and the full Smith list.

Run with Python 3 and python-flint, without -O.  The first construction
uses zero-based words, as in rawRowMove.  The second uses general coset
enumeration and arithmetic modulo the cyclotomic polynomial.
"""
from collections import Counter
from itertools import permutations

from flint import fmpz_mat, fmpz_poly

import lie_smith


def step(word, j):
    """Return the normalized word and the exponent of its prefactor."""
    letter = word[j - 1]
    rotated = (letter,) + word[:j - 1] + word[j:]
    return tuple((v - letter) % 6 for v in rotated), letter


def action(words, j):
    index = {w: i for i, w in enumerate(words)}
    size = 2 * len(words)
    rows = fmpz_mat(size, size)
    transitions = []
    # Column matrix for multiplication by z in the basis (1,z).
    column = fmpz_mat([[0, -1], [1, 1]])
    for i, word in enumerate(words):
        target, a = step(word, j)
        t = index[target]
        transitions.append((t, a))
        block = column**a
        for b in range(2):
            for s in range(2):
                rows[2*i + b, 2*t + s] = block[s, b]
    return rows, transitions


def returns(words):
    seen = set()
    census = Counter()
    for w in words:
        if w in seen:
            continue
        v, length, phase = w, 0, 0
        while v not in seen:
            seen.add(v)
            v, a = step(v, 6)
            length += 1
            phase += a
        assert v == w
        census[length, phase % 6] += 1
    assert len(seen) == 120
    return census


def check():
    words = [(0,) + tail for tail in permutations(range(1, 6))]
    chars = {tuple((v + a) % 6 for v in range(6)): a for a in range(6)}
    moves = lie_smith.rotations(6, chars)
    assert len(words) == 120 and moves[0] == [(i, 0) for i in range(120)]
    identity = fmpz_mat(240, 240)
    for i in range(240):
        identity[i, i] = 1
    product = identity
    for j in range(2, 7):
        rows, transitions = action(words, j)
        assert transitions == moves[j - 1]
        # The polynomial calculation includes an identity step.
        one_step = lie_smith.row_matrix(6, 6, [moves[0], moves[j - 1]],
                                       fmpz_poly.cyclotomic(6))
        assert identity - rows == one_step
        product = product * (identity - rows)
    other = lie_smith.row_matrix(6, 6, moves, fmpz_poly.cyclotomic(6))
    assert product == other and product * product == 6 * product
    print("Five moves agree on 120 words and 240 integral coordinates.")
    print("All 57600 entries of the ordered product agree. A^2 = 6 A.")
    census = returns(words)
    print("Orbit counts by (length, exponent)", sorted(census.items()))
    assert census == {(1, 1): 1, (1, 5): 1, (2, 2): 1, (2, 4): 1,
                      (3, 3): 2, (6, 0): 18}
    smith = product.snf()
    expected = [1]*38 + [2]*4 + [6]*2 + [0]*196
    for i in range(240):
        for j in range(240):
            assert smith[i, j] == (expected[i] if i == j else 0)
    print("Full Smith diagonal (value, multiplicity)", sorted(Counter(expected).items()))


if __name__ == "__main__":
    check()
