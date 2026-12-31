"""Exact integer certificate for the whole-equation example."""

from fractions import Fraction

Q = (1, -1, -1, 2, -1, 1, 1, -1)
T0 = (1, 0, 0, -1, 0, -1, -1, -1)
T1 = T0 + (0, 0, 0, 0, 1, 1, 0, 0, 0, 1)
DIGITS = (-1, 0, 1)
LIMIT = 21


def convolve(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return tuple(c)


def extensions(prefix):
    i = len(prefix)
    residual = sum(prefix[i-j] * Q[j] for j in range(1, min(i + 1, len(Q))))
    for t in DIGITS:
        if abs(residual + t) <= 1:
            yield prefix + (t,)


def upper_numerator(prefix):
    k = len(prefix)
    return 4**k + sum(v * 4**j * 5**(k-1-j) for j, v in enumerate(prefix))


def certificate():
    current = [(1,)]
    counts = [1]
    for _ in range(1, LIMIT):
        current = [new for old in current for new in extensions(old)]
        counts.append(len(current))
    assert len(current) == len(set(current)) == 136
    assert all(max(map(abs, convolve(Q, t)[:LIMIT])) == 1 for t in current)
    worst = max(current, key=upper_numerator)
    top = upper_numerator(worst)
    assert top == -1264349011727
    print("Counts", *counts)
    print("Maximizing prefix", *worst)
    print("Maximum with tail", Fraction(top, 5**(LIMIT-1)))
    assert sum(map(abs, Q)) == 9
    for t, d in [(T0, 18), (T1, 30)]:
        u = convolve(Q, t)
        assert len(u) <= 25 and set(t + u) <= set(DIGITS)
        assert sum(map(abs, t + u)) == d
        print(f"Q T with support sum {d}", *u)
    assert T1[:len(T0)] == T0
    assert [j for j in range(len(T0), len(T1)) if T1[j]] == [12, 13, 17]
    assert min(T1[len(T0):]) == 0
    assert 2 * 4**25 < 5**25


if __name__ == "__main__":
    certificate()
