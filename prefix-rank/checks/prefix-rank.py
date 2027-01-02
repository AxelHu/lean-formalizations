"""Finite cross-checks for the prefix rank and modulus manuscripts.

The tests are exact integer or Fraction computations. They check a small
range, not the Diophantine theorem or the large-set construction.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod


def ceil_price(demand, a, b):
    """Recompute the price after pruning missing leaves."""
    for slots, degree in reversed(tuple(zip(a, b))):
        demand = [
            (sum(demand[i:i + degree]) + slots - 1) // slots
            for i in range(0, len(demand), degree)
        ]
    root, = demand
    return root


def distribution(row, a, b):
    """Forward occupancy multiplicities, including empty buckets."""
    for slots, degree in zip(a, b):
        new = Counter()
        for state, count in row.items():
            small, extra = divmod(slots * state, degree)
            new[small] += count * (degree - extra)
            if extra:
                new[small + 1] += count * extra
        row = new
    return row


def audit_pruning():
    tables, masks, fronts = 0, 0, 0
    for depth in range(1, 4):
        for b in product(range(1, 5), repeat=depth):
            leaves = prod(b)
            if leaves > 12:
                continue
            for a in product(range(1, 4), repeat=depth):
                prices = [leaves + 1] * (leaves + 1)
                for flags in product((0, 1), repeat=leaves):
                    k = sum(flags)
                    prices[k] = min(prices[k], ceil_price(flags, a, b))
                assert prices == sorted(prices)
                for copies in range(prices[-1] + 2):
                    row = distribution(Counter({copies: 1}), a, b)
                    assert sum(row.values()) == leaves
                    assert sum(j * v for j, v in row.items()) == copies * prod(a)
                    best = max(k for k, price in enumerate(prices) if price <= copies)
                    assert leaves - row[0] == best
                    fronts += 1
                masks += 2 ** leaves
                tables += 1
    print(f"Pruning against balanced allocation: {tables} tables, "
          f"{masks} masks, {fronts} copy counts.")


def audit_cycles():
    pairs = horizons = comparisons = 0
    for y in range(2, 18):
        for x in range(y + 1, 24):
            if gcd(x, y) != 1:
                continue
            pairs += 1
            base = x * y
            jumps = [((x*j) % y) * (y - (x*j) % y) for j in range(y + 1)]
            clock = [0]
            wait = [0]
            for j in range(1, y):
                clock.append(clock[-1] + Fraction(j * base, jumps[j]))
                wait.append(wait[-1] + Fraction(base, jumps[j]))
            for j in range(1, y):
                for k in range(1, (y - 1) // (2*j) + 1):
                    assert clock[2*j*k] >= k * clock[j]
            current = [0] + [1] * y
            direct = [Counter({j: 1}) for j in range(y + 1)]
            denominator = 1
            for t in range(33):
                horizons += 1
                turn = next((j for j in range(1, y) if clock[j] > t), y)
                for j in range(y + 1):
                    value = Fraction(current[j], denominator)
                    assert denominator - direct[j][0] == current[j]
                    assert (value == 1) == (t < j or y <= j)
                    assert min(j, turn) <= 8 * turn * value
                    assert turn * value <= 512 * min(j, turn)
                    assert value >= Fraction(j, y)
                    if 0 < j < y:
                        assert (1 - value) * clock[j] <= t
                    for r in range(1, y + 1):
                        assert t * value <= j * (Fraction(t, r) + wait[r - 1])
                        comparisons += 1
                if t == 32:
                    break
                nxt = [base * v for v in current]
                for j in range(1, y):
                    nxt[j] += jumps[j] * (current[j-1] - 2*current[j] + current[j+1])
                current = nxt
                direct = [distribution(row, (x, y), (y, x)) for row in direct]
                denominator *= base
    print(f"Inverse clock: {pairs} ratios, {horizons} horizons, "
          f"{comparisons} finite upper bounds.")


def interpolation(data, dest):
    """Matrix of polynomial evaluation from the nodes data at dest."""
    return [[prod(Fraction(v-w, x-w) for w in data if w != x)
             for x in data] for v in dest]


def audit_pencil():
    # Each free slot can be used once in a layer. Multiplication by
    # the interpolation variable costs one extra evaluation point.
    count = 0
    for s in range(1, 9):
        for j in range(s + 2):
            for k in range(s + 1):
                for h in (101, 503):
                    source = [int(i >= j) * h + i + 1 for i in range(s+1)]
                    requested = [int(i >= k) * h + i + 10 for i in range(s)]
                    P = interpolation(requested, source)
                    R = interpolation(source, requested)
                    for a in range(s):
                        for b in range(s):
                            coeff = [R[a][i] * P[i][b] for i in range(s+1)]
                            assert sum(coeff) == int(a == b)
                            assert sum(c*z for c, z in zip(coeff, source)) == (
                                requested[a] if a == b else 0)
                    count += 1
    print(f"Pencil interpolation: {count} exact matrix pairs.")


if __name__ == "__main__":
    audit_pruning()
    audit_cycles()
    audit_pencil()
