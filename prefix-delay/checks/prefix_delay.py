"""Independent finite checks for 'Integral multiples and delay'.

Use CPython 3.11+ without optimization. No third-party imports.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random


def common(a, b):
    return next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), len(a))


def brute_assignment(source, target, delay):
    for size in range(min(len(source), len(target)), 0, -1):
        for left in permutations(source, size):
            for right in combinations(target, size):
                if all(common(left[i], left[j]) <= delay + common(right[i], right[j])
                       for i, j in combinations(range(size), 2)):
                    return size
    return 0


def possible_sets(source, target, delay):
    """Exact recursion first joins children and then imposes one common answer."""
    def visit(words, depth):
        if len(words) == 1:
            return {0, *(1 << a for a in range(len(target)))}
        result = {0}
        for letter in {x[depth] for x in words}:
            child = visit([x for x in words if x[depth] == letter], depth + 1)
            result = {a | b for a in result for b in child}
        if depth <= delay:
            return result
        width = depth - delay
        return {mask for mask in result if len({
            word[:width] for i, word in enumerate(target) if mask >> i & 1
        }) <= 1}

    return max(mask.bit_count() for mask in visit(source, 0))


def binary_rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            p = x.bit_length() - 1
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return len(basis)


def compare_prefixes():
    random = Random(0x74A11)
    count = 0
    exact = 0
    for height in range(2, 7):
        words = list(product(range(2), repeat=height))
        for trial in range(64):
            source = random.sample(words, random.randint(2, min(5, len(words))))
            target = random.sample(words, random.randint(2, min(4, len(words))))
            depths = range(1, height + 1)
            labels = [sorted({word[:i] for word in target}) for i in depths]
            columns = []
            for i, alphabet in zip(depths, labels):
                f = {}
                for x in sorted({word[:i] for word in source}):
                    support = sorted(random.sample(alphabet, random.randint(1, len(alphabet))))
                    if x in alphabet and trial % 2 == 0:
                        support = [x]
                    f[x] = tuple(support)
                columns.append(f)
            positions = {u: i for i, u in enumerate(product(*labels))}
            coded = []
            for x in source:
                rows = product(*(f[x[:i]] for i, f in enumerate(columns, 1)))
                coded.append(sum(1 << positions[row] for row in rows))
            desired = [1 << positions[tuple(y[:i] for i in depths)] for y in target]
            # Best possible decoder error equals the dimension modulo the coded space.
            error = binary_rank(coded + desired) - binary_rank(coded)
            exact += int(error == 0)
            n = len(target) - error
            for delay in range(height):
                packets = []
                for offset in range(delay + 1):
                    slots = range(offset, height - 1, delay + 1)
                    a = Counter(tuple(columns[i][x[:i+1]][-1] for i in slots)
                                for x in source)
                    b = Counter(tuple(y[:i+1] for i in slots) for y in target)
                    packets.append(sum((a & b).values()))
                actual = brute_assignment(source, target, delay)
                assert n - (len(source) - n) // (delay + 1) <= max(packets) <= actual
                assert actual == possible_sets(source, target, delay)
                count += 1
    print("Packet bounds and two independent matching algorithms:", count, "delays")
    print("Best decoder has rank error zero:", exact, "of", 5 * 64, "instances")


def check_table():
    """Try every target tensor entry on every line for three small packet shapes."""
    count = 0
    words = list(product(range(2), repeat=2))
    for slots in [(1,), (1, 2), (1, 2, 4)]:
        degree = len(slots)
        for j, target in enumerate(words):
            for fixed in product(range(degree + 1), repeat=len(words) - 1):
                totals = Counter()
                for w in range(degree + 1):
                    v = fixed[:j] + (w,) + fixed[j:]
                    rows = []
                    for slot in slots:
                        prefix = Counter()
                        for word, value in zip(words, v):
                            prefix[word[:slot]] += value
                        rows.append(prefix)
                    for labels in product(*rows):
                        weight = (-1) ** (degree - w) * comb(degree, w)
                        totals[labels] += weight * prod(row[key] for row, key in zip(rows, labels))
                expected = tuple(target[:slot] for slot in slots)
                assert totals[expected] == factorial(degree)
                assert all(value == 0 or key == expected for key, value in totals.items())
                count += 1
    print("Complete grid lines, integer full-entry comparison:", count)


def check_unit_table():
    checked = 0
    for b, t, s in [(2, 2, 2), (3, 1, 2)]:
        lengths = range(1, t + s + 1)
        alphabets = [b ** (min(u, t) - max(0, u - s)) for u in lengths]
        expected = prod(2**m - 1 for m in alphabets)
        for word in product(range(b), repeat=t):
            levels = []
            for u, m in zip(lengths, alphabets):
                known = word[:max(0, u - s)]
                choices = [known + z for z in product(
                    range(b), repeat=min(u, t) - len(known))]
                assert len(choices) == m
                j = choices.index(word[:u])
                groups = []
                for masked in range(1 << m):
                    if masked >> j & 1:
                        continue
                    group = [(1, masked | (1 << j))]
                    if masked:
                        group.append((-1, masked))
                    groups.append((choices, group))
                levels.append(groups)
            used = set()
            for test in product(*levels):
                entries = Counter()
                for row in product(*(group for _, group in test)):
                    masks = tuple(mask for _, mask in row)
                    assert masks not in used
                    used.add(masks)
                    supports = [[a for i, a in enumerate(choices) if mask >> i & 1]
                                for (choices, _), (_, mask) in zip(test, row)]
                    for labels in product(*supports):
                        entries[labels] += prod(sign for sign, _ in row)
                target = tuple(word[:u] for u in lengths)
                assert {k: v for k, v in entries.items() if v} == {target: 1}
                checked += 1
            assert len(used) == expected
    print("Signed product tests with delayed readout and disjointness:", checked)


def check_valuation():
    count = 0
    for x in range(2, 145):
        for prime in range(2, x + 1):
            if any(prime % f == 0 for f in range(2, prime)):
                continue
            a = factorial(x)
            valuation = 0
            while a % prime == 0:
                a //= prime
                valuation += 1
            for s in [1, 2, 3, 5, 21]:
                for v in {0, s * valuation - 1}:
                    m = 14 * s * x - 2 * v
                    assert 4 * (m + 2*v) + 2 == 56 * s * x + 2
                    assert m >= 4 * prime * (s + v + 1)
                    count += 1
    print("Exact factorial threshold cases:", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    compare_prefixes()
    check_table()
    check_unit_table()
    check_valuation()
