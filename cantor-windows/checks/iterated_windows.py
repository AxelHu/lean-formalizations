"""Finite checks for the ordered five-list obstruction and its construction.

Only the size-four guarantee at each previous reset is used. This permits
more six-row candidates than preserving all the actual reset letters.
"""

from functools import lru_cache
from itertools import combinations


def pairs(symbols):
    for a, b in combinations(symbols, 2):
        yield frozenset((a, b))


def height(alphabet, forbidden):
    """Maximum length of a chain of earlier pairs. No symmetry assumption."""

    @lru_cache(None)
    def longest(current, outside):
        steps = [0]
        for older in pairs(alphabet - current - outside):
            if all(current | older | {e} in forbidden for e in outside):
                steps.append(1 + longest(current, outside | older))
        return max(steps)

    return max(
        longest(current, frozenset({z}))
        for current in pairs(alphabet)
        for z in alphabet - current
    )


def examples(length):
    """Label 0 is reserved. The current pair is 1,2."""
    q = 3 + 2 * length
    letters = frozenset(range(q))
    minimal = set()
    for j in range(1, length + 1):
        for e in (0, *range(3, 2 * j + 1)):
            minimal.add(frozenset((1, 2, 2 * j + 1, 2 * j + 2, e)))
    all_fives = set(map(frozenset, combinations(letters, 5)))
    return letters, minimal, all_fives


def group_chain(total, sizes, x):
    """Groups through x including the root and the singleton."""
    first, last = 0, total
    chain = [(first, last)]
    for size in (*sizes, 1):
        first += (x - first) // size * size
        last = min(last, first + size)
        chain.append((first, last))
    assert chain[-1] == (x, x + 1)
    return chain


def label(chain, y, branch, order):
    """One split column, outside the two new rows."""
    if y > chain[-1][0]:
        return 0
    for j in range(len(order), 0, -1):
        first, last = chain[j]
        if first <= y < last:
            return 1 + 2 * order[j - 1] + branch
    return 0


def compatible_at_entry(others, group, start):
    # At entry the current parent already accounts for one of four positions.
    left, right = group
    observed = {(y, branch if y < start else 0) for y, branch in others if left <= y < right}
    return len(observed) <= 3


def find_violation(total, sizes, order, forbidden, skip_level=-1):
    checked = 0
    candidates = 0
    for x in range(total):
        chain = group_chain(total, sizes, x)
        other_rows = [(y, k) for y in range(total) if x != y for k in range(1 + (y < x))]
        for rows in combinations(other_rows, 4):
            checked += 1
            if not all(
                compatible_at_entry(rows, group, chain[j + 1][0])
                for j, group in enumerate(chain[:-1])
                if j != skip_level
            ):
                continue
            candidates += 1
            colours = {1, 2} | {label(chain, y, k, order) for y, k in rows}
            if not any(test <= colours for test in forbidden):
                return (x, rows, colours), checked, candidates
    return None, checked, candidates


def check():
    # The full four-letter list system has arbitrary iterated-log depth.
    for q in range(5, 11):
        alphabet = frozenset(range(q))
        forbidden = set(map(frozenset, combinations(alphabet, 5)))
        assert height(alphabet, forbidden) == (q - 3) // 2
    # Minimal *ordered* forbidden families can allow boxes with >4 letters.
    for sizes in ((5,), (8, 3), (13, 6, 2)):
        order = tuple(range(1, len(sizes) + 1))
        alphabet, forbidden, all_fives = examples(len(sizes))
        assert height(alphabet, forbidden) == len(sizes)
        assert len(forbidden) == len(sizes) ** 2
        assert height(alphabet, forbidden - {next(iter(forbidden))}) < len(sizes)
        hit, count, feasible = find_violation(16, sizes, order, forbidden)
        assert hit is None and feasible > 0
        print(
            f"q={len(alphabet)}, D={len(sizes)}, forbidden={len(forbidden)}/{len(all_fives)}, six-row tests={count}, survived resets={feasible}, survived split=0"
        )

    # These two tempting changes really lose the local guarantee. The
    # violating selections pass the cardinality checks, which need not
    # encode the full compatibility information of earlier columns.
    _, forbidden, _ = examples(2)
    bad_order = find_violation(14, (8, 3), (2, 1), forbidden)[0]
    missing = find_violation(14, (8, 3), (1, 2), forbidden, skip_level=2)[0]
    assert bad_order and missing
    print("reversed pair order:", bad_order)
    print("missing inner reset:", missing)


if __name__ == "__main__":
    assert __debug__
    check()
