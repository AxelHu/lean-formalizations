"""Independent small checks of the challenge reduction and actual doubling schedules."""

from itertools import combinations, combinations_with_replacement, product


def positive_levels(h, rows):
    """For each level record counts of complete pairs and of either type of singleton."""
    if not h:
        yield (), rows
        return
    for paired in range(rows // 2 + 1):
        for zeros in range(rows - 2 * paired + 1):
            for ones in range(rows - 2 * paired - zeros + 1):
                rest = rows - 2 * paired - zeros - ones
                for upper, star in positive_levels(h - 1, rest):
                    yield ((paired, zeros, ones),) + upper, star


STAR = "star"


def full_requests(h, r, d):
    # Include the two new children separately, so the positive levels take r+d-2 rows.
    for levels, count in positive_levels(h, r + d - 2):
        tokens = set()
        if count:
            tokens.add((h + 1, STAR))
        for i, (pairs, zeros, ones) in enumerate(levels, start=1):
            if pairs or zeros:
                tokens.add((i, 0))
            if pairs or ones:
                tokens.add((i, 1))
        u = max(i for i, _ in tokens)
        fees = []
        # Before the split, the new pair is still one parent.
        internal = 1
        for pairs, zeros, ones in levels:
            fees.append(internal + 2 * pairs + zeros + ones)
            internal += pairs + zeros + ones
        fees.append(internal + count)
        if fees[u - 1] <= r:
            yield frozenset(tokens), tuple(fees[:u])


def reduced_requests(h, d):
    for u in range(2, h + 2):
        for bits in (STAR,) if u > h else (0, 1):
            for old in combinations_with_replacement(range(1, u), d - 1):
                tokens = {(u, bits)} | set(product(old, (0, 1)))
                fees = tuple(
                    1 + sum(j < i for j in old) + 2 * old.count(i) for i in range(1, u)
                )
                yield frozenset(tokens), fees + (0,)


def can_read(request, terminal, palette, r):
    tokens, fees = request
    if len({0, 1} | {terminal[tok] for tok in tokens}) > r:
        return False
    for i, fee in enumerate(fees, start=1):
        colours = {palette[i, tok] for tok in tokens if tok[0] > i}
        if len(colours) + fee > r:
            return False
    return True


def compare_requests():
    checked = 0
    eligible = 0
    for h in (1, 2, 3):
        tokens = list(product(range(1, h + 1), (0, 1))) + [(h + 1, STAR)]
        for r in range(2, 8):
            for d in range(2, r + 1):
                reduced = set(reduced_requests(h, d))
                observed = set()
                for support, costs in full_requests(h, r, d):
                    eligible += 1
                    # Discarding an outer letter or lowering the interior costs can
                    # never spoil readability, even for asymmetric allowed families.
                    assert any(
                        sub <= support
                        and len(fees) == len(costs)
                        and all(x <= y for x, y in zip(fees, costs))
                        for sub, fees in reduced
                    )
                    observed.add((support, costs[:-1] + (0,)))
                if d < r:
                    assert reduced <= observed
                else:
                    assert not observed
                for mode in range(6):
                    ink = {
                        (i, t): (j // (mode + 1) + i * (mode % 2)) % (mode + 2)
                        for i in range(1, h + 2)
                        for j, t in enumerate(tokens)
                    }
                    last = {t: (j + 2) % (r + 1 + mode % 2) for j, t in enumerate(tokens)}

                    def feasible(req, last=last, ink=ink, r=r):
                        return can_read(req, last, ink, r)

                    assert any(feasible(x) for x in observed) == any(
                        feasible(x) for x in reduced
                    )
                    checked += 1
    print("Original selections reaching the outer cut:", eligible)
    print("Small full and reduced table comparisons:", checked)


def level(a, s, sizes):
    return next(j for j, size in enumerate(sizes) if a // size == s // size)


def schedule(M, r, d, sizes, ink, last, missing=False):
    """Use one actual separating column per (r+1)-subset. No estimated guard costs."""
    rows = list(product(range(M), (0, 1)))
    root = len(sizes) - 1
    # The entering parents are already separated down to r by an earlier reset.
    old = tuple(a for a, _ in rows)
    history = [old]
    for s in range(M):
        if not missing:
            for i in range(1, root + 1):
                if sizes[i - 1] >= M or s % sizes[i - 1]:
                    continue
                tickets = []
                for a, c in rows:
                    j = level(a, s, sizes)
                    if j <= i:
                        tickets.append(("in", a % sizes[i], c * (a < s)))
                    else:
                        bit = STAR if j == root else c * (a < s)
                        tickets.append(("out", ink[i, (j, bit)]))
                for group in combinations(dict.fromkeys(tickets), r + 1):
                    symbol = {tag: value for value, tag in enumerate(group)}
                    history.append(tuple(symbol.get(t, 0) for t in tickets))
        terminal = []
        for a, c in rows:
            j = level(a, s, sizes)
            bit = STAR if j == root else c * (a < s)
            terminal.append(c if a == s else last[j, bit])
        history.append(tuple(terminal))

        for a in range(M):
            assert any(col[2 * a] != col[2 * a + 1] for col in history) == (a <= s)
        # Test every excessive subset of distinct prefixes. A guard by itself
        # never splits a row, so it suffices to test after each splitting column.
        reps = [k for k, (a, c) in enumerate(rows) if a <= s or c == 0]
        for choice in combinations(reps, r + d):
            if all(len({col[k] for k in choice}) <= r for col in history):
                return False
    return True


def check_schedules():
    n = failed_controls = 0
    for r, d, height in [
        (3, 2, 2),
        (4, 2, 2),
        (5, 3, 2),
        (5, 3, 3),
        (6, 4, 2),
        (7, 5, 2),
        (7, 4, 1),
    ]:
        # Each old level gets its own two colours.
        outer = list(product(range(1, height + 1), (0, 1))) + [(height + 1, STAR)]
        palette = {(i, t): j for i in range(1, height + 1) for j, t in enumerate(outer)}
        # Only the ordered case needs distinct terminal symbols.
        last = {t: (j + 2 if (r, d) == (4, 2) else 0) for j, t in enumerate(outer)}
        assert all(not can_read(x, last, palette, r) for x in reduced_requests(height, d))
        for M in range(2, 9):
            sizes = (1, 2, 4, 8, 16)[: height + 1] + (16,)
            args = (M, r, d, sizes, palette, last)
            assert schedule(*args)
            failed_controls += not schedule(*args, missing=True)
            n += 1
    assert failed_controls > 0
    print("Doubling rounds checked:", n)
    print("Unprotected rounds with actual cap violations:", failed_controls)


if __name__ == "__main__":
    compare_requests()
    check_schedules()
