"""Marks of free elementary abelian subgroups of Sylow subgroups.

Compute multiplicities twice, by subgroup marks and by immediate extensions.
No large Lie module or modular decomposition matrix is used.
"""

from collections import Counter
from itertools import chain
from math import factorial, prod


def mul(a, b):
    return tuple(a[i] for i in b)


def inverse(x):
    return tuple(x.index(i) for i in range(len(x)))


def sylow(p, n):
    """Iterated wreath product, with a cycle on children at each internal node."""
    gens = []
    size = p
    while size <= n:
        assert n % size == 0
        for start in range(0, n, size):
            move = list(range(n))
            for i in range(size):
                move[start + i] = start + (i + size // p) % size
            gens.append(tuple(move))
        size *= p
    assert size == p * n
    elts = {tuple(range(n))}
    queue = list(elts)
    for g in queue:
        for x in gens:
            y = mul(g, x)
            if y not in elts:
                queue.append(y)
                elts.add(y)
    assert len(elts) == p ** ((n - 1) // (p - 1))
    return gens, elts


def order_p(x, p):
    y = x
    for _ in range(1, p):
        y = mul(y, x)
    return all(i == j for i, j in enumerate(y))


def free_subgroups(p, n, gens, elements):
    unit = tuple(range(n))
    free = sorted(x for x in elements if all(i != j for i, j in enumerate(x)) and order_p(x, p))
    letters = [unit] + free
    index = {x: i for i, x in enumerate(letters)}
    products = [
        [index.get(mul(x, y), -1) if mul(x, y) == mul(y, x) else -1 for y in letters]
        for x in letters
    ]
    actions = [[index[mul(mul(g, x), inverse(g))] for x in letters] for g in gens]

    def generate(group, last, rank):
        yield rank, group
        if len(group) == n:
            return
        # Use the greedy ordered basis of each subgroup. Include the identity.
        for j in range(last + 1, len(letters)):
            if j in group:
                continue
            extra = []
            coset = group
            for _ in range(p - 1):
                coset = tuple(products[j][i] for i in coset)
                if min(coset) < j:
                    break
                extra.extend(coset)
            else:
                new = tuple(sorted(group + tuple(extra)))
                assert len(set(new)) == p * len(group)
                yield from generate(new, j, rank + 1)

    groups = {g: rank for rank, g in generate((0,), 0, 0)}
    assert set(chain.from_iterable(groups)) == set(range(len(letters)))
    seen = set()
    classes = []
    for x in sorted(groups, key=lambda g: (-len(g), g)):
        if x in seen:
            continue
        seen.add(x)
        orbit = [x]
        for a in orbit:
            for action in actions:
                y = tuple(sorted(action[i] for i in a))
                assert y in groups
                if y not in seen:
                    seen.add(y)
                    orbit.append(y)
        classes.append((groups[x], tuple(frozenset(z) for z in orbit)))
    assert len(seen) == len(groups)
    return classes, letters


def mark(order, v, conjugates):
    count = sum(v <= q for q in conjugates)
    scale, remainder = divmod(order, len(conjugates) * len(conjugates[0]))
    assert not remainder
    return count * scale


def gaussian(c, b, p):
    r = 1
    for i in range(1, b + 1):
        r = r * (p ** (c - i + 1) - 1) // (p**i - 1)
    return r


def generating_set(group, letters):
    # Encode each permutation by its images of 0,...,n-1 in hexadecimal.
    found = {letters[0]}
    codes = []
    for i in sorted(group):
        x = letters[i]
        if x not in found:
            codes.append("".join(format(j, "x") for j in x))
            current = set(found)
            while True:
                current = {mul(x, a) for a in current}
                if current <= found:
                    break
                found.update(current)
    assert {letters[i] for i in group} == found
    return ",".join(codes) or "identity"


def solve(p, n):
    gens, elts = sylow(p, n)
    classes, letters = free_subgroups(p, n, gens, elts)
    source = [prod(p**j - 1 for j in range(1, b + 1)) for b in range(classes[0][0] + 1)]
    print(f"p={p} n={n} order={len(elts)} classes={len(classes)}")
    free = Counter()
    counts = {}
    rows = []
    for b, orbit in classes:
        q = p**b
        v = orbit[0]
        assert len(v) == q
        t = n // q
        count = p ** (b * (b - 1) // 2) * q ** (t - 1) * factorial(t - 1)
        free[b] += len(orbit)
        counts[b] = count
        rhs = count
        for c, other, m in rows:
            if c > b and m:
                count -= mark(len(elts), v, other) * m * source[c - b]
        higher = sum(v <= q0 for c, other, _ in rows if c == b + 1 for q0 in other)
        assert count == rhs - (p - 1) * higher * counts.get(b + 1, 0)
        diag = mark(len(elts), v, orbit)
        m, r = divmod(count, diag)
        assert m >= 0 and r == 0
        rows.append((b, orbit, m))
        gens = generating_set(v, letters)
        print(
            f"  rank={b} orbit={len(orbit)} diagonal={diag} higher={higher} caps={rhs} mult={m} gens={gens}"
        )
    summary = Counter((b, m) for b, _, m in rows if m)
    dims = Counter()
    for b, _, m in rows:
        dims[b] += m * (len(elts) // p**b)
    for b, count in free.items():
        assert count * counts[b] == sum(
            gaussian(c, b, p) * dims[c] * source[c - b] for c in dims if c >= b
        )
    print("  free subgroups", sorted(free.items()))
    assert sum(source[b] * r for b, r in dims.items()) == factorial(n - 1)
    positive = factorial(n - 1) - dims[0]
    assert positive == (p - 1) * free[1] * counts[1]
    print("  nonprojective dimension", positive)
    print("  (rank, multiplicity) x classes", sorted(summary.items()))
    print("  dimension coefficients", sorted(dims.items()))
    return summary, dims


if __name__ == "__main__":
    solve(2, 4)
    solve(2, 8)
    solve(3, 9)
    summary, dims = solve(2, 16)
    assert dims == {0: 39898845 * 32768, 1: 262029312, 2: 1769472, 3: 49152, 4: 2048}
    assert sum(m * count for (b, m), count in summary.items() if b) == 16222
