"""Checks for the inverse problem. Run with Python 3.11 or newer.

The default run uses integer arithmetic. The optional --lp comparison
also uses SciPy. The checks illustrate the proof, without assuming that a
finite calculation can establish the dimension formula.
"""
from collections import Counter
from math import comb
import sys

assert __debug__


def ideals(d):
    """Record the first selected column in each row, starting at zero."""
    def extend(start):
        h = len(start)
        if h == d:
            yield start
        else:
            for k in range(start[-1], h + 1):
                yield from extend(start + (k,))
    yield from extend((0,))


# Store a + b * delta as (a, b), where delta is the smaller root
# of x^2 - d*x + 1 = 0 for d >= 3. Handle d = 2 separately.
def nonnegative(d, a, b):
    if d == 2:
        return 2*a + b >= 0
    u = 2*a + b*d
    if u >= 0 and b <= 0:
        return True
    if u < 0 and b >= 0:
        return False
    diff = u*u - b*b*(d*d - 4)
    return diff >= 0 if b >= 0 else diff <= 0


def le(d, x, y):
    return nonnegative(d, y[0]-x[0], y[1]-x[1])


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def discounted(d, x, y):
    """x <= (1-delta) * y."""
    a, b = y
    if d == 2:
        return le(d, add(x, x), y)
    return le(d, x, (a+b, b-a-d*b))


def shortest(rows):
    d = len(rows)
    dist = [[(0, 0) if k == h else (3*d, 0) for k in range(d)]
            for h in range(d)]
    for j in range(1, d):
        dist[j][j-1] = 0, 0
        dist[j-1][j] = 1, 0
    for h, lo in enumerate(rows):
        for k in range(h):
            if k >= lo:
                dist[k][h] = 1, -1
            else:
                dist[h][k] = -1, 0
    for j in range(d):
        for x in dist:
            a, b = x[j]
            for k, (u, v) in enumerate(dist[j]):
                if not nonnegative(d, a+u-x[k][0], b+v-x[k][1]):
                    x[k] = a+u, b+v
    for j in range(d):
        assert dist[j][j] == (0, 0)
    return dist


def witness(rows, dist, i):
    """Return nominal costs prior to the arbitrarily small strict tilt."""
    d = len(rows)
    if i in (0, d):
        return [add(x, (1, 0)) for x in dist[0]]
    p = dist[i-1]
    lo = sub((0, 0), p[0])
    hi = sub((1, 0), p[i])
    shift = hi if le(d, lo, hi) else lo
    return [add(x, shift) for x in p]


def verify_prefix(rows, i, c):
    d = len(rows)
    zero, one = (0, 0), (1, 0)
    assert le(d, zero, c[0])
    for h, lo in enumerate(rows):
        if h:
            assert le(d, c[h-1], c[h])
        for k in range(h):
            w = sub(c[h], c[k])
            assert max(map(abs, w)) <= 2*d
            if k >= lo:
                assert discounted(d, w, one), (rows, i, h, k)
            else:
                assert le(d, one, w), (rows, i, h, k)
    assert max(abs(a) for p in c for a in p) <= 2*d
    if i < d:
        assert le(d, one, c[i]), (rows, i, c)
        if i:
            assert discounted(d, c[i-1], c[i]), (rows, i, c)


def check_pure_flag(rows):
    """Compute separately by repeated relaxation in integer units."""
    d = len(rows)
    m = (d+1)//2
    x = [0]*d
    edges = [(j, j-1, 0) for j in range(1, d)]
    for h, lo in enumerate(rows):
        for k in range(h):
            edges.append((k, h, m-1) if k >= lo else (h, k, -m))
    for _ in range(d-1):
        for i, j, w in edges:
            x[j] = min(x[j], x[i]+w)
    assert all(x[j] <= x[i]+w for i, j, w in edges)


def all_graphs(n=9):
    count = 0
    for d in range(2, n+1):
        by_size = Counter()
        for rows in ideals(d):
            dist = shortest(rows)
            check_pure_flag(rows)
            for i in range(d+1):
                c = witness(rows, dist, i)
                verify_prefix(rows, i, c)
                count += 1
            by_size[sum(h-j for h, j in enumerate(rows))] += 1
        assert by_size.total() == comb(2*d, d)//(d+1)
        print('d', d, 'ideals', by_size.total(), 'width at least', max(by_size.values()))
    print('PASS', count, 'mixed cutoffs with exact quadratic arithmetic')


def feasible(rows, i, margin):
    """No path constraints in this independent LP formulation."""
    import numpy as np
    from scipy.optimize import linprog

    d = len(rows)
    eye = np.eye(d)
    lhs, rhs = [], []

    def put(a, b):
        lhs.append(a)
        rhs.append(b)

    for h, lo in enumerate(rows):
        if h:
            put(eye[h-1]-eye[h], 0)
        for k in range(h):
            if k >= lo:
                put(eye[h]-eye[k], 1-margin)
            else:
                put(eye[k]-eye[h], -1)
    if i < d:
        put(-eye[i], -1)
        if i:
            put(eye[i-1]-(1-margin)*eye[i], 0)
    result = linprog(np.zeros(d), A_ub=lhs, b_ub=rhs, bounds=(0, None),
                     method='highs', options={'primal_feasibility_tolerance': 1e-9})
    assert result.status in (0, 2)
    return result.success


def lp_check():
    for d in range(2, 7):
        gap = .5 if d == 2 else 2/(d+(d*d-4)**.5)
        harder = []
        for rows in ideals(d):
            for i in range(d+1):
                assert feasible(rows, i, gap-1e-6)
                if not feasible(rows, i, gap+1e-6):
                    harder.append((rows, i))
        extremal = (tuple(range(d-1))+(d-2,), d-1)
        assert extremal in harder
        print('LP', d, 'limiting cutoffs', len(harder), 'includes', extremal)

if __name__ == '__main__':
    all_graphs()
    if '--lp' in sys.argv[1:]:
        lp_check()
