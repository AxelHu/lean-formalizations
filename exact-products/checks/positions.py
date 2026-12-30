"""Finite checks of the directed costs for the flag and affine arguments."""
from itertools import combinations, product
from collections import Counter

stats = Counter()


def transitive(group):
    return all((a,c) in group for a,b in group for j,c in group if b == j)


def check(d):
    indices = range(d)
    lower = {(a,b) for b,a in combinations(indices,2)}
    universe = sorted(lower)
    for mask in range(1 << len(lower)):
        hidden = {p for j,p in enumerate(universe) if (mask >> j) & 1}
        if not transitive(hidden):
            continue
        stats['admissible'] += 1
        visible = lower - hidden
        group = hidden | {(i,i) for i in indices}
        roots = {i: {(a,b) for (a,b) in visible if (a,i) in group and (i+1,b) in group} for i in range(d-1)}
        for first in (0,1):
            active = [i for i in roots if i >= first and roots[i]]
            if not active:
                for a,b in lower:
                    if b >= first:
                        assert ((a,b) in hidden) == all((j+1,j) in hidden for j in range(b,a))
                if first:
                    cols = sorted(a for a,b in visible if b == 0)
                    assert not cols or cols == list(range(cols[0],d))
                continue
            # All equal gaps, alternating gaps and a sample of asymmetric gaps.
            for gaps in [(1,)*(d-1), tuple(range(1,d)), tuple((j%2)+1 for j in indices)]:
                w = {p:sum(gaps[p[1]:p[0]]) for p in lower}
                q = {(a,b):max([w[p,s] for p,s in visible if (p,a) in group and (b,s) in group]+[0])
                     for a,b in product(indices, repeat=2)}
                for a,b,c in product(indices, repeat=3):
                    assert q[a,b] <= q[a,c] + q[c,b]
                for i in active:
                    B = max(w[x] for x in roots[i])
                    assert B == q[i,i+1]
                    if any(gaps[j]*B < gaps[i]*q[j,j+1] for j in active):
                        continue
                    if sum(gaps[j]*B == gaps[i]*q[j,j+1] for j in active) > 1:
                        stats['ties'] += 1
                    for p in roots[i]:
                        if w[p] == B:
                            assert transitive(hidden|{p}) and q[p] == B
                            stats['removals'] += 1
                    # M=1. rho sufficiently large relative to every distinct price.
                    Q = max(q.values())
                    small = 11*(1+Q)
                    large = 3*small + small*Q
                    rho = 5*large
                    h = {}
                    for p,v in q.items():
                        a,b = p
                        marked = (a,i) in group and (i+1,b) in group and v == B
                        h[p] = rho*v + (0 if p in group else small if marked else large)
                    for a,b,c in product(indices, repeat=3):
                        both = (a,c) not in group and (c,b) not in group
                        assert h[a,c] + h[c,b] >= h[a,b] + both*small
                        stats['triangles'] += 1


for dim in range(2,7):
    check(dim)
    print('through',dim,dict(stats))

