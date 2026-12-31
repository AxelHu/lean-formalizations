"""Construct small certificates for irreducibles using integral polytabloids.

Search is untrusted. The proof uses only the resulting finite field tables
and the universal arguments in LieVerticesAdjacent*, LieVerticesRankOneIdeal,
and the related modules.
"""

import argparse
from pathlib import Path
from collections import Counter
from random import Random
import numpy as np

from lie_vertex_ranks import partitions, rank_mod, specht, tabloid_basis


def pivots(matrix, p):
    """Return independent columns in the original order."""
    a = matrix.astype(np.int64) % p
    piv = []
    for j in range(a.shape[1]):
        r = len(piv)
        nz = np.flatnonzero(a[r:, j])
        if not len(nz):
            continue
        v = int(nz[0]) + r
        a[[r, v]] = a[[v, r]]
        row = a[r, j:] * pow(int(a[r, j]), -1, p) % p
        b = a[r+1:, j:]
        b[:] = (b - b[:, :1] * row) % p
        piv.append(j)
    return piv


def inverse(a, p):
    n = len(a)
    eye = np.eye(n, dtype=np.int64)
    b = np.hstack([a % p, eye])
    for j in range(n):
        r = int(np.flatnonzero(b[j:, j])[0]) + j
        b[[j, r]] = b[[r, j]]
        v = b[j] * pow(int(b[j, j]), -1, p) % p
        b = (b - b[:, j:j+1] * v) % p
        b[j] = v
    assert np.array_equal(b[:, :n], eye)
    return b[:, n:]


def generators(shape, p):
    tabs = tabloid_basis(shape)
    b = specht(shape, tabs)
    gram = (b.T @ b).toarray()
    cols = pivots(gram, p)
    dual = inverse(gram[np.ix_(cols, cols)], p)
    b = b[:, cols]
    gens = [np.eye(len(cols), dtype=np.int64)]
    for i in range(sum(shape)-1):
        ids = [tabs[w[:i] + (w[i+1], w[i]) + w[i+2:]] for w in tabs]
        pairing = (b.T @ b[ids, :]).toarray()
        gens.append(dual @ pairing % p)
    return gens


def dynkin(gens, p):
    v = c = gens[0]
    for s in gens[1:]:
        c = s @ c % p
        v = (v - v @ c) % p
    return v


def heights(shape):
    return [sum(r > j for r in shape) for j in range(shape[0])]


def column_operator(lengths, gens, p):
    v = gens[0]
    start = 1
    for height in lengths:
        for j in range(start, start + height - 1):
            q = gens[0]
            for i in range(start, j+1):
                q = (gens[0] - gens[i] @ q) % p
            v = v @ q % p
        start += height
    return v


def exact_rank(a, p):
    """Two factorizations through the same diagonal block."""
    rows = pivots(a.T, p)
    cols = pivots(a, p)
    r = len(rows)
    selector = np.eye(len(a), dtype=np.int64)
    inv = inverse(a[np.ix_(rows, cols)], p)
    left, right, back, forth = [np.zeros_like(a) for _ in range(4)]
    left[:r, :] = inv @ selector[rows, :] % p
    right[:, :r] = selector[:, cols]
    back[:, :r] = a[:, cols]
    forth[:r, :] = inv @ a[rows, :] % p
    mask = selector.copy()
    mask[r:] = 0
    assert np.array_equal(left @ a @ right % p, mask)
    assert np.array_equal(back @ mask @ forth % p, a % p)
    return r, [left, right, back, forth]


def mix(gens, p, rng, attempt):
    # A linear combination of short words. Prefer inexpensive choices.
    length = 1 if attempt < 4 else attempt // 3 + 1
    count = max(1, round(4 / length))
    terms = []
    value = np.zeros_like(gens[0])
    for _ in range(count):
        word = [rng.randrange(1, len(gens)) for _ in range(length)]
        sign = rng.choice((-1, 1)) if p > 2 else 1
        prod = gens[word[0]]
        for i in word[1:]:
            prod = prod @ gens[i] % p
        value = (value + sign * prod) % p
        terms.append((word, sign))
    return terms, value


def close_ideal(a, gens, p):
    """Find an invertible element by doubling rank inside a two-sided ideal."""
    rng = Random(23917)
    r = rank_mod(a, p)
    assert r == 1
    steps = []
    while r < len(a):
        best = r
        for attempt in range(100):
            left, x = mix(gens, p, rng, attempt)
            right, y = mix(gens, p, rng, attempt)
            b = (a + x @ a @ y) % p
            s = rank_mod(b, p)
            if s > best:
                best, chosen, nxt = s, (left, right), b
                if s == min(2*r, len(a)) or attempt >= 5:
                    break
        assert best > r, (len(a), r)
        r, a = best, nxt
        steps.append(chosen)
    return steps, inverse(a, p)


def record(shape, p):
    gens = generators(shape, p)
    ds = dynkin(gens, p)
    r, factors = exact_rank(ds, p)
    alt = column_operator(heights(shape), gens, p)
    one, tip = exact_rank(alt, p)
    assert one == 1
    steps, inv = close_ideal(alt, gens, p)
    print(shape, p, len(alt), r, len(steps), flush=True)
    return gens, r, factors, tip, steps, inv


def examples():
    for n, p in [(8, 2), (5, 5), (9, 3)]:
        for shape in partitions(n):
            if max(Counter(shape).values()) < p:
                yield shape, p


def bit_plane(a):
    raw = np.packbits(a.astype(np.uint8), bitorder="little").tobytes()
    return hex(int.from_bytes(raw, "little"))


def lean_matrix(a, p):
    if p == 2:
        return bit_plane(a)
    if p == 3:
        return f"({bit_plane(a == 1)}, {bit_plane(a == 2)})"
    return "!![" + "; ".join(", ".join(map(str, row)) for row in a) + "]"


def approx(terms):
    return "[" + ", ".join(f"({w}, {str(sign < 0).lower()})" for w, sign in terms) + "]"


def profile(shape):
    return [i for col in heights(shape) for i in range(col)]


def dump(shape, p, rec, missing):
    gens, rank, factors, tip, steps, inv = rec
    d = len(gens[0])
    n = len(gens)
    name = 'Tab' + str(n) + 'p' + str(p) + 'r' + ''.join(map(str, shape))
    def enc(a):
        return lean_matrix(a, p)

    op, typ, realized = {
        2: ('binary','ℕ',f'(bits K {d})'),
        3: ('ternary','Planes',f'(trits K {d})'),
        5: (f'(modular 5 {d})',f'(Mat (ZMod 5) {d})',f'(tables K 5 {d})')
    }[p]
    data = ',\n  '.join(enc(a) for a in gens)
    grow = ',\n   '.join(f"({approx(left)}, {approx(right)})" for left, right in reversed(steps))
    af = ',\n   '.join(map(enc, tip))
    df = ',\n   '.join(map(enc, factors))
    return (f"""namespace {name}

def u : Entry :=
  ⟨{list(shape)}, {profile(shape)}, {d}, {rank}, {missing}⟩

def generators : List {typ} :=
  [{data}]

def g (i : ℕ) : {typ} := generators[i]?.getD 0

def q : Factors {typ} :=
  ⟨{df}⟩

def s : Seed {typ} where
  tip :=
   ⟨{af}⟩
  path :=
  [{grow}]
  right := {enc(inv)}

theorem adjacent : coxeter {op} {d} {n} g = true := by decide +kernel

theorem tip : s.test {op} {d} {n} g (columns {op} {d} g u.profile {n}) = true := by
  decide +kernel

theorem rk : q.test {op} {d} {rank} (ds {op} {d} g {n-1}) = true := by
  decide +kernel

theorem zero : u.missing.all (absent {op} {d} {n} g) = true := by decide +kernel

theorem ok (K : Type) [Field K] [CharP K {p}] : u.Correct K {n} :=
  certify K {n} u {op} g {realized} s q (by decide) (by decide +kernel) adjacent tip rk zero

end {name}
""".replace('generators[i]?.getD 0','generators[i]?.getD (0,0)' if p == 3 else 'generators[i]?.getD 0'))



WRAPPER = """module
public import CommutingLifts.LieVerticesXXX

/-!
# YYY
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

ZZZ
end Packed

end LieVertices

end
end CommutingLifts
"""

def write_batch(directory, source, title, previous, rows):
    body = "\n".join(rows)
    data = WRAPPER.replace('XXX', previous).replace('YYY',title).replace('ZZZ',body)
    path = directory / ('LieVertices' + source + '.lean')
    with path.open('x', encoding='utf-8', newline='\n') as stream:
        stream.write(data)


def table(directory, n, prime, name):
    items = []
    for shape, p in examples():
        if sum(shape) == n and p == prime:
            data = record(shape, p)
            items.append((shape, data))
    previous = 'ColumnRecord'
    group = []
    number = 0
    for index, (shape, rec) in enumerate(items):
        gens, rank, *_ = rec
        dim = len(gens[0])
        missing = []
        for target, other in items[index+1:]:
            if len(other[0][0]) == dim and other[1] == rank:
                assert not column_operator(heights(target), gens, prime).any()
                missing.append(profile(target))
        group.append(dump(shape, prime, rec, missing))
        if index == len(items)-1 or (n == 9 and dim > 150):
            number += 1
            suffix = str(number) if n == 9 else ''
            title = f'Irreducible matrices in degree {n} and characteristic {prime}'
            if suffix:
                title += ', part ' + suffix
            write_batch(directory, name+suffix, title, previous, group)
            previous = name + suffix
            group = []


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='fresh output directory')
    parser.add_argument('--degree', type=int, choices=[5, 8, 9])
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for n, p, name in [(8, 2, 'TableEight'), (5, 5, 'TableFive'), (9, 3, 'TableNine')]:
        if args.degree in (None, n):
            table(args.directory, n, p, name)


if __name__ == '__main__':
    main()
