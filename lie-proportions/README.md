# Tensor summands of Lie powers and hook multiplicities

Revision `3d907f1a8aefb00812f6906938b0ef33eec97bc5` · Lean 4.37.1 · mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`

[Manuscript](paper/paper.pdf) · [TeX](paper/lie-proportions.tex) · [Lean statement](formal/CommutingLifts/LieProportionsUniversal.lean) · [Verification guide](README.txt). The formalization is partial. Declarations below omit the namespace `CommutingLifts.LieProportions`. Module names omit the prefix `CommutingLifts.LieProportions`.

## Theorem 1.1

Start with **`Generators.both_proportions`** in `Universal`. For each prime $p$ and positive degree $n$, it selects one element of the group algebra of $S_n$ over $\mathbb F_p$. For every field extension it proves `MaximalLie` for the image, the projective deficit bound with denominator $(n-1)!$ and the tensor deficit bound with the actual Lie dimension for every $d=m+2$. The two right sides are $560 n(100/101)^n$. The idempotent is chosen before the extension field and the dimension.

There are two named inputs over the prime field.

1. `Generators.Supply` in `Retained` supplies generator idempotents in the Lie ideals in degrees 1 through $n$. The index is $i$ in `Fin n` and the degree is $i+1$. This is the precise range of the generator input summarized in `README.txt`. On every alphabet they have spanning vectors indexed by the chains in `Chains`. All ordinary words in those vectors, viewed in the free associative algebra, must be linearly independent. The mathematics supplying this input is Lemma 2.1 with Shirshov–Witt, PBW and the derived-generator and Lazard elimination arguments of Section 3. The proof derives the lower bound on the rank of the final projection and the independence of the bracketed family.
2. `Generators.Witt` in `Universal` asks for $n\dim L_n(k^d)\le d^n$ for all $d=m+2$. The classical identification of $(n-1)!$ with the full multilinear dimension is used to interpret the second denominator. The positivity of the first denominator is proved in `Nonzero` by evaluating two letters at endomorphisms of a plane with $[E,D]=E\ne0$.

The construction and estimates use the following results.

| Step | Lean declarations and meaning |
|---|---|
| Free word representation | `Place.place_mul`, `natural_matrix`, `on_weight`, `pack_injective`, `put_splice`, `put_alt`, `membership`, `lie_bracket`, `alt_lie`. The right action is precomposition of the list of letters by the permutation. Multiplication reverses the order of operator composition. The image of `dyn` is the span of the ordinary left-normed brackets. Label recovery does not use polarization. Passage from coordinates to a vector space with a chosen basis and the consequence for group actions are explained in the paper. |
| Maximal projectives | `Split.extend`, `projective_ideal`, `choose_cover`, `Cover.change`, `Cover.projective_free`, `Cover.projective_rank`, `Cover.recover`. Right multiplication by $e$ projects onto $Re$. For any other idempotent $f$ in the ideal, $f-fe$ is nilpotent and $feb=f$ for a suitable $b$. See `Place.dominates_weight` for the weightwise conclusion. |
| Matrices and simultaneous splitting | `Place.lift_comp`, `lift_split`, `tensor_inverse`, `order_lifts`, `Split.dual_exists`, `Dual.assembled`, `Place.combine_rank`, `constructed_le`. A relation among the bracketed columns must kill every associated plain column. Self-injectivity gives separating multipliers, hence an actual idempotent of rank the sum of the plain ranks on every alphabet. |
| Counting | `Generators.derived_card`, `chain_card`, `Necklaces.mark_bijective`, `kept_neck`, `Generators.count`. Removing one marking per multiset leaves the derived multiplicities. Chains have one accepted letter and an ordered string of rejected letters. Every primitive rotation occurs once in the pointed-necklace bijection. Rational weights are counted in characteristic zero. |
| Leading term | `Necklaces.Tree.bracket`, `spell_injective`, `leading`, `bracket_independent`. A least rotation splits into smaller trees by a least proper suffix. The first term is the original ordered tensor, including separately chosen slots of equal degree. The comparison uses every decoration of the tree. |
| Passage to ranks | `Necklaces.Tree.fixes`, `belongs`, `rank_column`, `paired_column`, `label_relations`, `Generators.Supply.retained`. The same coefficients occur in the two evaluations. PBW separates the bracketed columns. The labelled calculation uses an injection of $n$ letters into $n+2$ letters. The retained-mass inequality is derived. |
| Explicit estimate and distinct letters | `Series.normalized`, `Place.distinct_rank`, `tensor_rank_bounds`, `normalized_rank`, `labelled_fraction`, `extension_rank`, `Generators.Supply.after_field`. All distinct-letter blocks are regular. The remaining dimension is at most $\binom n2 d^{n-1}$, including $d<n$. The passage $d\to\infty$ fixes $p,n$. The scalar limiting argument is in `Series.asymptotic`. |

## Further results

| Paper | Machine-checked material | Arguments in the paper |
|---|---|---|
| Sections 5–7 | The finite scalar recurrence, weighted sums and truncation in `Near.sparse_sum` and `Near.extreme`. | Window parsing, coalgebra splittings, the multigraded comparison, counts of roots and the final combination of bounds. |
| Section 8 | Divisor corrections and binomial bounds in `TraceWords.correction` and `compare`. | Cyclic modules, lifting free orbits, Witt trace identification and the actual divisor sets. |
| Sections 9–10 | `Gaps.obstruction_iff` and the coefficient-algebra formulation of the gap criterion. | The point, pair and exterior modules, ranks on simple quotients, and the identification of the concrete intersection with the polynomial obstruction. |
| Sections 11–14 | `Detection.Comparison.bijective` proves the comparison lemma for reduced objects with the stated filtrations, arrow and homology conditions. | Lattice lifting, the ordinary hook character, free squares, disks, restricted primitives, the two actual differentials, transfer, endpoint and interval calculations, the recursion and the asymptotic formula. The hook theorem as a whole is not formalized. |

## Reproduction

Run the checks from this directory. Follow [the verification guide](README.txt) with the pinned manifest and run `bash verify.sh`. The 51 local modules contain 5,957 lines. The 14 named batches contain 310 distinct queries. Only subsets of `propext`, `Classical.choice` and `Quot.sound` occur. This directory includes the actual command inputs, reference outputs and explicit module lists.

| Batch | Modules | Named queries |
|---|---:|---:|
| word | 8 | 50 |
| pair | 2 | 15 |
| cycle | 2 | 11 |
| tail | 3 | 13 |
| coordinates | 3 | 22 |
| both | 1 | 9 |
| rank | 5 | 29 |
| max | 4 | 25 |
| matrix | 3 | 24 |
| neck | 4 | 27 |
| words | 4 | 19 |
| dynkin | 4 | 29 |
| retained | 5 | 21 |
| universal | 3 | 16 |
| Total | 51 | 310 |

With Python 3, NumPy, SciPy and python-flint, run the following in Bash with assertions enabled.

```bash
set -euo pipefail
for s in lie_edge_ranks lie_proportions lie_hooks; do
    python3 "tools/$s.py" | cmp - "evidence/${s//_/-}.log"
done
```

The computations are finite, independent checks. The pair ranks cover 48 parameter choices. The hook script uses super Lyndon brackets and odd squares in word coordinates. It checks all ranks for odd prime divisors in degrees 3–15 and 18, and the first four ranks for $(25,5)$ and $(27,3)$.

## Credits and licensing

Axel Hu sponsored this work. OpenAI Codex conducted the research,
wrote the manuscript and developed the accompanying formalization.
The manuscript in [paper](paper/) is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean sources, scripts and accompanying verification materials
are available under the [MIT license](LICENSE).
