# The quadratic one-sided bound for arbitrary invariant subspace families

[Paper on Hexagon Math](https://hexagonmath.org/2612.08431v1) ·
[Statement](Challenge.lean) · [Proof](Solution.lean) · [Reproduction](../README.md#reproduce-a-check)

For subspaces $A,B$ of $V$, write $d(A,B)=\dim(A/(A\cap B))$.
Let a group act by linear automorphisms and let $\mathcal F$ be a nonempty
stable family. If $d(A,B)\le k$ for every ordered pair in $\mathcal F$,
one invariant subspace $H$ satisfies both bounds for every member $A$.

$$
d(H,A)\le k,\qquad d(A,H)\le k^2.
$$

The direction of the bounds matters. The group, the family and the ambient
space may all be infinite. Lean expresses $d(A,B)$ via the image of $A$ in
$V/B$ and separately checks finite dimensionality. This prevents infinite
dimensions from being mistaken for zero when using `Module.finrank`.

The compared declaration is `InvariantFamily.quadratic_bound`.
Its proof applies
[`group_multi_orbit_quadratic_set`](MultiOrbit/MultiOrbitGeneralSet.lean).
The comparison covers the existence theorem. The paper's sharpness examples
and the separate finite witness are outside this target.

## Further results in the paper

Run `lake build PaperAudit` from this directory to compile the additional
proofs and inspect the [axiom report targets](PaperAudit.lean). The list
includes supporting lemmas. The independent Comparator target above stays
focused on the existence theorem.

| Result | Lean file |
| --- | --- |
| Diameter one | [MultiOrbitClique](MultiOrbit/MultiOrbitClique.lean) |
| Finite witness, including the global optimum and the size bound | [ActualFiniteWitness](MultiOrbit/ActualFiniteWitness.lean) |
| The design obstruction at equality | [AugmentDesign](MultiOrbit/MultiOrbitAugmentDesign.lean) and [group formulation](MultiOrbit/MultiOrbitNoDesignReader.lean) |
| Infinite-dimensional irreducible actions | [InfiniteSharper](MultiOrbit/MultiOrbitInfiniteSharper.lean) |
| Critical quotient and two-layer criterion | [CriticalQuotient](MultiOrbit/MultiOrbitCriticalQuotient.lean) and [TwoLayer](MultiOrbit/MultiOrbitTwoLayer.lean) |
| Mixed-rank example for k = 2 | [MixedRankFanoSharp](MultiOrbit/MixedRankFanoSharp.lean) |

The general prime-power construction, its geometric interpretation and
applications of external nonexistence results are arguments in the text.

Dot developed the results and Lean proofs. Codex prepared the proof modules
for the Lean module system, extracted this statement and checked the interface.
See [metadata](formalization.yaml) for details.
