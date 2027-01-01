# Hausdorff dimensions of Cartesian powers

The two arguments in this package can be checked independently of the constructions with digits. Files use Lean 4.29.0 and the namespace `ProductRates`.

## Statements proved here

* [PDJoint](PDJoint.lean), `joint_repeat`, proves Proposition 4.1 directly for three Borel probabilities on second countable metric spaces. The finite index type has cardinality k ≥ 1. Its right side is the upper Hausdorff dimension of the joint law with k copies of the last factor. The left side uses the upper dimension on two factors, 1/k times the upper dimension on the separate witness, and (k−1)/k times the lower dimension of that witness together with the k copies. [PDWitness](PDWitness.lean) combines two positive events and a full event. It also proves the local mass inequality before passage to dimensions. Setting k = 2 gives the inequality used in §4.5 after grouping factors of orders 2, 3 and 1.
* [PDRepeated](PDRepeated.lean), `repeat_many`, gives the two-factor version for any nonempty finite copy index. [PDThird](PDThird.lean) includes `repeat_second` and `third_power` on nested binary products, with the half written as division by two. [PDPowerMass](PDPowerMass.lean) and [PDReplica](PDReplica.lean) give the section and mass arguments. [PDIndices](PDIndices.lean) starts at infima of `dimH` over positive and full Borel sets. [PDFrostman](PDFrostman.lean), [PDVitali](PDVitali.lean) and [PDSmall](PDSmall.lean) give the regular sets, covering by enlarged balls, and Hausdorff bounds. The dimensional estimates have no pointwise dimension hypothesis.
* [PDGroups](PDGroups.lean), `all_groups`, proves the application of Lemma 5.1 to all groups in (U) with additive L and U = D. The cost function is on an additive commutative monoid. The hypotheses in [PDLayer](PDLayer.lean) are zero at zero, monotonicity under addition and subadditivity. A cost prescribed only on a down-set of types extends by taking the maximum over prescribed subtypes. Indeed a subtype of a sum splits into subtypes of the two summands. This last reduction is on paper. [PDGreedy](PDGreedy.lean) and [PDFill](PDFill.lean) handle repeated labels and the simultaneous layer allocation.

The repacking of isomorphic copies into the paper's indexing convention, the finite profile classification outside this allocation lemma, the numerical example, realization, Fourier and orbit arguments are not formalized by this package. The rational calculation supplied with the paper runs separately.

## Replay

```sh
python3 -B verify.py /path/to/pinned/project
```

[verify.py](verify.py) lists all nine required dependency revisions. It expects their Lake caches already built, checks clean tracked dependencies, and uses a fresh temporary directory. No proof modules from the parent project are imported. Each source is compiled with warnings treated as errors. [Routes.lean](Routes.lean) traverses all local constants and checks the union of their axiom closures against `propext`, `Classical.choice` and `Quot.sound`. It also reports 48 individual signatures and their dependencies. Finally `leanchecker` replays all 14 modules. Use assertions in Python.
