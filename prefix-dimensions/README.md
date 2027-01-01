# Prefix tensors and dimensions of sub-self-similar sets

[Statements](Lean/RowStatement.lean) · [Lean 4.37.1 replay](verify-prefix-dimensions.sh) · [Independent finite checks](checks/prefix-dimensions.py)

The paper supplies the mathematical proofs. This package verifies selected finite and symbolic arguments. It does not derive the dimension and concentration theorems end to end.

## How to read the results

* Sections 2–4 give two finite conversion tests. A target recording only the new digit has a mixed-depth cut test over an infinite field, or integrally with an auxiliary state transmitted towards the root. The unassisted integral case of that test remains open here. For complete prefix labels on level-homogeneous trees the forward integer-part recursion is necessary over every field and sufficient by partial maps on bases. An arbitrary oversupply of terminal labels cannot repair a zero at an earlier step.
* Sections 5–6 identify the collinear price using three explicit rules. A single law at all levels is essential. The comparison with a finite Cartesian power costs at most a constant times the square root of the logarithm of the number of doubling intervals divided by the number of factors. Section 6 gives a finite lower bound. The derivation uses no classification of prices.
* Sections 7–10 give the full joint range for scalar exponentially separated systems. The choice of the symbolic presentation matters for the invariant measures. Section 10 uses actual right endpoints of runs for the upper covering estimates. This restriction avoids losing the effect of a tail of idle symbols on spatial resolution.
* Section 11 proves sharpness of the growing-depth power threshold within one fixed algebraic system of eight maps in the plane. It includes all translates, idle padding and the closure of the constructed languages. Section 12 constructs a different pair of mixing subshifts and compares their polynomial tensors.
* The arithmetic example in Section 4 uses every even observation, not just the final level. The register label includes every bit already read. With q = 3^d and b = 4^d the first j base-four digits survive in the half-open cells at binary depth 2j because the unscaled tail is at most 2/3. For a nonnegative budget constant C the maximal schedule satisfies q^j 2^(h_j) ≤ 2^C (2j+1) b^j. An integer upper bound for 2^(C+1) therefore supplies the constant in `logarithmic_register`. Restricting a proposed solution to even observations, domination by the maximal schedule, the real logarithm estimates and the Hausdorff-measure assertion are paper steps.

## Verified statements

All names below are relative to `RowWindows`. Each module can be opened under [Lean/RowWindows](Lean/RowWindows).

| Sections | Modules | Checked content and boundary |
| --- | --- | --- |
| 2 | CutFlow, Wire, Decode | `Routing.exact_criterion` and `Routing.finite_routing` work on inductive finite trees. Local state sets come with actual bijections. The active leaves embed in the source and their state-labelled copies are permuted onto all output digits and final states. Arity indices count up from the leaves. The construction uses width equal to the product of digit counts. The paper proves the smaller common denominator, conversion to matrices, necessity for arbitrary matrices, the infinite-field construction and the shared-horizon argument. |
| 4 | Hyperplane, LinearTest, Rounding, Allocation | `Compare.support_surplus` with signed integer weights, `Compare.floor_test`, the matrix obstruction and the converse by allocation of children. `Compare.full_prefix_iff` ranges over all fields and all linear forms at the observation sites. `Compare.Converts` is equality after evaluation on every tuple of covectors with an arbitrary matrix at the leaf. Coordinate covectors recover all tensor entries. The ratio of the two initial populations is the initial copy number. |
| 4 | Harmonic, Critical, Failure, Register | `Compare.logarithmic_register` proves eventual impossibility uniformly in fields, observations and decoder. It takes a common branching divisor q coprime to b, a monotone bit schedule starting at zero and a linear upper bound on the ratio of populations. The zero-remainder run estimate and the divergent block sum are proved inside the development. The aspect concerning prepaid copies has only the paper proof. |
| 9–12 | Tree, Sparsity, Reset, Padding | `Made.local_reduction` crops an arbitrary finite window. With integer K and window length n the error count is bounded after multiplication by K by n + K(2K⁴+K²). Taking K of order n^(1/5) gives the rate. `Reduced.forced_gap`, `Padded.quiet` and `Padded.mixing` supply the prefix and gap mechanism under the actual spacing rules. These address symbolic lists, without coding them as Euclidean points. |
| 11 | Bands, Shift | `Bands.simultaneous` chooses fixed slot assignments before all tuple data. At most two exceptional ranges are charged per coordinate. `Bands.translated_band` treats the shifts, including the first run boundary. The proof of eventual disjointness of the factorial ranges, spatial counts and limits is on paper. |

The real capacity limits, the geometric construction and its dimension arguments, the concentration arguments, and the comparison of polynomial tensors in Section 12 have paper proofs only. External dimension input and the price sources are listed in the bibliography. In particular the real-line ergodic projection result is used in Sections 7 and 10.

## Reproduction

Use Lean 4.37.1 with mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. With the matching external imports built in `Lean/.lake/packages`, run the commands below from the project root shown here. An existing Lake project with the same external dependencies can instead be supplied via `MATHLIB_PROJECT`.

```sh
bash verify-prefix-dimensions.sh
python3 checks/prefix-dimensions.py
sha256sum -c SHA256SUMS
```

[Declaration audit](Lean/RowAudit.lean) · [Finite checks](checks/prefix-dimensions.py)

The script builds the 17 source modules and their root into an empty temporary directory. It checks the statement file, examines dependencies with `import all` and `Lean.collectAxioms`, and runs normal and fresh replay. The counts include generated declarations. The two compiler tags for inductive datatypes and generated recursion helpers are distinguished from logical dependencies. No local axiom is admitted. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The Python checks enumerate small field support tests up to row scaling and permutation, compare the forward floor test with a backward integer recursion over 65,536 pairs of branching schedules, and check minimum prepaid copy numbers at even depths. They are independent finite diagnostics.

The companion code is released under the MIT license of this repository. External dependencies retain their own licenses.
