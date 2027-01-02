# Linear sumsets | finite proof package

The paper has three constructive statements. This package proves the finite digit lemma of Section 3 and its application to an arbitrary finite collection of simultaneous label classes. It also proves the witness calculus in Sections 1, 2 and 4. The existence theorems for compacta are paper proofs.

## Reproduction

Use Lean 4.29.0 and a Lake project containing the dependencies pinned in verify.py, already built under .lake/packages. From the directory containing this file run

```sh
python3 -B verify.py /path/to/project
```

The verifier checks all nine dependency revisions, uses a temporary source tree, imports no local project modules from the supplied project, builds each of the 17 proof modules with warnings treated as errors, loads Routes.lean for the declaration and axiom audit, and invokes leanchecker on all 17 modules. The dependencies themselves are reused. No published object file is needed.

## Where to read

All names below are in the namespace `LinearSums`.

* `LSDigit.finite_digit` denotes the theorem `LinearSums.finite_digit` in LSDigit.lean, with definition `GoodDigit`. For every list of nonzero real weights, integer length cap r, rate 0 < s ≤ 1 and positive tolerance, there is one positive C before any lower bound on the length. At arbitrarily large lengths b the conclusion supplies a nonempty dyadic digit set D inside [0,1). Every subset whose diameter is at most 2^(-t) has size at most C 2^(-st) #D for every integer 0 ≤ t ≤ b. The count of occupied terminal dyadic cells is bounded for every word of at most r weights taken from the list, with repetitions. Zero weights can be omitted. `digit_with_zero` in LSTest.lean includes s = 0.
* `LSGrid`, `LSScale`, `LSBox`, `LSFaces`, `LSGrowth` prove the additive grid triangle, doubling by translates, commutation of the monomial axes, the last difference inequality and `grow_box`. The finite implementation uses the additive Ruzsa inequality in mathlib on integer cells and a one-bit carry bound. It needs no separation hypothesis for the generators. `count T E` uses frequency T, so the paper's grid width is 1/T.
* `LSProgression`, `LSCrossing`, `LSOccupancy`, `LSRound`, `LSMass`, `LSUpper` give the concrete small interval progression, actual choice of the first crossing, local concentration via two cell indices and six tags, the effect of rounding and translation, and the common growth estimate. Logs internal to these modules are natural. The product of the rate with log 2 in `GoodDigit` converts back to bits.
* `LSRows` and `LSCosts` give the equivalence `recover_iff` between an identity for every real input and the grouped coefficient sums, surjectivity on used labels, composition, the exact charge identity and `cost_comp`. `absorb_inside` checks the clipped arithmetic for the last step of the independence argument.
* `LSExtension` proves `agrees`, `extension_range`, `extension_rule` and `minimal` for the actual supremum over witnesses. The order-theoretic argument allows an arbitrary set of rows. The countability hypothesis in the paper is used for the geometric realization.
* `LSAllocation` proves the two-coordinate cancellation and `uncancellable_iff`. The latter uses assignments into the whole block, sending positions outside the given label class to none. `LSTest.joint_test` denotes the theorem `LinearSums.joint_test` in LSTest.lean. Each label class can have its own source, target block, assignment and scale. No full-rank assumption on the combined rows is made. After choosing the allocations, a single digit set works for all surviving classes, with all digits in the higher-rate classes allowed to be arbitrary reals. The support bound is for the scalar output, with all lower-rate inputs constrained only to the common digit set.

## Remaining paper arguments

The proof package does not enumerate infinite tests, construct the limiting compacta, or prove the Hausdorff, probability, Fourier or gauge conclusions in Lean. In particular, an assertion about the number of grid cells of a finite set is not itself a Hausdorff dimension assertion. Uniformity at intermediate depths, needed in the infinite construction, is part of the proved finite result.
