# A Cantor square invisible to quasianalytic functions

The 12 modules below formalize selected arguments of Sections 3, 4, 6, 7 and 8. They are independent of other local papers. The theorem and lemma names listed in Routes.lean are in the namespace `FlatJets`.

## Reproduction

With Lean 4.29.0 and the nine dependency revisions pinned in verify.py already built under a Lake project's .lake/packages, run the following from this directory.

```sh
python3 -B verify.py /path/to/project
```

The verifier checks those revisions, builds the 12 modules in an isolated source tree with warnings treated as errors, checks all the exported routes and audits the proof constants. It replays the modules with leanchecker. It reuses the pinned library builds without importing the host project's own modules.

## Geometric input and flat germs

1. [FJChords](FJChords.lean). `Chord.kill` uses strict differentiability and a rescaled limit of chords with both endpoints in a zero set. `HasChords.regular` proves the scalar regular-zero test from a dense span of such directions at almost every point of every relatively closed test set. The paper proves the directional property for its graphs by differentiation in binary parameters.
2. [FJRegular](FJRegular.lean). The input `RegularNull μ U` concerns smooth scalar functions on an open set U. The outputs `RegularNull.vector` and `RegularNull.jet` give, in finite dimensions, the analogous vector result and the vanishing of every iterated derivative almost everywhere on the zero set. Each function can have a different exceptional null set.
3. [FJDefect](FJDefect.lean) and [FJProjection](FJProjection.lean). The residual of a linear map A is A minus A composed with the fixed endomorphism P. `RegularNull.last` and `RegularNull.next` pass from zero residual to the last slot and the first derivative of the derivative. `RegularNull.projected_order` proves invariance in every slot. The induction uses only symmetry in order two, as in Remark 7.1.
4. [FJThrough](FJThrough.lean). `RegularNull.flat` computes the derivatives of the actual affine substitution and subtraction on a neighbourhood of the point. It proves that, at almost every x in U satisfying the first-order condition, the difference of f and its pullback by y ↦ x + P(y−x) is flat at x. P need not be idempotent.
5. [FJImage](FJImage.lean). `RegularNull.carry` and `positive_witness` give the image conclusion of Theorem 1.3 for a countable family of endomorphisms and a subset A of U. In addition to the regular-zero test, the inputs are null images of the locus where all first-order tests fail, of the loci of local equality for each affine substitution, and of source-null parts. These are explicit hypotheses. The outer-measure argument does not assume measurability of A or of the witness sets.

## Denjoy–Carleman estimate

* [FJStep](FJStep.lean) gives one propagation step of Lemma 8.1 by induction down the derivative orders. The notation w j means h times M(j+1)/M(j).
* [FJTail](FJTail.lean) iterates the steps over any finite interval of indices. `Chain.flat_finite` bounds every normalized derivative, without a summability assumption. `Chain.flat_tail` uses a convergent series.
* [FJDecay](FJDecay.lean) proves `Propagation.decay` directly for a smooth function on an open neighbourhood of [0,L], with pointwise derivative bounds on that segment. It uses M(0) = 1, positivity and nondecreasing quotients, vanishing of every derivative at zero, summability of the tail and the strict inequality in (8.1). The tail begins with M(n)/M(n+1).

## Finite placement and cancellation

* [FJSites](FJSites.lean) and [FJBalance](FJBalance.lean) use units of 1/32. `Sites.placement` selects both phases of Lemma 3.2 before the data vary, for all integer translates and perturbations in the stated budget. It gives clearance of at least 1/64 of a period. It also covers the all-safe choice.
* [FJPulse](FJPulse.lean) proves the width bound of Lemma 4.1 from the prefix inequalities and the later error bound. `Pulses.product_cost` gives the exact dyadic cost factor when one block omits s digits and the other blocks are kept in full.

## Scope

The infinite construction, simultaneous cutoff estimates, graph measure, differential image bounds, o-minimal argument, geometric use of the tail estimate, the two criteria for families and the cardinal characteristics remain paper proofs. This package does not formalize the existence of the Cantor set or either classification from first principles.
