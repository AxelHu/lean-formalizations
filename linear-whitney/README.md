# Linear Whitney extension and complemented ideals of flat functions

This directory builds on Lean 4.29.0. It contains the 15 reused one-dimensional building blocks and 21 new modules. All 36 are included as source. There are no imports of another local project. The main namespaces are `MixedWhitney` and `MixedWhitney.Linear`. [Routes.lean](Routes.lean) checks 392 named results and lists the axioms of each. The independent module audit includes automatically generated proof constants as well.

## Reproduction

With the nine revisions in [verify.py](verify.py) already built in the .lake/packages directory of a Lake project, run this command here.

```sh
python3 -B verify.py /path/to/project
```

The verifier checks the dependency revisions, compiles the local sources in a new temporary tree with warnings as errors, checks all local proof constants, and runs leanchecker on the proof modules. The host project's own objects are excluded from the search path. The allowed axioms are propext, Classical.choice and Quot.sound. Running the full audit can take appreciably longer than compiling the statements.

## Start at the conclusions

* The two separate numerical criteria of Theorem 1.2 **on the real line** are `roumieu_criterion` and `beurling_criterion` in [LWPointCriteria](LWPointCriteria.lean). Each proves equivalence between the numerical test and a single linear operator for all steps, and equivalence with majorization on positive coordinate rays. `R` and `B` in [LWColumnTests](LWColumnTests.lean) allow any positive normalized source. The hypothesis on the target is the structure `Weight` in [WHWeight](WHWeight.lean).
* The two tests of Section 9 are `negative_roumieu` and `negative_beurling` in [LWHalfLine](LWHalfLine.lean). The equivalences include existence of a recovery from the negative half-line, existence of a common family of majorizing exponential outputs, the numerical condition and a whole-line linear operator for all jets. The Roumieu condition here is (R) at P = M. The Beurling condition is (SN). `Recovery.same` requires agreement for any two core inputs coinciding on the **whole negative half-line**. It makes no demand concerning two functions agreeing only to infinite order at zero. The output is a tower of derivatives and only its initial lower bounds and estimates on the unit interval are required. There is no linearity assumption on this recovery.
* The matrix comparison of Section 10 is `Tests.integral_control` and `Tests.coefficient_control` in [LWOscillationProof](LWOscillationProof.lean). The tests contain the column and shifted cosine estimates and the series identity. The construction `Channel.tests` in [LWComparison](LWComparison.lean) proves these inputs for two actual step estimates on realized jets. The function K in Lean uses the convergent sum of the functions β on the individual quotients. Its identification with the integral of the associated function is explained in Section 3.
* The point-level equivalence in Section 11 is `flat_roumieu` and `flat_beurling` in [LWProjection](LWProjection.lean). The matrix parameter is an increasing or decreasing countable family, ordered on the products of the quotients. A `FlatRetraction` is linear on the common space of test functions, has smooth outputs flat at zero, and fixes flat test inputs. Only its estimates on the **right unit interval** are required. `Choice` is the complementary operator and `Response` factors through jets. The formal direction starting with a response uses derivative towers, with an algebraic linear map on sequences and estimates only on attained inputs. The returned linear extension is defined on a subspace large enough for all requested steps.

## Conventions and intermediate proofs

* The quotient `w.u i` is μ at index i + 1. The tail `w.R i` includes its reciprocal. `w.M n` is the product through the nth quotient. `w.level n` is n / R at index n − 1. The base modules [WHPropagation](WHPropagation.lean), [WHBang](WHBang.lean), [WHMonomial](WHMonomial.lean) and [WHDual](WHDual.lean) give propagation, the positive monomial bound and the associated-function estimates. Numbered comments in the reused modules belong to their original development.
* A tower has ambient derivatives at points of the indicated closed interval, including the endpoints. Its bounds and signs are imposed there. [LWOneSided](LWOneSided.lean) and [LWTaylorTest](LWTaylorTest.lean) implement the two readouts used in Section 4. The opposite direction uses the radii, fixed lengths and square-root taper of [LWCutoffData](LWCutoffData.lean), the smooth plateau `Box.make` of [LWBoxes](LWBoxes.lean), and the monomial products of [LWRepresentatives](LWRepresentatives.lean). Lean starts the averages at a continuous trapezoid and passes to the limit via finite differences, proving the same smooth cutoff estimate as the distributional argument.
* A `Step` in [LWPointCriteria](LWPointCriteria.lean) quantifies over all sequences bounded at the specified input scale. It proves membership in the linear domain, smooth realization by actual iterated derivatives at the origin, and a global bound on every derivative. A common linear operator is built by summing the same functions. The membership result can be stronger than needed in the Beurling case.
* [LWContactBounds](LWContactBounds.lean) supplies `cost_by_derivative`, `contact_bound`, `flat_contact` and `flat_product`. These are one-dimensional components of the decay and cancellation estimates in Section 7. They include multiplication at an actual point with a differentiated cutoff.
* The common reserve and optimal test representatives of Section 5 are in [LWCommonTests](LWCommonTests.lean). [LWContinuation](LWContinuation.lean) proves `Exponentials.supply`, the real continuation from Section 8. [LWTailObstruction](LWTailObstruction.lean), [LWEndpointGrowth](LWEndpointGrowth.lean) and [LWDilation](LWDilation.lean) prove the two-scale obstruction, uniform endpoint growth and iteration starting at every prescribed dilation.
* [LWCharges](LWCharges.lean) proves the order and dilation comparisons. [LWOscillationTests](LWOscillationTests.lean) gives the finite difference argument and [LWFrequencySeries](LWFrequencySeries.lean) the input remainder and convergence on each compact input interval. [LWWholeLine](LWWholeLine.lean) reflects exact columns, localizes them with a common cutoff and recovers a whole-line operator.

## Scope

The following passages are mathematical arguments in the article. They are not consequences claimed as machine-checked by this package.

* The topological passages to and from the step estimates, the two changes of type in Corollary 5.1, and the general numerical envelope test of Section 6.
* The full construction on multidimensional closed sets, including polarization, comparison of two anchors, construction of the common partition, gluing and differentiability on the set.
* The reduction from an arbitrary closed set to the negative half-line by an exterior ball and analytic composition. In particular the package does not prove Theorem 1.1 for general closed sets.
* The identification with condition (P), the local analytic hypersurface corollary, the counterexamples, maximality statements, the countable reduction in Corollary 9.2 and the weight-function applications. The statements attributed to other authors are literature comparisons.
