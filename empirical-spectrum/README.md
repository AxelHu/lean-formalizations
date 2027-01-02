# Singular mass in multiplicative orbit averages

The modules named EM are finite or geometric parts of the proof. They do not state the final spectrum or the full Fourier criterion. The four ST modules are unchanged dependencies from *Simultaneous shrinking targets on lines and graphs*. All thirty are included as source. The import order, statement names and axiom checks are in [Routes.lean](Routes.lean).

## What to read

- Sections 4 and 5. [EMLayer](EMLayer.lean) proves the discrete power inequality and selects the prefix. [EMTruncate](EMTruncate.lean) treats a window with a bounded number of active groups. [EMTree](EMTree.lean) counts possible words under disjoint restrictions. [EMDensity](EMDensity.lean) allows arbitrary site dictionaries, with a bound on the number of children from double counting. [EMMarks](EMMarks.lean), [EMSelect](EMSelect.lean), [EMFamilies](EMFamilies.lean) and [EMCombine](EMCombine.lean) choose and encode the disjoint restrictions and prove the combined estimate. In particular the input prefix estimate is charged only once.
- The low digit reader uses [EMReverse](EMReverse.lean), [EMLow](EMLow.lean) and [EMLowTree](EMLowTree.lean). The high digit reader uses [EMForward](EMForward.lean), [EMHigh](EMHigh.lean) and [EMHighTree](EMHighTree.lean). The latter counts integer translates and allows a separate real tail for each possible child. [EMObserve](EMObserve.lean) gives sufficient conditions on actual observations, including offset rounding for the first reader.
- [EMTwo](EMTwo.lean) proves a finite word bound directly from activity and the low digit tests, without a prefix estimate. [EMReverseEstimate](EMReverseEstimate.lean) and [EMForwardEstimate](EMForwardEstimate.lean) prove the two general estimates under a prefix estimate and numerical hypotheses detailed below.
- Section 8. [EMResidue](EMResidue.lean) forces equality of a coordinate in a collision, including for a composite base. [EMCharacters](EMCharacters.lean) and [EMEnergy](EMEnergy.lean) expand a complex second moment over the grid. [EMComplement](EMComplement.lean) proves the resulting estimate under the coordinate slice bounds, and the exceptional point count. Here the phases from the offset can be absorbed into the weights. Sites in the bounded number of boundary slices are removed first, on paper.
- Section 9. [EMGrid](EMGrid.lean) proves local infinite critical Hausdorff measure for countable intersections of limsup sets of **complete** shifted grids, under the stated mesh condition. [STInterval](STInterval.lean), [STGrids](STGrids.lean), [STSelection](STSelection.lean) and [STTransfer](STTransfer.lean) supply the mesh and measure machinery. This is a related lower bound. It does not treat the deletion of exceptional centers required for the joint profiles.
- Sections 11 and 12. [EMBands](EMBands.lean) proves coefficient preservation for a finite dilation convolution and the estimate for changes with disjoint frequency bands. [EMQuad](EMQuad.lean) and [EMRelations](EMRelations.lean) prove the fourth moment count of at most six times the square of the size of the set times its largest level size.

## Normalizations in the two general estimates

The alphabet size is b, L is the number of letters per test (J in the paper), and loadAt is the number of possible prefixes divided by the unrestricted count. The front input bounds that load by B times exp(−γ c) at a score threshold c. Here B is a slack factor, unrelated to the layer width. The local bound M/b^L must be at most exp(−γ w L). For scores in bits one can take γ slightly below log 2 in natural units, absorbing the subexponential losses. The retained power inequality in the hypotheses is strict. In converting to asymptotics take a slightly smaller saving Y. The bound includes the description count and a loss of two blocks at the cut. Arrays of site sets in the forward estimate are indexed by the **end** of the tested block. Labels unused by the active sets can be filled with one admissible multiplier and an empty dictionary.

The assignments of scores from lattice counts, the induction in the rank, asymptotic parameter choices, entropy and ergodic arguments, effective enumeration, profiles and limit passages are paper proofs. The Fourier construction, the smooth transfer argument with deletions, and all conclusions combining these inputs remain paper proofs. No classification of singular invariant measures is assumed.

## Replaying

Use Lean 4.29.0 on the search path, Python 3.10 or newer and an existing Lake checkout with the nine pinned dependencies in [verify.py](verify.py). Its mathlib object cache must already be built. Run from this directory with the checkout path as the only argument.

```sh
python3 -B verify.py /path/to/lake/checkout
```

The verifier checks dependency revisions and tracked files, builds all thirty modules from source in a new temporary directory, and uses only the dependency objects. [Routes.lean](Routes.lean) checks 105 named theorems, audits all local constants with Lean.collectAxioms and prints axiom lists for 30 principal statements. The accepted axioms are propext, Classical.choice and Quot.sound. The observed count of 211 proof constants includes generated declarations. The verifier runs leanchecker on all thirty modules, verifies the source and object hashes across the run, and checks the input tree again. It does not rebuild mathlib or replay the whole of mathlib.
