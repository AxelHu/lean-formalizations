# Proof guide for Pairwise filtrations and Schur-positive cumulants from collisions of eigenvalues

The diagram proof goes from the actual shifted LLT enumerators to
equalities of integer polynomials and finite positive Schur expansions.
It does not use a cohomological assumption. The proof for general affine
slices has explicit geometric inputs. These two routes need not identify
their copies of a repeated irreducible.

The names below omit `CommutingLifts.Collisions.` unless a different
namespace is specified. [CheckCollisions.lean](CheckCollisions.lean.txt)
prints the types and selected axiom dependencies. To inspect all
arguments, including section variables, use its output. The standalone
package uses Lean and mathlib 4.37.1.

## What is being compared

* A `Labelled I` carries its own types of boxes, columns and ordered
  diagrams. Its labelling by I is a bijection. The labelling need not be
  order preserving. Its fields include a surjection onto the diagrams
  and shifts between zero and the canonical pair minima. The underlying
  `CommutingLifts.Cumulants.Grid` uses French coordinates, nonempty
  interval columns, the skew boundary and gap conditions, and an order
  on boxes by content with the column order breaking ties. The
  formalization starts with these coordinate data.
* `A.base.llt (A.active p) m` is the restricted filling sum of §1.1.
  Letters lie in `Fin m`. A pair only contributes at equal content
  in increasing diagram order or at adjacent content in the opposite
  order, and a strict decrease is required. Each pair is shifted
  separately. `A.setting c` uses labels to assign colours. There are
  s+1 available colours in `Clr s` and the denominator is (q−1)^s.
  Colourings can merge labels or leave colours unused. The normalized
  object is `(A.setting c).cumulant m` of the companion development.
* `Cumulative.Positive d r F` exhibits an expansion of F as (q−1)^r
  times a Schur sum with coefficients in ℕ[q], and records the same
  factor in every bialternant coefficient. `Cumulative.Difference d r F G`
  does this for F−G. All identities hold also at m=0, with partitions
  padded by zeros and at most m nonzero parts. Positivity concerns
  polynomial coefficients, without specializing q to a real value.
* A is the later, smaller filtration in `A.Order B`. The comparison gives
  (A−B)/(q−1) for ordinary functions and A−B for normalized cumulants.
  For the latter the reverse order is required on every pair in one
  colour. Changes on different inter-colour pairs need no forest
  hypothesis for this single comparison.

## §§6 and 9.3. From local data to a finite computation

1. `CumulantsImage` and `CumulantsImageMaps` from the companion proof
   give normalized images on all word rows, including illegal rows, and
   the actual maps between them. `Bridge.intersection` uses a common
   triangular minor, adjugates and the relatively prime pair
   determinants. No evaluation on colours is used here.
2. `Bridge.pair_image` centres the variables blockwise at chosen boxes,
   consistently through column alternation and both divisions. The
   substitution itself can be singular. The determinant of the relative
   basis change is a unit. `Bridge.flag_test`, `Bridge.flag_at` and
   `Bridge.coefficients` identify the levels intrinsically and give the
   coefficient criterion. The difference variable has the opposite
   sign to Δ in the paper. This only changes units.
3. `Split.tensor_image`, `Split.singles` and `Split.section_iff` give
   the product and slice tests. `Split.reconstruction` imposes the
   single-piece test on each ordinary coefficient and each retained
   pair test on each difference coefficient. Every word on the
   complement is fixed in turn. This includes repeated letters.
   Injective colours at this step keep all diagram variables distinct.
   `Motion.separate` and `Motion.spread` supply those labels and the
   correct pullback of any colour partition.
4. `Solver.Data` takes single-piece subspaces and the actual embedded
   local pair levels. The grid is used for slicing by the assignment
   of positions to pieces. `Solver.ArrayAt` uses one scalar per word
   and monomial of the prescribed degree. `Solver.Tests` uses just
   those finitely many monomials, in ordinary and difference coordinates.
   `Solver.meets` proves equivalence to membership in the full image.
   `Solver.output_eq` identifies the span of evaluations in degrees
   through j. `Solver.permRows_eq` recovers the regular model by taking
   the rows with each letter once. Its invariance is proved in
   `Solver.invariant`.
5. `Regular.young_rank` uses the two averaging identities for Young
   subgroups. `Regular.schur`, `Regular.value_one` and
   `Split.local_score` give the cumulative and ungraded scores of
   actual polynomials. `Regular.all_iff` tests every inventory on
   regular rows. The Schur convention is extraction at λ+δ after
   multiplication by the descending Vandermonde. Equality with the
   conventional power-sum Frobenius characteristic uses the classical
   Young fixed-space formula in the text.
6. `Solver.increment_eq` takes successive differences of those scores.
   `Solver.stop` counts possible retained attacks minus shifts.
   `Solver.stop_le` permits the coarser sum of products of piece sizes,
   so positions are unnecessary for the stopping bound.
   `Solver.rebuild_eq` and `Solver.from_sizes` recover the block
   polynomial. `Solver.subtuple` takes any selection and uses rational
   parameters. `Solver.product` and `Solver.connected_iff` recover
   every coloured product and characterize the unique normalized
   cumulant over ℤ[q] using the same spaces and evaluation point.
   This is an identity for finite linear systems. It does not assert
   a complexity bound or provide optimized numerical elimination.

## §§1, 6 and 8. From numbers or from placed spaces

* `Types.classify`, `Types.extend_iso` and `Types.contains` use the
  companion alternating virtual tests of norm one, splittings in
  characteristic zero and cancellation. `Motion.realize` realizes
  intertwiners as linear combinations of relabellings. The one-piece
  maps are assembled once. Contraction against fixed outside data
  gives a local intertwiner which need not be an isomorphism.
  `Motion.carry_pair` uses multiplicity freeness on the receiving
  side. This proves simultaneous inclusions without choosing
  unrelated isomorphisms for different pairs.
* `Labelled.SameSingles` matches single polynomials,
  `Labelled.SamePairs` matches pair polynomials and `Labelled.Simple`
  tests ungraded pair multiplicities at q=1. `Motion.simple_power`
  gives zero or a single power for a type. `Labelled.reconstruct`,
  `Labelled.comparison` and `Labelled.cumulant` are the numerical
  theorems on actual labelled inputs. No identifications of spaces or
  arrows are hypotheses of those theorems.
* `Alphabet.detect` shows that the number of boxes on one side
  suffices to test polynomial equality. Nonvanishing at that size
  forces equal sizes, and specialization plus symmetry and the degree
  bound recover every alphabet. `Labelled.test_singles`,
  `Labelled.test_pairs`, `Labelled.test_simple`,
  `Labelled.test_order` and `Forest.test_changes` give finite tests.
  In the degree test an absent type has zero coefficient on both sides.
* With no multiplicity bound, `Labelled.Placement` identifies each
  separated representation equivariantly with one common module on
  a common set of steps. Its `level` is the preimage of the actual
  induced filtration. `complete` extends the
  identification to the ambient permutation rows. `compare` and
  `recover` use only pairs internal to the partition. `subtuple`
  and `reconstruct` use placements of the selected tuples themselves.
  `coefficient` and `cumulant` additionally require equality inside
  each colour. A full placement need not factor over individual
  labels and need not restrict to a placement of an arbitrary subset.

## §§7–8. Connected quotients and forest differences

* Matrix identities are proved in the original variables before
  substitution. `Motion.spread_step` and the colour comparisons act
  on the companion partition complexes. At maximal chain length
  only the discrete initial partition occurs. An isomorphism there
  suffices for the graded surjection on the top quotient.
  `Motion.score_cumulant` compares its score with the normalized
  polynomial degree by degree.
* `Forest.independent_iff` counts the isolated colours too.
  `Forest.exposed` finds a direction giving an isomorphism for each
  relevant chain, possibly a different direction for another chain.
  `Staircase.Ladder.exact` uses the last rows of the double complex.
  `Staircase.Action.score` computes the alternating multiplicity
  from the joint kernel. `Forest.compress` merges colours across
  components to get a tree. `Forest.Board.ordinary_kernel` chooses one
  such coarsening for all alphabets and degrees.
* `Forest.pair_powers` and `Forest.rectangles` require a realized
  tuple at every vertex. A map undoes a change. In `Forest.Changes`
  the reference `initial` has all changes present. Only that vertex
  needs the ungraded simplicity test. In the placed version use
  `Forest.Placed.path`, `locality`, `mixed` and `connected_kernel`.
  The ordinary mixed difference has the factor (q−1)^t for t edges.
  The mixed difference of already normalized cumulants has no
  additional denominator. The hypotheses require actual
  intermediate vertices. No realizability criterion is asserted.

## Examples and special cases

* Appendix A. `Rect.schur_branch` uses elimination in an alternant.
  Semistandard fillings are read as chains of horizontal strips.
  `Rect.multiplicity_formula` and `Rect.rectangles` prove the
  rectangle input directly. `Rect.realize` and `Rect.translate`
  connect actual coordinates to it. Use `Labelled.rectangles` for
  arbitrary matching, or `Motion.rectangular_reconstruction`,
  `Motion.rectangular_comparison` and `Motion.rectangular_cumulant`
  with a common ordered index type. One rectangular side suffices.
* §11.1. `Rows.Pair.two_rows` computes q^min(M,j) using two letters
  and lifts the calculation to any alphabet. `Rows.Pair.concrete`,
  `Rows.Pair.layers` and `Rows.criterion` recover the span of the
  inclusion indicators on the smaller row, also at equal lengths
  or M=0. `Rows.graph`, `comparison`, `cumulant` and `forest` take
  lengths and overlap weights of realized rows.
* §11.2. `Four.Skew.multiplicity` gives multiplicity two in type (2,1).
  `Four.Skew.counterexample` has the same data on all proper
  subtuples but a difference of s₂₂ in the normalized answer.
  `Four.Merged.counterexample` has agreement on proper colour
  sets with a difference of s₃₁ + q s₂₁₁. Grouping pieces by
  colour is a different test from taking all proper subtuples.
* §11.3. `Four.Cycle.realizes_changes` supplies the eight vertices of
  the triangle. `Four.Cycle.alternating`, `mixed` and `counterexample`
  compute both differences, disprove divisibility by (q−1)³ for
  m≥2 and disprove positivity of the cumulant difference for m≥3.
  This is a counterexample to dropping the forest condition in
  general. It does not classify all cyclic changes.
* §10. `TwoOrders.four_positions` directly proves
  s₄ + 3q s₃₁ + q²(s₂₂ + 2s₂₁₁) for the single piece with d=3,
  e=2 and columns (0,1),(4,3). Neither topology nor external
  geometric hypotheses enter this calculation.

## Independent geometric route

**Concrete linear algebra.** In §§2–5, `Slice.Spectra.product` and
`Slice.Model.punctured`, `constant`, `equivariant` supply the
pointwise spectral elimination and recovery and its behaviour on
stable subspaces. `Slice.Echelon.index`, `cellEquiv`, `expand`,
`section_zero`, `cell_scaled`, `division`, `compose` and `shift`
handle partial-flag coordinates, refinements, the factors and the
degrees. These calculations are at the level of points and matrices.
Regularity as maps of varieties and their uses in cohomology are
paper arguments. In §§9–10, `Slice.Diagram.preserve`, `admitted_iff`,
`normalized` and `Slice.Profile.invariant`, `read_iff`, `ties`, `degree`
check the affine equations and word statistics. No coprimality
condition on d,e is required in §10.

**Starting data for cohomology.** Inspect `Geometric.Slices.Topology`,
`Geometric.Slices.Springer`, `Geometric.Input`, `Geometric.Stage` and
`Geometric.Shuffle.Chart` in the printed types and their source files.
The topology supplies filtered cubes with the cell short exact
sequences, face maps, closed restriction maps and the general-fibre
Thom squares. The additional data supply grading, an action on the
separated model preserving the pair images, and homogeneous comparisons
with partial flags satisfying the two Young averaging identities.
They do not supply positivity or the desired global comparisons.
The construction of these data uses geometry on paper, including
compact supports, proper-support base change, the projection formula,
the small-map theorem, the Springer action and stable equivariant
approximations. These are hypotheses in the corresponding Lean
implications. None enters the diagram argument above.

**Deductions.** `Cellular.origin_range`, `Cellular.Diagram.filtered`
and `align_proposed` construct the triangular bases from the actual
lifts and compare other normalized choices. `Geometric.Input.changing`,
`fromLifts` and `fromLifts_coords` carry this through Euler division.
`Geometric.Input.reconstruct` and `exact` are the algebraic intersection
and exactness steps. The affine construction checks the permitted
words, the constant offset per piece, the product on every block,
and the signed partition numerator. `Geometric.Slices.Springer.positivity`
and `realization` give the normalized answer and its graded
representation. `Slice.Diagram.geometric` and
`Slice.Profile.Selection.positive` retain the cohomological data.

**Weighted shifts.** `Geometric.Input.Degrees.capacity_test`,
`coefficients`, `intrinsic` and `constant_test` use homogeneous
coordinates adapted to a pair. At the point with difference one,
the least column degree minus row degree among nonzero entries
detects the common power. `Geometric.Slices.Springer.localized`
requires centring with the difference fixed and projection to each
outside internal degree. The paper derives these from the torus
and product descriptions. `exact_minimum` assumes feasibility and
constant internal degrees on the two endpoints. The other pieces can
have varying degrees. `constant_pairs` also permits the zero shift
elsewhere. A `Stage` carries the validity of its chosen shifts and a
common system of graded separated coordinates.

**Comparisons.** `Geometric.Stage.Increase` uses actual level
inclusions. `Stage.Components.compare` propagates the tests on
unshifted pair images, with the correct offset on each spectator
slice. `Stage.Matching.every` uses feasibility of the first tuple
to cancel omitted factors in sufficiently large alphabets.
`Stage.layer_score` and `separated_score` give the individual graded
characters. In `Geometric.Shuffle`, a common `Patterns` indexes
shuffles. Each `Chart` supplies only that tuple's labelled product
bases and action, single and pair realizations and the unshifted
slice membership test `Bases.productImage`. This is where the
geometric Künneth and induced-action identifications enter.
`Atoms.identification` and `Chart.blocks` derive the identifications
between tuples. Use `Chart.compare`, `cumulant`, `reconstruct`,
`Shuffle.subtuple` and `CubeData.mixed`. The selected-subtuple
comparison uses the corresponding retained charts. The reference
for `CubeData` is the unchanged vertex `Cube.final`. Compatibility
of squares follows from composition through that reference.
`Atoms.test_singles`, `Bases.test_pairs`, `Stage.test_simple` and
`Stage.test_order` give the finite numerical reductions also here.
