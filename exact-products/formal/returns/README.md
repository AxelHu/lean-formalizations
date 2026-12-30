# Singular returns for affine contractions

This is a proof supplement to *Exact products, dimension and recovery
for real flags and self-affine measures*. Start with `ReturnPlane/Dimension.lean`
in `CutOverlaps.History.Junction.ReturnPlane`.

## What the statements take as input

* `AffineReturn.dimension` uses the original finite iid alphabet,
  positive probabilities and a stationary probability on a finite-dimensional
  real inner product space. Its support must span the working affine space.
  Each affine map has a common Lipschitz bound strictly below one.
  No product is constant, and some nonempty product has linear rank one.
  These last two tests mean that the minimum rank is one.
* The entropy is the integral of the negative natural log of the probability
  of the entire realized product, grouping equal maps. It is evaluated
  at every positive length in the original letters. The contraction rate
  is the almost sure asymptotic negative natural logarithm of the operator
  norm of the linear part, divided by the original length.
  The theorem proves the entropy limit and the alternatives of a positive
  finite rate with dimension min(1, entropy rate / contraction rate),
  or infinite rate with dimension zero. `Ball.Hausdorff` includes the local
  limit, both Hausdorff dimensions of the measure and a full set of the
  stated dimension.
* `AffineReturn.minimal_one` in `Words` instead uses the loss averaged
  at returns. A pair of points separated by the marked word gives the
  ratio of distances used in the loss. The return law is constructed.
  Neither a return process nor a countable similarity model is an input.
* `minimal_zero` in `Words` allows measurable maps of a separable metric
  space with a positive constant word. It gives finite entropy of the
  stationary point, zero entropy rate of the maps and dimension zero.
  It assumes the given stationary probability and finite alphabet.
* `Blocks.clock` in `Clock` is the uniform reference, finite block
  alphabet version of the nonasymptotic bound in bits. The ambient
  actions are maps of sets. Only the return actions must be bijective.
* `terminal` in `Collapse` applies to an unbounded observation of a
  stationary ergodic process. It allows expansion with integrable
  negative part of the loss, at infinite positive mean loss.
  Its scale inequality is almost sure on pairs, not everywhere.

Restricting a family to the affine span, verifying the algebraic
hypotheses in examples, the countably infinite version of the finite
scale bound, higher-rank dimension and regularity, reading flags, and
identifying tail fields are outside these nine modules. The statement
does not assert formalization of the entire chapter or paper.

## Reading the proof

1. `Renewal` sums the stationary equation up to a mark, identifies
   the law of the return code and transfers exact dimension by two
   ball inequalities. The included `CountableLine.zip` supplies the
   countable line theorem.
2. `Names` builds the two products on one finite sample space.
   `Waiting` controls lengths and the geometric edges. `Clock`
   bounds the entropy difference with three auxiliary strings and
   proves subadditivity, scaling and the equality-of-maps rate.
3. `Collapse` treats infinite mean losses. `RankOne` obtains the
   similarity action from the affine image and rules out a fixed point.
   `Words` passes from a single marked block to any nonempty word.
4. `Time` lifts equality of consistent finite prefix laws to path
   estimates at all integer times. `Dimension` proves both operator
   norm bounds, then combines the entropy, dimension and rate statements.

## Reproduction

Use Lean 4.29.0 and Python 3.10 or later. Supply a built copy of the
27 December ExactOverlaps directory with the original nine pinned
dependencies available under `.lake/packages`. Its `SHA256SUMS` has
digest `b707c2e960a412bf9cf4b92b69f2fd3a93a5166448ffa485d48531cc4d33e8fd`.
Use the same base as for the line supplement. From this directory run

```sh
python3 -B verify.py /path/to/ExactOverlaps
```

This regenerates and checks the 46-module line supplement, then
builds the nine return modules in the same clean staging directory,
checks the axiom and proof routes of each supplement, and invokes the
kernel checker. The earlier ExactOverlaps library has to be built
beforehand. No edits to it are needed.
