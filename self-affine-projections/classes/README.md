# Density comparisons on measurable grids

Lean 4.29.0. Use the nine package revisions recorded by commit
`718c7450b1c71325da75f55ed386fa8d35541c4d` of `entropy-and-tensors`.
The dependency checkout supplies the pinned packages and their existing
builds. The verifier does not import any local results from that checkout.
Put the matching `lean` and `leanchecker` on PATH and run from this
directory.

```sh
python3 -uB verify.py /path/to/entropy-and-tensors
```

The verifier checks the dependency revisions and scans all sources, then
builds the 40 modules in an empty directory. `Routes.lean` audits the
project declarations, checks their transitive dependencies and prints
the public statements and main definitions. The final step replays all
40 proof modules with `leanchecker`. The driver itself is a diagnostic.

All names below are relative to `FlagRecovery.Density`.

## What the code proves

These are the counting and measure-theoretic steps in *Positive densities
and slices of self-affine sets*, Sections 2, 4 and 7. The statements
apply to general nested finite partitions with common root volume.
The root need not be the whole space. Read `Grid` and `Grid.Valid`
for the exact partition and measure hypotheses. All cells are nonempty,
measurable and of finite positive mass. The conclusions about an event
use the ambient measure of that event, even if it is a proper subset
of every terminal cell that it meets.

* `Growth.charge` and `Cells.Law.budget` prove the pathwise charging
  inequality and its entropy budget for a finite tree. The law is built
  from two systems of weights, with zeros allowed in the event.
  `Cells.Law.local_growth` implements the failure event argument. The
  finite version `Cells.exponential_bound` chooses the constants.
* `Grid.Witness.convert`, `Grid.budget` and `Grid.measured_bound`
  implement the measurable version, using genuine integrals on the cells
  and on their intersections with the event. They construct a finite
  terminal depth that works for all cells at issue. They do not assume
  that the event can be read from the terminal partition.
* `Grid.regular_count` is the form of Proposition 2.4 using the
  criterion (10). Read `Grid.Regular` and `Grid.eligible`. The input
  uses approximating functions with exponential Lipschitz bounds after
  normalization and exponentially decreasing mean error. The local
  distance only needs to satisfy the displayed diameter and oscillation
  inequalities. `Resolution.choose` selects an approximation scale.
  `Grid.sample_estimate` discretizes it. `Grid.project` is a genuine
  cell average. `Grid.contract`, `Grid.error_bound` and
  `Grid.Regular.witness` prove the comparison and construct the tests.
  The terminal depth, the averages, the approximation scales and the
  marks used in the budget are all internal.
* `Layers.inverse_moment` sums the exponential sublevel-set bounds over
  measurable shells. The proof includes a separate almost-everywhere
  strict positivity assertion. It does not rely on the value Lean gives
  a negative power at zero. `Grid.image_moment` gives the resulting
  inverse integral bound from a linear number of tests against each
  low-density event.
* `Grid.two_laws` gives the inverse moment under another law and the
  power comparison of the two measures. The tests need only see the part
  of each event left after an exceptional set of exponentially small
  mass for the second law. The upper power estimate relative to volume
  is an input. `Comparison.power` obtains exponent ab/(a+b) from upper
  exponent a and inverse exponent b. It includes sets of zero mass.

## What remains external

Constructing the grids in Euclidean space, proving that self-affine
densities admit the stated regular tests with the required frequency,
the regularity and dimension inputs, the change of variables, random
matrix estimates, the splicing and conditional limit theorems, and the
Hausdorff dimension argument are paper proofs. The program does not
establish the self-affine statements from their original hypotheses.
The two-law result uses a measurable nonnegative representative g on
the whole ambient space. Its denominator is the actual set integral
of g against the base measure. The power comparison is on measurable
subsets of the designated region F.
