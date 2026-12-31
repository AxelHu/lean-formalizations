# The variance left after counting letters

All declarations are in the namespace `PermutationGap`. Natural
logarithms are used throughout. The matrices before a common scaling
are entered in full in `letter`. The products have the first letter on
the left. The two main estimates are independent.

* `certified` encloses p(1-p) Var(g) strictly between 1.817 and 1.820
  times 10^(-22) throughout the closed interval from 0.20764864052 to
  0.20764864061. The row law is any stationary probability for one
  step of the explicit row recursion on the narrow cone. The column
  law in g may be ANY probability on the indicated box. The theorem
  uses neither convergence in distribution nor a limit of the input
  moments. The proof of `dispersion_finite` compares the true integral
  variance with finite geometric sums using the uniform coupling of
  rows, a single stationarity equation and a binary variance identity.
  `GeometricResponse` sums both squared responses, including the
  polynomial correction, and makes rational comparisons.
* `mixed_interval` bounds the mixed difference of the log first
  matrix entry for all binary prefixes, middle words and suffixes.
  The initial first difference on a zero word is position-independent
  by `empty_response`. The common scalar cancels. These claims use
  actual word products, with no law or asymptotic assumptions.
  `SliceConstants` converts the units, computes the infinite sums,
  controls the population factor and certifies the final numerical
  implication `finite_interval` from the comparison inequalities.
  The letters A in that implication represent squared norms divided
  by n, before the population correction. The variable v is the
  scaled variance divided by n, h is 1/n and x is m/n.

The identification of the stationary integrand with the increment
of the corrected walk, determination of the critical bias, the
probabilistic local limit theorem and the uniform-slice comparison
for the finite variance are outside this package. In particular
`finite_interval` has explicit hypotheses. The earlier source package
for the critical example contains a separate proof of the bias bounds.

## Verification

Use Lean and leanchecker 4.29.0 and Python 3.11 or newer. Unpack the
archive and run

~~~sh
python3 -B verify.py /path/to/entropy-and-tensors
~~~

Only the built dependencies locked in commit
`718c7450b1c71325da75f55ed386fa8d35541c4d` of the given checkout
are used. The verification checks nine dependency revisions, builds
all five mathematical modules in isolation, audits the declarations
and selected proof dependencies via Routes.lean and replays the objects
using leanchecker. Concordance.md identifies the source units.
