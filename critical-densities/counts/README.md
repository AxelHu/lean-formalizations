# Entropy of an observed histogram

This package verifies the entropy passage for exact finite labels over
a possibly continuous observation space. The namespace is `Histogram`.

The reference measure gives each possible label the same volume v.
The mass of a column is its conditional probability and the spread
density equals that mass divided by v. The result `exact_shift`
identifies the integral entropy with the usual mean discrete entropy
plus log v, including zero mass cells. The theorem `conditional_limit`
allows both spaces to change with n.

The inputs are a probability law on observations, normalized rows of
conditional probabilities, a description of the approximation by fresh
samples (`Refresh`), a moment bound and polynomial reference volume
growth (`Location`), and convergence of the bounded logarithmic tests
with the stated iterated limit. The proof builds a cap at each height,
controls one step on either logarithmic tail, sums the geometric error
and applies Fatou to get integrability and the uniform remainder. It
then removes the clipping and handles the cell volume. The separate
result `Profile.compare` controls a clipped test by the L1 error.

In the paper the logarithmic horizon is half the log sample length,
the cell volume is n to the power -q/2, and replacing about n exp(-2s)
letters gives the approximation at real scale s (use at most half
the sample). For bounded s a single fixed fraction suffices. The
fluctuations of the columns, their geometric resampling estimates,
the Gaussian approximation on bounded tests and the computation of
the iterated limit are paper arguments. The subtraction of the two
limits with a common cell volume is `difference`.

## Verification

Use Lean and leanchecker 4.29.0 and Python 3.11 or newer. Unpack the
archive and run

~~~sh
python3 -B verify.py /path/to/entropy-and-tensors
~~~

Only the built dependencies locked in commit
`718c7450b1c71325da75f55ed386fa8d35541c4d` of the given checkout
are used. The verification checks nine dependency revisions, builds
all four mathematical modules in isolation, audits the declarations
and selected proof dependencies via Routes.lean and replays the objects
using leanchecker. Concordance.md identifies the source units.
