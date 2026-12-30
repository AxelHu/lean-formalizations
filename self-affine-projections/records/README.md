# Proofs for projections, changing weights and critical fluctuations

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
builds the 34 modules in an empty directory. `Routes.lean` audits the
project declarations, checks their transitive dependencies and prints
the public statements and main definitions. The final step replays all
34 proof modules with `leanchecker`. The driver itself is a diagnostic.

All names below are relative to `FlagRecovery.Records`.

## Absolute continuity of self-affine projections

* `Predict.cell_moment` combines conditional expectations for a finite
  family of positive tests, a bound on the winning stake and a moment
  estimate. Calibration and the off-exceptional lower score are inputs.
* `Band.total` bounds the integral of the squared norm of a sum.
  It expands the complex energy, removes distant pairs, freezes the
  phases, and sums the resulting near and far interactions by their
  original and retained masses. Bounds for distant pairs, displacements,
  energy within a piece and the integral of the oscillating phase are
  hypotheses. In particular the flag Fourier theorem is external.
* `Posterior.upper`, `Posterior.lower` and `Posterior.thin_cells`
  handle probability tables and the comparison of conditional ball
  masses. The analytic density and the estimate on singular axes have
  to be provided separately.
* `Example.dimension_gap` and `Example.energy_ratio` check the
  inequalities used for the two-symbol example. The dimension theorem
  and the verification of its geometric hypotheses are in the paper.

## Absolute continuity of analytic images of self-affine measures

* `Response.Levels.moment_increment` assembles a complex weighted
  increment for exponents between one and two from real kernels with
  a common-prefix pair estimate. The proof uses the actual integrals
  and the grouping of the prefix tree. `Response.Levels.decay_cost`
  checks the last absorption of the moment cost. Geometric
  transversality, the exponential prefix-moment hypotheses and
  summability in the infinite construction are external.

## Critical fluctuations

* `Ball.Window.discrete` and `Ball.Crossing.discrete` give the
  two discrete maximum comparisons from the costs and oscillation
  bounds. The latter uses a fractional coefficient. The route check
  excludes the integer window theorem from this second argument.
* `Tilt.transition` and `Tilt.to_endpoint` check the stability and
  endpoint estimates with drift. The probabilistic path
  approximations and the limiting Brownian motion are external.
* `Fibre.transfer` transfers the exceptional set and the two proxy
  balls between two probability vectors. The positive kernel
  approximation, its error and the geometric sandwich are inputs.
  In particular the word likelihood and the log-normalization error
  are derived here.

The modules prove these components. They do not formalize the full
manuscripts, their external results, or any priority claim.
