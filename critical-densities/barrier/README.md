# First passage and singularity of critical self-affine laws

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
builds the 48 modules in an empty directory. `Routes.lean` audits the
project declarations, checks their transitive dependencies and prints
the public statements and main definitions. The final step replays all
48 proof modules with `leanchecker`. The driver itself is a diagnostic.

Names below are relative to `FlagRecovery.Barrier`. Read the signatures
in `AffineSeries.lean` and `IrreducibleProjection.lean` first.

## What the proof establishes

* `Walk.occupation`, `Walk.visit_interval`, `Walk.green_band` and
  `Walk.survival` give explicit finite-horizon occupation, Green and
  survival bounds in the original time variable. The walk has finitely
  many outgoing edges, a bounded correction to a martingale, bounded
  corrected jumps and a uniform positive second moment over one fixed
  block. The uncorrected height is killed upon reaching or crossing zero.
  Its starting state is included. No topology on the state space is used.
* `Row.singular_affine` starts from a Borel stationarity equation in
  finite-dimensional real space. It assumes positive probabilities on a
  finite alphabet, nonzero determinants, mean zero for log absolute
  determinant minus log probability, and at least one mismatch between
  absolute determinant and probability. There is no compact-support,
  contraction or separation assumption. `Address.singular_series` starts
  instead from a common strict linear norm bound below one, constructs the
  series law under the actual infinite product and derives mutual
  singularity with Haar measure. The translations are arbitrary.
* `Projection.singular` transports the first-passage argument to a
  uniformly tight family obtained from actual observations of the same
  stationary law. It takes two bounded corrections. The projection maps
  intertwine each affine branch with an output branch at the next state.
  `Projection.singular_coding` constructs both corrections from two
  summable bounds and a positive limiting corrected second moment.
* `Projection.singular_by_moments` needs synchronized contraction with
  summable rates, bounded increments that are Lipschitz for the cost, and
  two checks at one base state. These are zero mean drift per letter in
  the limit and unbounded uncentred second moments.
* `Projection.singular_irreducible` replaces the second-moment check by a
  unit-vector representation of the probability-normalized volume
  cocycle, strong irreducibility, dimension above one and a rank-one limit
  of scaled products. `Chain.positive_irreducible` uses approximate
  minimizers of the second correction. Zero variance would give an
  invariant closed set bounded above and away from zero in this
  representation. `Irreducible.no_annulus` rules it out by a rank-one
  limit and avoidance of finite unions of proper subspaces.

## Mathematical boundary

These results cover the finite estimates behind Lemma 5.1 and the
singularity mechanism of *Local densities of critical self-affine
measures*. They do not certify the entire paper. In the proper projection
application one still supplies the Grassmannian realization, including
the intertwining equations, norm representation and its hypotheses,
the contraction estimate, and the identification of the mean drift with
the Lyapunov expression. The Poisson corrections, positive variance,
critical covers and singularity are consequences within the proof.
The sharp heat-kernel asymptotic, geometric estimates, typical-parameter
density limits, peak criteria and later applications are outside the
formalization. Diagnostic output in `Routes.lean` checks 17 dependency
paths. Project constants are restricted to the standard Lean axioms.
