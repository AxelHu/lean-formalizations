# What survives a finite observation at criticality?

This archive is a collection of independent formal arguments for the
chapters on the minimum and the observed score. It uses Lean 4.29.0.
The following names are in the namespace `CriticalReadout`.

* `Channel.prefix_limit` takes bounds on the masses on each side of
  a cut, except on a set of small probability. It proves convergence
  of the success probability of an optimal decoder. The event probability
  is an input. `Envelope.prefix_cost` controls log loss separately.
* `word_information` differentiates a product of row tilts and the
  mixture over each observed cell. `Channel.directional_limit` derives
  a Fisher information limit for finite channels from convergence tests,
  including a signed error, a posterior pair estimate and moment inputs.
  The term called extra admits a score from a longer horizon.
  `RayleighMoments` proves the two moments by layer cake and a Gaussian
  integral. The noise need only satisfy the displayed mixed moments.
* `strict_letter` excludes equality in the letter correlation bound
  for a lifted cocycle. `GeometricInput` includes the projective
  obstruction from the barrier proof, in its original namespace
  `FlagRecovery.Barrier.Irreducible`. The assumptions include a rank
  one limit, strong irreducibility, full support and a bounded lift.
* In `Shape`, the definition `value` integrates a density over a fixed
  interval. `classical_formula` recovers the usual expression away
  from zero, and `first` and `curvature` differentiate through the origin.

The spatial and probabilistic work producing these inputs is in the
paper. This includes the Poisson correction, invariance principles,
barrier asymptotics, passage to actual observations and the derivation
of the Brownian experiment. No convergence of the spatial models is
assumed to follow merely from the finite results.

## Verification

Unpack into a clean directory and run with Lean 4.29.0, its leanchecker
and Python 3.11 or newer.

~~~sh
python3 -B verify.py /path/to/entropy-and-tensors
~~~

Only the built dependencies locked in commit
`718c7450b1c71325da75f55ed386fa8d35541c4d` of that checkout are used.
The driver checks nine pins, builds the eight mathematical modules
from source in isolation, audits the declarations and selected proof
dependencies via Routes.lean and replays the objects with leanchecker.
No project-specific binary is an input. Concordance.md identifies the
source units.
