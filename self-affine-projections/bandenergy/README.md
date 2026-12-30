# Projection bands and a change of source

All declarations in the nine mathematical modules use the namespace
`BandEnergy`. There are four arguments.

* `Interactions` treats a symmetric array of pairs. An identity with a
  nonnegative remainder gives the row bound. The multi-scale version
  has a geometric profile, with a separate formula at coincident rates.
* `FlagCoordinate` gives the exact finite difference of the phase in
  one flag coordinate and its derivative. The variables are real matrices,
  vectors and a scalar parameter. The two nonzero denominators at the
  evaluation points and the nonsingular base matrix are explicit.
* The next five modules give a sufficient criterion for absolute
  continuity. In `SourceAbsoluteContinuity`, start with `Experiment` and
  `source_ac`. On any test in a generating ring the experiment describes
  the observable cells, accessible words and delayed failures. It supplies
  a geometric error, an information interval and a bound for the mass
  of a union. The proof constructs the clipped weights, controls the
  quadratic loss under projection, pays for failures only while they
  are hidden and applies the exact information drop for boundary words.
  The passage from the finite estimate to absolute continuity is included.

* `CommonTarget` and `ComparisonOfLaws` give a stronger conclusion.
  `coupled_events` bounds probability differences uniformly in measurable
  events. At the initial level one pays the probability that the two
  observable cells differ. The subsequent target probabilities and child
  maps are common, but the labels and tests for failures can be different.
  `Budget.cost` gives the two separate error terms. This argument constructs
  its own backward test from a transition rule, then uses Cauchy--Schwarz.
  It does not assume a family of terminal cell tests.

The first two arguments are local inputs to a Fourier proof. The grid
hypotheses of the last two are stated separately. Random matrix estimates,
Fourier decay on flags, the analytic change of coordinates, the choice
of grids for a given stationary process and the ergodic estimates
which produce the finite experiments are separate paper arguments.
The counterexample concerning integrability is also separate.

## Verification

Unpack into a clean directory. Use Lean 4.29.0, its leanchecker and
Python 3.11 or newer.

~~~sh
python3 -B verify.py /path/to/entropy-and-tensors
~~~

Only the built dependencies locked in commit
`718c7450b1c71325da75f55ed386fa8d35541c4d` of that checkout are used.
The driver checks nine pins, builds the nine modules in isolation, runs
the declaration and proof dependency audit and replays the nine objects.
No project-specific binary is needed as input. For the default fresh
build leave `VERIFIED_BAND_BASE` unset. For an incremental check it may
name the directory containing the seven previously replayed objects.
Both their SHA-256 values and those of their sources are then checked,
the declaration and dependency audit still covers all nine modules and
only the last two modules are freshly built and replayed.
