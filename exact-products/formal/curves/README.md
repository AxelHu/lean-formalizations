# Quadratic displacements and sparse lists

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
builds the 28 modules in an empty directory. `Routes.lean` audits the
project declarations, checks their transitive dependencies and prints
the public statements and main definitions. The final step replays all
28 proof modules with `leanchecker`. The driver itself is a diagnostic.

All names below are relative to `FlagRecovery.Curve`.

* `curve_hits` and `radial_hits` give the one-rectangle cubic bound.
* `Charge.square`, `sharp_hits` and `boxes` use short chords and dyadic
  annuli. The first takes an abstract mass condition. The others take
  geometric data. `curve_hit` gives a sufficient condition for a power
  saving with a countable collection of charts.
* `Grid.sharp_grid` gives upper and lower estimates on the same finite
  square grid. `Grid.optimal_rate` gives the square-root logarithmic
  rate. `Grid.no_uniform_square` rules out every uniform bound without
  the logarithm. `Grid.optimal_log_clock` treats the base-two exponential
  parametrization on the interval from minus one to one.

The upper bound for the finite model only uses the second-coordinate
separation. The lower construction satisfies both coordinate separations.
`Grid.duration` and `Grid.logDuration` are sums. Divide by the number
of sites to obtain durations averaged against the uniform probability.

The formalization covers the quadratic estimates, their explicit
counterexamples, and the chart summation. It makes no claim to formalize
the surrounding random matrix arguments, the comparison with the
literature or the higher-degree Fourier argument.
