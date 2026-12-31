# Inverse ranks from the two-price formula

This source bundle is self-contained apart from the Lean distribution and its
locked library dependencies. It covers selected inverse results in Chapters
8–10 of *Points, flags and analytic observations*. Start with
`GridRecovery.lean` for the no-prior theorem, `GapArithmetic.lean` for all
threshold values, `ExtremalCut.lean` for the worst fixed-spectrum loss, and
`SharpProbes.lean` for full recovery, restrictions and analytic examples.
The file `Concordance.md` locates the original development units.

## Verification

With Lean and leanchecker 4.29.0 on PATH and Python 3.11 or later, unpack
into a clean directory and run

~~~sh
python3 -B verify.py /path/to/entropy-and-tensors
~~~

The driver takes the mathlib lock from commit
`718c7450b1c71325da75f55ed386fa8d35541c4d`. It uses the nine pinned
checkouts and their built library paths. No theorem from the parent
project is imported. The default invocation rebuilds and kernel-replays
every proof module in a temporary directory. Three optional additional
arguments point, in order, to the previously verified objects for
SharpProbes, OneCut and GapProfile. This mode verifies their source and
object digests individually. It builds and replays only the remaining
modules. Both modes run Routes on the complete proof environment.
The variable `LOCAL_VERIFIED_OUTPUT` may be set in the environment to an
empty existing directory for exporting checked objects and a manifest.

## Boundary

The input is the infimum over two nonnegative ordered prices and all
nonnegative budgets. The witnesses are actual maps on the entire
unitriangular cell. The sharp threshold for a specified nonempty cut
assumes knowledge of smaller accessible ranks in general.
`PriceGrid.no_prior` removes this assumption when no selected interval
crosses the point prefix. The spectrum in that statement may depend on the
cut and the noise bound. Fixed spectra are treated separately. Neither
the passage from stationary measures to the infimum, the realization by
rational systems, the query count, nor the asymptotic count of distinct
thresholds is claimed here. The local source scan is supplementary to
kernel replay and the full declaration audit.
