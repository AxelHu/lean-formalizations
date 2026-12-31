# Smooth images of self-affine measures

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
builds the 46 modules in an empty directory. `Routes.lean` audits the
project declarations, checks their transitive dependencies and prints
the public statements and main definitions. The final step replays all
46 proof modules with `leanchecker`. The driver itself is a diagnostic.

All names below are relative to `FlagRecovery.Smooth`.

## Obstruction at one pivot

* `Positions.consecutive` locates a relevant nonpivot followed by a pivot.
  `Positions.sharp_index` checks the opposite numerical inequality for
  a rank witness. The input ranks are integers with unit increments.
* `rank_loss` uses an actual dependent family of columns, a polynomial
  Taylor matrix, a lower bound for an exchanged minor and a compact
  family of open charts with algebraically nondegenerate support.
  `two_anchors`, `all_escape` and `small_value` produce a uniform loss.
* `marked_returns` transfers forward and reverse counts to visits with
  an arbitrary measurable condition. `pivot_null` combines this argument
  with the martingale theorem for posterior probabilities and the
  preceding loss. The inputs include the rank data in `RankWindow`.
* `pivot_from_pairs` replaces both count limits by couplings on possibly
  different probability spaces, single and pair probability estimates
  and a bound on cumulative mismatches. See `Counts.Reference`.

## Prescribing the two local dimensions

* `Schedule.selection` and `Depth.invert` implement alternating blocks
  with unbounded jumps. `Schedule.coded_pair` passes to limits of
  normalized information under upper and lower estimates on mass.
* `PairTest.pair_estimate` uses the first differing level through the
  observation depth and charges the surviving last cell only once.
  `cover_lower_swapped` uses a finite covering budget.
* `Images.prescribed_dimensions` gives both pointwise dimensions of a
  genuine pushforward for almost every random map at almost every
  sampled point. The hypotheses use a generating filtration, the
  budgets in `FiniteCover.Covers` and the source mass and collision
  bounds in `CommonCubes` and `PairTest.Spreads`. For the binary grid
  the scale is log 2. Multiply b, D, r, l and u by log 2 at input.
  The filtration at index j uses the cubes at level j+1.

These are parts of the proofs in Sections 1, 3, 4, 11 and 12.
The Gaussian approximation and estimates, the construction of the
conditional charts from a random matrix system, prediction of the
projected dimension, the geometric covering and collision estimates
for the random smooth perturbations, the extension and gluing of
smooth maps, and the classification as a whole remain on paper.
