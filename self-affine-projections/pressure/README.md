# Renewal and conditioning for exponential word weights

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
builds the 58 modules in an empty directory. `Routes.lean` audits the
project declarations, checks their transitive dependencies and prints
the public statements and main definitions. The final step replays all
58 proof modules with `leanchecker`. The driver itself is a diagnostic.

Names below are relative to `FlagRecovery.Pressure`. Start with
`RenewalTheorem.lean` and the definitions `Scan.Increments` in
`OrdinaryIncrements.lean` and `Scan.Comparison` in
`ExponentialObservation.lean`.

## Scope of the theorem

Take a law on a finite alphabet, a default letter and constants
0 < r < 1, α > 0. The field is complex at the top level. The main
result `Scan.renewal` first chooses positive κ, η, ε. For any scale
0 ≤ x ≤ ε, take a sequence f of complex exponents on finite words.
Its zero-letter value must vanish. All values have modulus at most x.
The mean modulus of the change between f on b+1 letters and f on the
last b of those letters must be at most 2 x r^(3(b+1)). In particular
this includes complex linear combinations of the paper's bounded
increments satisfying its exponential memory condition, with x
proportional to the size of the parameter.

The theorem produces a **single nonzero** z of modulus ≤ exp(η/2).
In this file z denotes the reciprocal of the growth factor. The paper
uses z for the argument of the generating family. The normalized expected piece
coefficients sum to one. The same z works for all subsequent sample
lengths, choices of end factors, target spaces and admissible observations.

For lengths j = n and n+1, n ≥ 8, work on 2(n+1) iid letters. The
quantity being tested is z^j times the product of the exponential
weights of the consecutive initial words, times two end factors. One
factor uses the first l letters. The other uses positions [j−l,j+l)
with zero-based indexing and shifts one place between the two
lengths. Take l ≤ κ n. Their moduli are bounded by D ≤ A exp(η n)
for a common A ≥ 1. Smaller windows are allowed.

The observation T is an additive map to a seminormed commutative group
with norm bounded by the input L¹ norm. Write E_m for resampling all
coordinates from m onwards, with m = floor(n/2). On a complex multiple
of a cylinder indicator fixing at most 3l + floor(κ n) letters, require
the norm of T−T E_m to be bounded by the modulus of the coefficient
times δ ≤ A exp(−α n). This is the geometric input from Section 2.
The coordinate maps `Scan.symbols` count the first j sites backwards
and preserve the remaining sites. Out-of-sample sites are constants.
A mask there is zero or redundant. The conclusion bounds the norm
of the difference of the two observations by
2 `Scan.constant`(`Scan.amp`(A,η),η) exp(−η n).

## Proof guide

* `Scan.from_right` uses a scan with integer depth. `Scan.from_left`
  and `Scan.at_cut` follow from a finite matrix inverse over an
  arbitrary commutative ring. `Scan.agree_piece` shows independence
  of the auxiliary cutoff when the piece fits.
* `Scan.active_piece`, `Scan.tail_mean` and `Scan.retained_test` use
  disjoint windows and an exponential charge on each newly marked
  position. `Windows.select` proves the one-third selection bound.
  `Sample.product_independent` proves independence by swapping
  coordinates in two samples. `Sample.string_expansion` is an actual
  indicator expansion on the marked coordinates.
* `Scan.conditional_renewal` takes a bound on terminal expectations
  and a cylinder test bound. `Scan.cond_distance` compares both
  lengths with a common expression by conditioning at the cut.
  `Sample.separate` proves the conditional factorization.
* `Series.normalize` constructs the scalar root on a closed disk
  by contraction. `Series.difference` sums by parts in the renewal
  equation. The forcing term in `Scan.force_identity` is a sum of
  covariances. `Scan.cov_zero` removes disjoint terms.
  `Scan.terminal_comparison` derives the terminal estimate on a
  finite sample. The common comparison value is its full-length
  mean. No terminal limit is assumed in `Scan.normalized_renewal`.
* `Scan.increment_family` derives stationarity and all local window
  hypotheses from the word functions by computing actual product
  marginals. `Scan.exponentiate` handles the complex exponential.
  `Scan.choose_room`, `Scan.rates_small` and `Scan.radius_pos` give
  positive margins before `Scan.renewal` quantifies over exponents.
  `Routes.lean` checks 19 dependency paths, including required and
  forbidden dependencies at intermediate results.

## Boundary with the paper

The proof covers the finite conditional comparison of Sections 3–4
of *Pressure and statistics on self-affine slices* and supplies an
alternative construction of the scalar normalization. It does not
derive the geometric cylinder tests, the holomorphic dependence of
the normalization or coefficients on an external parameter, the
passage to almost-everywhere convergence of densities, the random
matrix estimates, the pressure and dimension conclusions, or the
later sections of the paper. No project theorem is postulated.
