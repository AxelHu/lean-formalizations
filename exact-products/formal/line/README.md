# Countable similarities on a real line

This package accompanies the theorem on countably many similarities
in *Exact products, dimension and recovery for real flags and
self-affine measures*. It uses Lean 4.29.0. It is a separate extension
of the 27 December 2026 ExactOverlaps sources, including the original
MIT notice. In particular it does not change either edition of the
earlier monograph.

## Entry points

Use the namespace `CutOverlaps.History.Junction`. Open
`CountableLine/Maps.lean` first.

* `UniformMaps.line` starts with a two-sided stationary ergodic law
  dominated by the independent past-future splice. The common events of
  the two sides are trivial. Every letter has positive probability,
  the alphabet is countable and the letter has finite entropy.
* `UniformMaps.iid_line` constructs that law from a single probability
  distribution. Here the finite entropy hypothesis is integrability of
  the information of the sampled letter. The moment is integrability
  of the negative logarithm of the contraction.
* Both statements take the translations, orthogonal parts and positive
  ratios as `SimInput`. We assume a uniform ratio bound below one, a
  bounded set of translations, ambient real dimension one and no
  common fixed point. `mapEntropy` integrates the negative log of
  the probability of obtaining exactly the realized affine map.
  It counts words yielding the same map together. The conclusion
  includes existence of the rate and `Ball.Hausdorff` at the smaller
  of one and the rate divided by the Lyapunov cost.
* `UniformMaps.dimension` and `iid_dimension` use products restricted
  to the affine hull of the point law and allow a common fixed point.
  These also identify the difference of past-conditional letter
  entropies with the minimum of the two rates. The information unit
  in the formulas is the nat. The finite code uses bits.
* `Ball.Hausdorff` contains exact local dimension, lower and upper
  Hausdorff dimensions of the measure and a full set of that dimension.

## What changed

The majority of the proof is inherited, including the conditional
ball argument, the backward covering lemma and the threshold argument.
An integrable binary name is constructed in `binary_names`. It need
not describe the letter as a product of generators. The uniform ratio
bound and the integrability of the losses are used directly. The exact
ratio report is dominated by letter multiplicities, with sublinear
entropy by finite-alphabet truncation. Every orthogonal map on a
real line sufficiently near the identity fixes each vector, even
when the family contains reflections. Consequently the count of
moving levels can be bounded with exponent zero. No algebraic or
separation condition is needed. For the proofs see `Windows`,
`Multiplicities`, `Projection`, `Speed` and `Compatibility`.

This package establishes the countable line theorem in its own right.
Identifying a return process in a higher-dimensional singular system,
transferring its rates and identifying the position tail are separate
mathematical steps.

## Reproduction

Use a built copy of the 27 December ExactOverlaps bundle, with the
46 extension modules absent from its search path. The base directory
contains `SHA256SUMS` of SHA-256
`b707c2e960a412bf9cf4b92b69f2fd3a93a5166448ffa485d48531cc4d33e8fd`.
The two distributions with suffixes `with-proofs-2026-12-27.zip`
and `with-examples-2026-12-27.zip` both contain this directory.
Keep the original nine git dependencies and their build products in
`.lake/packages`. From the unpacked package run

```sh
python3 -B verify.py /path/to/ExactOverlaps
```

The verifier checks the toolchain, dependency revisions, source hashes
and local imports. It regenerates the specialized modules in a new
temporary directory, compares them with the included source, and
runs Lean, the proof-route and axiom audit and the kernel checker.
Only the previously built upstream library is assumed.
Use Python 3.10 or later and an ordinary Lean 4.29.0 binary on PATH.
For a source comparison, `overlay.py` lists exact line ranges
in the base and inserts the new proofs from `parts`.
