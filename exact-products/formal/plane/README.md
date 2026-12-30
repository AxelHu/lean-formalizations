# Reading a binary word from a limiting plane

Proofs for the example in §8.8 of *Exact products, dimension and recovery
for real flags and self-affine measures*. The matrices are those in equation
(23.1) of [One contracting word and critical Hausdorff gauges](https://hexagonmath.org/2612.10963v1).

## What is proved

* `PlaneWord.dense` uses all real multivariate polynomials in the nine
  entries. It gives Zariski density in SL(3,R) for the **nonempty**
  positive words in the two specified normalized letters.
* `PlaneWord.class_iff` and `class_injective` use the original letters.
  The former identifies equality of canonical representatives with
  proportionality over the reals. The latter separates all finite words,
  including words of different lengths. `same_class` proves compatibility
  with division by the positive cube root of the determinant.
* `PlaneWord.projective_entropy` computes finite entropy in bits after
  adding the probabilities of words yielding each state. `input`
  combines positive determinants, density, freeness and the normalized
  entropy and rate for every 0 < p < 1.
* `PlaneWord.caps` performs the last scalar deduction for (23.3), with
  explicit hypotheses for the information of the full flag and the two
  ordinary partial flags. This is where the general geometric theorems
  of the book are used on paper. No probability measure on the limiting
  flag is constructed in this package. Singularity, numerical locations
  and the general recovery theorem remain separate.

## Proof of density

The argument avoids a Lie algebra calculation. For each polynomial f,
the kernel f(XY) has finite rank. Applying it to a triangular array of
powers puts the inverse of a generator in the polynomial closure. The
primes 2 and 101 then distinguish the two ratios in a diagonal letter.
A finite power-sum argument puts the whole determinant-one diagonal
torus in the closure. Conjugating a nearly trivial diagonal element and
taking a limit isolates any elementary matrix. The projector used for
the limit has a separate integer certificate. See `Concordance.md` and
the proof routes in `Routes.lean`.

## Verification

Unpack into a clean directory. Use Lean 4.29.0, its leanchecker and
Python 3.11 or newer.

~~~sh
python3 -B verify.py /path/to/entropy-and-tensors
~~~

Only the built dependencies locked in commit
`718c7450b1c71325da75f55ed386fa8d35541c4d` of that checkout are used.
The driver checks nine pins, builds the six modules in isolation, runs
the declaration and proof dependency audit and replays the six objects.
No project-specific binary is needed as input.
