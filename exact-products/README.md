# Exact products, dimension and recovery for real flags and self-affine measures

This companion contains eight groups of Lean sources, a reference library and four calculations for the 245-page manuscript dated 29 December 2026. See the [theorem guide](Concordance.md) for the hypotheses and scope. The main dimension and pressure theorems require mathematical arguments in the paper.

## Numerical and finite checks

Run here on a case-sensitive filesystem with Python 3.10 or later. All four programs use the standard library. Leave assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 -B checks/switch.py
python3 -B checks/rate.py
python3 -B checks/grid.py
python3 -B checks/positions.py
```

- [switch.py](checks/switch.py) checks three rational brackets and six endpoint signs in §8.8. It is the [published script](https://github.com/AxelHu/lean-formalizations/blob/d71fd038a8018d42dad7ba4fca2e4c472f2e9014/critical-gauges/checks/switch.py) from [One contracting word and critical Hausdorff gauges](https://hexagonmath.org/2612.10963v1), copied unchanged with its [MIT notice](checks/LICENSE-switch).
- [rate.py](checks/rate.py) bounds the entropy rate in the four-dimensional example in Chapter 14 and groups words by their carry labels through length nine. The group and separation arguments are in the text.
- [grid.py](checks/grid.py) checks the coefficient at radius 1/500 in Chapter 3 and the exact grid construction in Chapter 17 at n = 3, 4, 5. [positions.py](checks/positions.py) tests small configurations, including ties. These computations only provide finite checks.

## Six independently replayable packages

Use Git, Lean and leanchecker **4.29.0**, Lake and Python 3.10 or later. Start in the directory containing this README. The commands use a fresh temporary directory for external files. Allow time and disk space for mathlib. The dependencies require network access on a fresh installation.

```sh
set -eu
root="$PWD"
work="$(mktemp -d)"
pin=718c7450b1c71325da75f55ed386fa8d35541c4d
up="$work/entropy-and-tensors"
git clone --no-checkout https://github.com/AxelHu/entropy-and-tensors.git "$up"
git -C "$up" checkout --detach "$pin"
(cd "$up" && lake exe cache get)
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
command -v leanchecker
for part in plane graph windows recovery curves flags
do
  (cd "$root/formal/$part" && python3 -uB verify.py "$up")
done
```

An existing checkout with the pinned Git object and nine clean Lake dependencies can be reused. Keep [the locked revisions](https://github.com/AxelHu/entropy-and-tensors/blob/718c7450b1c71325da75f55ed386fa8d35541c4d/lake-manifest.json) intact. The flags verifier reads 16 more source files at this commit. Each group builds in its own temporary directory with a distinct module named `Routes`.

## Countable similarities and singular returns

For these two packages use [the bundled 27 December base](dependencies/ExactOverlaps-with-proofs-2026-12-27.zip). Its manifest has SHA-256 `b707c2e960a412bf9cf4b92b69f2fd3a93a5166448ffa485d48531cc4d33e8fd`. A matching built base can be reused. For a new base, continue in the same shell after defining `root`, `work` and the Lean binary path above.

```sh
python3 -m zipfile -e "$root/dependencies/ExactOverlaps-with-proofs-2026-12-27.zip" "$work"
base="$work/ExactOverlaps"
(cd "$base" && sha256sum -c SHA256SUMS && lake exe cache get && lake build CutOverlaps TernaryProjections OneStatePair)
(cd "$root/formal/returns" && python3 -uB verify.py "$base")
```

The last command regenerates the 46 CountableLine modules from the library and patches, checks the sources and verifies both extensions. The [separate line directory](formal/line/README.md) provides a direct view of those sources and an independent entry point, `python3 -uB verify.py "$base"` from that directory. Its files agree with the nested archive in [returns](formal/returns/README.md). Count this extension only once. Keep other project objects off the search path. Downloaded packages and compiled objects are external to the companion.
