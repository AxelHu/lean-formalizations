# Integral multiples and delay in restrictions of prefix tensors

Lean checks finite matching, divisibility and generating function estimates. The asymptotic arguments use paper proofs.

See the [statements](Lean/PrefixDelayStatement.lean) for the precise hypotheses. This is a partial formalization.

Use Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The Lake project supplies the compiled dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS
MATHLIB_PROJECT=/path/to/project bash verify-prefix-delay.sh
python3 -B checks/prefix_delay.py
```
