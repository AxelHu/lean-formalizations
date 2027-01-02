# Two integral prices for sharing a table of product vectors

Lean checks selected finite table estimates and the algebraic decoding steps. The asymptotic cost estimates use paper proofs.

See the [statements](Lean/IntegerDifferencesStatement.lean) for the precise hypotheses. This is a partial formalization.

Use Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The Lake project supplies the compiled dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS
MATHLIB_PROJECT=/path/to/project bash verify-integer-differences.sh
python3 -B checks/integer_differences.py
```
