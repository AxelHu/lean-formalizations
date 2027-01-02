# Rank error and growing depth in restrictions of prefix tensors

The proof formalizes finite ranks, pivot counts and two-level restrictions. Sections 8 to 10 use paper proofs.

[Shared statements](Lean/ModuliStatement.lean) · [Statements for this paper](Lean/WholeRowsStatement.lean)

Use Lean 4.37.1 with mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Set MATHLIB_PROJECT to an absolute path containing the matching built .lake/packages/mathlib directory.

```sh
sha256sum -c SHA256SUMS
export MATHLIB_PROJECT=/path/to/project
bash verify-cantor-moduli.sh
bash verify-whole-rows.sh
python3 -B checks/prefix-rank.py
```
