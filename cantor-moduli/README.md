# Sharp moduli for maps and embeddings of Cantor spaces

The proof formalizes finite tree estimates and arithmetic bounds. The embedding construction, separation and limiting arguments are on paper.

[Shared statements](Lean/ModuliStatement.lean) · [Statements for this paper](Lean/PairedClocksStatement.lean)

Use Lean 4.37.1 with mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Set MATHLIB_PROJECT to an absolute path containing the matching built .lake/packages/mathlib directory.

```sh
sha256sum -c SHA256SUMS
export MATHLIB_PROJECT=/path/to/project
bash verify-cantor-moduli.sh
bash verify-paired-clocks.sh
python3 -B checks/paired-clocks.py
```
