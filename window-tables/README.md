# The number of leaves with bounded lists at every prefix

Lean checks finite tree and list inequalities. The real translation model and Hausdorff gauge conclusions use paper proofs.

See the [statements](Lean/WindowTablesStatement.lean) for the precise hypotheses. This is a partial formalization.

Use Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The Lake project supplies the compiled dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS
MATHLIB_PROJECT=/path/to/project bash verify-window-tables.sh
python3 -B checks/window_tables.py
```

All earlier prefix modules required from Common translate windows at every prefix are included here. No sibling directory is required.
