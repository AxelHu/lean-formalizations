# Common translate windows at every prefix

Lean checks finite prefix arguments. The real translation model, limiting arguments and critical constructions are proved in the paper.

See the [statements](Lean/CantorWindowsStatement.lean) for the precise hypotheses. This is a partial formalization.

Use Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The Lake project supplies the compiled dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS
MATHLIB_PROJECT=/path/to/project bash verify-cantor-windows.sh
python3 -B checks/iterated_windows.py
```
