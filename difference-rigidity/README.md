# Rigidity of Cantor differences under separate changes of coordinates

Lean checks selected finite and algebraic arguments. The information estimates, classification and passage to Cantor sets use paper proofs.

See the [statements](Lean/DifferenceRigidityStatement.lean) for the precise hypotheses. This is a partial formalization.

Use Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The Lake project supplies the compiled dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS
MATHLIB_PROJECT=/path/to/project bash verify-difference-rigidity.sh
python3 -B checks/difference_rigidity.py
python3 -B checks/tangent_posteriors.py
```

All earlier prefix modules required from Common translate windows at every prefix are included here. No sibling directory is required.
