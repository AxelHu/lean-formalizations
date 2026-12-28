# Pairwise filtrations and Schur-positive cumulants from collisions of eigenvalues

[Download the standalone project](paper-proof.zip?raw=true) · [Theorem guide](CollisionsCoverage.md) · [Statement checks](CheckCollisions.lean.txt)

The paper asks when the LLT polynomials of individual diagrams and pairs
determine the polynomial of the full tuple. The Lean proof works directly
with finite alphabets. It recovers the polynomial from **embedded**
filtrations and proves that polynomial data alone suffice for
multiplicity-free pair products. The four-box counterexample shows where
the latter assertion fails for general diagrams.

* Start with Sections 9.3 and 6 for the spline proof. The finite readout,
  comparison theorem, mixed differences for realizable forest cubes and
  counterexamples use no geometric assumptions.
* Sections 2–5 construct the cohomological data for the wider class of
  affine conditions. Lean checks the implication from explicit input
  data. The geometry supplying those data is proved in the paper.
* The [companion project](../llt-cumulants/) provides the spline modules.
  All 171 shared modules are included here. No second checkout is needed.

Axel Hu directed the project. OpenAI Codex developed the mathematics,
manuscript, proofs and finite checks. The code is licensed under MIT.

## Reproduction

Download and extract [paper-proof.zip](paper-proof.zip?raw=true) into an
empty directory. Its SHA-256 is `fd887677f350af4e381fa666133ac6ef925dc41f6844468b7e2c93a23c67c1f3`.
Run the commands below from the directory containing lakefile.toml.
The files above display the coverage guide and theorem checks that
are also included under notes/ in the archive.

Use Lean 4.37.1, with Lake and the locked mathlib revision
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
The archive does not vendor upstream dependencies. From a fresh
extraction with that toolchain available, run the commands below.
The cache step retrieves the upstream mathlib build and may be omitted
if it is already available.

```sh
set -e
lake exe cache get
lake build CommutingLifts
lake env lean -DwarningAsError=true notes/CheckCollisions.lean
lake env lean -DwarningAsError=true notes/AllAxioms.lean
lake env lean -DwarningAsError=true notes/AuditProject.lean
lake env leanchecker -v CommutingLifts
```

The last command replays the project modules with Lean's checker
against the imported environment. This is separate from validating
the mathematical model, matching it with the manuscript, or verifying
the implementation of Lean itself. In a larger checkout the same
command could cover more modules.

* `notes/closure.list` contains 637 proof modules. The extra root is
  checked to have no declarations. `notes/roots.list` lists its imports.
* `notes/declarations.tsv` gives source names, modules and line numbers.
  The index contains 4,395 entries including definitions. It excludes
  private and generated declarations. `CheckCollisions.lean` displays
  177 selected types and 142 axiom reports. `AllAxioms.lean` asks for
  2,901 named theorems in the full closure.
* `AuditProject.lean` walks every imported declaration belonging to
  this package, including private and generated declarations. It checks
  638 modules and rejects any axiom other than `propext`,
  `Classical.choice` and `Quot.sound`. Under the locked version the
  expected figures are 9,250 declarations and 6,141 theorem declarations.
  The counts overlap.

## Independent finite computations

Use Python 3.12 with the standard library. Auxiliary modules in
`tools/` are the local imports of these three programs.

```sh
python3 tools/collision_slices.py
python3 tools/collision_filtrations.py
python3 tools/collision_differences.py
```

These check finite instances on independent input models. None is
a premise of a Lean proof.
