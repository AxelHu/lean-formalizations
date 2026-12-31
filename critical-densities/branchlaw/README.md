# BranchLaw

The two public endpoints [critical and line](BranchLaw/Application.lean) start with the critical matrix model. See [Profiles](BranchLaw/Profiles.lean) for the common densities and their integrated second moments, [Potential](BranchLaw/Potential.lean) for the choice of origin, and [Cylinders](BranchLaw/Cylinders.lean) for the geometric criterion in arbitrary rank.

## Reproduction

From this directory with Lean 4.29.0 on the path, run

```sh
python3 -B verify.py /path/to/entropy-and-tensors
```

Use the reference checkout with commit `718c7450b1c71325da75f55ed386fa8d35541c4d`, the nine pinned dependencies and their usual compiled files. The default builds all 109 local modules in a new temporary directory and replays them. Extra arguments may name compiled object roots for the 97 inherited modules. Reuse requires both source and object SHA-256 pins. The 12 BranchLaw modules are always compiled and replayed. [Routes](Routes.lean) checks the declarations of all local modules for unsafe declarations, local axioms and extra axiomatic dependencies, and prints the principal statements.
