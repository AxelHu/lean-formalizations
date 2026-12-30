# Common inputs and exact dimension for stationary similarity systems

Finite grouping, the affine descent under explicit assumptions, kernel recovery and finite quotient tail bounds. The arithmetic height bounds, probability limits, examples and the main dimension formulas use paper proofs. This is a partial formalization.

[Statements](checks/CommonInputStatement.lean) · [Proofs](formal/CommonInput.lean) · [Axiom checks](checks/CommonInputAudit.lean)

## Verification

Use Lean 4.29.0 and the packages in the
[pinned Lake checkout](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d),
including Mathlib 8a178386ffc0f5fef0b77738bb5449d50efeea95.
Prepare its dependencies with Lake and make the matching Lean installation
available on PATH. The MATH_RESEARCH variable names that checkout.
Run from this directory in a Linux environment.

~~~sh
sha256sum -c SHA256SUMS
export MATH_RESEARCH=/absolute/path/to/entropy-and-tensors
bash verify.sh
~~~

The script builds into an isolated directory, prints the selected declarations,
audits their axioms and replays the local modules. To replay dependencies from
an empty environment as well, set FULL_REPLAY=1. This can be substantially slower.
