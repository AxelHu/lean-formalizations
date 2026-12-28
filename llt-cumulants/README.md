# Schur positivity of LLT and Macdonald cumulants

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Reproduction](../README.md#reproduce-a-check)

For $s+1$ colors, multiply the polynomials on the blocks of each set
partition and sum with weight $(-1)^{k-1}(k-1)!$ for a partition with
$k$ blocks. Both targets prove exact divisibility by $(q-1)^s$, symmetry
of the quotient and nonnegativity of its Schur coefficients. They hold
for every finite alphabet size $n$.

| Target | Input and conclusion | Proof entry |
| --- | --- | --- |
| `CumulantTheorems.shifted_llt` | A grid of skew diagrams with a coloring. Each pair shift is at most the pair's inversion count for every legal filling. The coefficients belong to $\mathbb N[q]$. | [Shifted LLT](CommutingLifts/CumulantsLLTCumulant.lean) |
| `CumulantTheorems.hhl_macdonald` | One partition per color, with row lengths added within each block. The coefficients belong to $\mathbb N[q,t]$. | [Macdonald](CommutingLifts/CumulantsMacdonaldCumulant.lean) |

The Schur coefficient is extracted at the partition plus the descending
staircase after multiplication by the Vandermonde determinant. The targets
include the case of an empty alphabet. The LLT bound allows zero shifts and
the minimum-inversion shifts.

The second target defines modified Macdonald polynomials by the
[Haglund–Haiman–Loehr filling formula](https://arxiv.org/abs/math/0409538).
Identifying that formula with other definitions is an external mathematical
result. The targets do not construct an inverse limit in infinitely many
variables or certify all auxiliary results in the manuscript.

See [Dołęga and Kowalski](https://arxiv.org/abs/2112.12676) for the
conjectures and [metadata](formalization.yaml) for the scope and the role
of Codex in the research, formalization and checking.

## Full paper package

[Download the standalone Lean project](paper-proof.zip?raw=true) for the
22-page manuscript. It contains the 224 proof modules, a separate import
root, the pinned environment, a declaration index and four small-case
checks. The files above remain the independent statements and the proof
closure for the two positivity theorems.

The package also treats changes of shifts, integral constructions, the cut
presentation and the graded pieces. See `notes/CumulantsCoverage.md` in
the archive for the scope of each theorem. Identifying the HHL sum with
the classical polynomial, changing to the integral form by plethysm and
the Frobenius interpretation of Young invariants use mathematics outside
the formalization.

Extract the archive into a separate empty directory, then follow
`README.md` there. The project uses Lean 4.37.1 and mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

SHA-256 of `paper-proof.zip` is
`7f71175b56c0b7aa743f1d04531e688743f70c6a8ff99568e70662096bb098c7`.
