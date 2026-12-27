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
