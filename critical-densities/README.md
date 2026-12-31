# Critical densities and the information in a self-affine point

Each package below formalizes selected statements. Start with the linked
guides and inspect the assumptions of the individual declarations.

| Package | Mathematical modules | Scope |
| --- | ---: | --- |
| [readout](readout/Concordance.md) | 8 | Finite observation channels, guessing and score inequalities, Rayleigh moments and derivatives |
| [counts](counts/Concordance.md) | 4 | Entropy passage under resampling, moment, volume and truncation hypotheses |
| [permutations](permutations/Concordance.md) | 5 | Variance estimates, mixed differences of products and finite-sample constants |
| [branchlaw](branchlaw/README.md) | 109 | Harmonic densities and weak recovery under the critical matrix hypotheses, the branch identities at every word length and the positivity set in dimension one |
| [barrier](barrier/README.md) | 48 | First passage and singularity, including conditional projection arguments |
| [critical](critical/README.md) | 62 | A fixed rational system at the lower critical bias and estimates for covers and singularity |
| [records](https://github.com/AxelHu/lean-formalizations/tree/1467953510ff5e5f4dbd196c070f24e386efc340/self-affine-projections/records) | 34 | Moment increments, windows, changes of measure and transfer to a fibre |

The last package is shared with [Self-affine projections and their fibres](https://hexagonmath.org/2612.11882v1).
The command below uses that copy in the same repository.

For [the critical matrix model](branchlaw/Heights/Application.lean),
distinguish the proper projection assumptions from the full-rank variance
hypothesis. Fix the initial frame before taking a full-measure set of
translations. See the [application statements](branchlaw/BranchLaw/Application.lean).
The small-ball limit, the statistical limit experiment, spatial cancellation,
the approximation of integer counts and the permutation limit theorem still
involve paper arguments. Coverage of one rational system does not establish
the conclusions for an entire parameter interval.

## Verification

The module counts omit each package's Routes.lean. Packages share some
source files and use their own import roots. Keep them separate.
Use Python 3.11 or newer, Lean and leanchecker 4.29.0 and a
[pinned entropy-and-tensors checkout](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d)
with its nine locked dependencies and Mathlib build. Follow the package
guides for details. From the directory containing this guide, run

~~~sh
set -e
sha256sum -c SHA256SUMS
repo=/absolute/path/to/entropy-and-tensors
for package in readout counts permutations branchlaw barrier critical ../self-affine-projections/records
do
    (cd "$package" && python3 -uB verify.py "$repo")
done
~~~

The submitted sources match the SHA-256 records from the package checks.
The larger packages support reuse of previously checked objects with
matching source and object hashes. The allowed foundational axioms are
propositional extensionality, classical choice and quotient soundness.

## Finite checks

~~~sh
python3 -B audit/check_slice.py
~~~

This checks 36 slices and 3,944 subsets, along with population, series,
covariance and endpoint bounds.

Axel Hu sponsored this work. OpenAI Codex developed the mathematics, proofs
and checks. The [MIT license](../LICENSE) covers the companion code.
