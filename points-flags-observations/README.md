# Points, flags and analytic observations

These packages cover selected steps in the proof of the dimension formula,
the inverse problems and the regularity threshold. The chapters use
[Exact products, dimension and recovery for real flags and self-affine measures](https://hexagonmath.org/2612.11881v1).

| Chapters | Package | Mathematical modules | What the proofs cover |
| --- | --- | ---: | --- |
| 1–7 | [fieldtests](fieldtests/README.md) | 516 | Comparing physical grids, conditioning on prescribed records and passing to a marked chain of prefix experiments |
| 8–10 | [inverse-ranks](inverse-ranks/Concordance.md) | 22 | Sharp rank thresholds, single-cut estimates, arithmetic of optimal gaps and one-spectrum recovery for internal cuts |
| 11–13 | [smooth](smooth/README.md) | 46 | Pair bounds, a conditional null-set argument and local dimensions from covering and filtration hypotheses |

In Chapter 7 the charts and their changes of coordinates must obey the
stated bounds. The reading rules precede the error estimates. See the
[marked-chain hypotheses](fieldtests/FieldTrials/Application.lean).
Deriving the short-window estimates and resolving collisions in the original
random system still require paper arguments.

The inverse problems start at the two-price formula (1.2). The geometric
proof of that formula, realization by a single rational system, parts of
the enumeration and the asymptotic expansion remain paper proofs. Error
bounds concern measured image dimensions. No sampling rate is asserted.
For smooth observations the geometric construction and random matrix
estimates remain necessary.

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
for package in fieldtests inverse-ranks smooth
do
    (cd "$package" && python3 -uB verify.py "$repo")
done
~~~

The submitted sources match the SHA-256 records from the package checks.
The larger packages support reuse of previously checked objects with
matching source and object hashes. The allowed foundational axioms are
propositional extensionality, classical choice and quotient soundness.

## Numerical checks

Install NumPy and SciPy for the optional linear programming comparisons.
The integer and quadratic checks run independently of the floating-point
comparisons.

~~~sh
python3 -B audit/cutoffs.py --lp
python3 -B audit/individual.py --lp
python3 -B audit/gap_types.py --all-cuts
python3 -B audit/count.py
~~~

The first two programs check 66,194 cutoffs and gaps and include 1,272
independent numerical gap comparisons. The third checks 1,288 first
occurrences through dimension 48 and recomputes 128 paths through
dimension 16. The last compares direct enumeration through dimension
160 with a counting formula and evaluates the correction through
dimension 30,000.

Axel Hu sponsored this work. OpenAI Codex developed the mathematics, proofs
and checks. The [MIT license](../LICENSE) covers the companion code.
