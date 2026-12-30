# Self-affine projections and their fibres

Each of the four directories contains a separate Lean 4.29.0 proof package.
The files are the extracted sources for the manuscript. Keep the packages separate.

| Directory | Mathematical modules | Scope |
| --- | ---: | --- |
| [bandenergy](bandenergy/Concordance.md) | 9 | Projection energy, bands and change of source |
| [classes](classes/README.md) | 40 | Density comparisons on measurable grids |
| [pressure](pressure/README.md) | 58 | Renewal and conditioning for exponential word weights |
| [records](records/README.md) | 34 | Projections, changing weights and critical fluctuations |

Read the hypotheses in the source statements before applying these results.
The geometric and random matrix arguments in the paper are only partially
formalized. In particular, the cross-paper inputs from *Exact products,
dimension and recovery for real flags and self-affine measures* and the
limiting arguments added to Section 18.3 are paper arguments.
See the [companion volume](../exact-products/Concordance.md) for its separate coverage.

## Verification

Use the [pinned dependency checkout](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d)
with its Lake packages and Mathlib build available. Follow each README for
local requirements. In this directory run the following with Python 3 and Lean on PATH.

~~~sh
set -e
sha256sum -c SHA256SUMS
repo=/absolute/path/to/entropy-and-tensors
for package in bandenergy classes pressure records
do
    (cd "$package" && python3 -uB verify.py "$repo")
done
~~~
