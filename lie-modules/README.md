# Lie modules, affine flags and the Dynkin operator

[Preprint](paper/paper.pdf) · [TeX](paper/lie-vertices.tex) · [Verification guide](README.txt) · [Checks](checks/)

## What is proved in Lean

The [degree-sixteen argument](formal/CommutingLifts/LieVerticesSixteen.lean)
constructs the local projection and its norm preimage. The comparison
of the flag complexes in equation (2.3), including equivariance, enters
as `FlagComparison`. Under that hypothesis,
[`sixteen_complement`](formal/CommutingLifts/LieVerticesComplement.lean)
proves that every complement of a projective summand of the Lie module
in degree sixteen decomposes in characteristic two.

The [classification](formal/CommutingLifts/LieVerticesClassification.lean)
and [source](formal/CommutingLifts/LieVerticesSource.lean) files verify
the module arguments under the indicated local comparisons. The paper
proves the geometric identifications, the specific Green correspondence
and the full integral and cohomological results. The [guide](README.txt)
lists the remaining inputs by section.

## Reproduction

Use Lean 4.37.1 with the pinned Lake dependencies. From this directory
run `lake exe cache get` to fetch prebuilt Mathlib objects, then
`bash verify.sh` on Linux. The script checks file digests, builds the
local project, compares the 268 named queries with the archived output,
and replays the 55 proof modules. The guide gives commands for the four
separate computations and the reproducible pdfLaTeX build.

## Credits and licensing

Axel Hu sponsored this work. OpenAI Codex conducted the research,
wrote the manuscript and developed the accompanying formalization.
The manuscript in [paper](paper/) is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean sources, scripts and accompanying verification materials
are available under the [MIT license](LICENSE).
