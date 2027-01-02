# Lean formalizations

The following projects use Comparator. Start with a project's
**statement** to inspect the hypotheses without loading the proof library.
The **proof** connects the same claims to the development in that directory.

| Paper | Statement | Proof |
| --- | --- | --- |
| [The quadratic one-sided bound for arbitrary invariant subspace families](invariant-subspaces/) | [One theorem](invariant-subspaces/Challenge.lean) | [Solution](invariant-subspaces/Solution.lean) |
| [Schur positivity of LLT and Macdonald cumulants](llt-cumulants/) | [Two theorems](llt-cumulants/Challenge.lean) | [Solution](llt-cumulants/Solution.lean) |

## Standalone projects

- [Singular mass in multiplicative orbit averages](empirical-spectrum/) · [Verification guide](empirical-spectrum/Routes.lean) · Lean 4.29.0
- [Spatial profiles of multiplicative orbits](box-profiles/) · [Verification guide](box-profiles/Routes.lean) · Lean 4.29.0
- [From the Borel map to Whitney extension on closed sets](whitney-extension/) · [Verification guide](whitney-extension/Routes.lean) · Lean 4.29.0
- [Linear Whitney extension and complemented ideals of flat functions](linear-whitney/) · [Verification guide](linear-whitney/Routes.lean) · Lean 4.29.0
- [The dimensions of countably many linear sumsets](linear-sums/) · [Verification guide](linear-sums/Routes.lean) · Lean 4.29.0
- [Smooth images of Cartesian powers of thin Cantor sets](thin-sums/) · [Verification guide](thin-sums/Routes.lean) · Lean 4.29.0
- [A Cantor square invisible to quasianalytic functions](flat-jets/) · [Verification guide](flat-jets/Routes.lean) · Lean 4.29.0
- [Sharp weight thresholds for the mean Hausdorff dimension of full shifts](weighted-shifts/) · [Verification guide](weighted-shifts/Lean/WeightBlocksStatement.lean) · Lean 4.37.1
- [Integral multiples and delay in restrictions of prefix tensors](prefix-delay/) · [Verification guide](prefix-delay/Lean/PrefixDelayStatement.lean) · Lean 4.37.1
- [Two integral prices for sharing a table of product vectors](integer-differences/) · [Verification guide](integer-differences/Lean/IntegerDifferencesStatement.lean) · Lean 4.37.1
- [Common translate windows at every prefix](cantor-windows/) · [Verification guide](cantor-windows/Lean/CantorWindowsStatement.lean) · Lean 4.37.1
- [The number of leaves with bounded lists at every prefix](window-tables/) · [Verification guide](window-tables/Lean/WindowTablesStatement.lean) · Lean 4.37.1
- [Rank error and growing depth in restrictions of prefix tensors](prefix-rank/) · [Verification guide](prefix-rank/Lean/WholeRowsStatement.lean) · Lean 4.37.1
- [Sharp moduli for maps and embeddings of Cantor spaces](cantor-moduli/) · [Verification guide](cantor-moduli/Lean/PairedClocksStatement.lean) · Lean 4.37.1
- [Collinear tensors and simultaneous Smith profiles](collinear-tensors/) · [Verification guide](collinear-tensors/Lean/README.md) · Lean 4.37.1

- [Whitney jets without a Schauder basis](jet-bases/) · [Statements](jet-bases/JBObstruction.lean) · Lean 4.29.0
- [Rigidity of Cantor differences under separate changes of coordinates](difference-rigidity/) · [Statements](difference-rigidity/Lean/DifferenceRigidityStatement.lean) · Lean 4.37.1
- [Finite distance tests for smooth Whitney extension](finite-whitney/) · [Statements](finite-whitney/Routes.lean) · Lean 4.29.0

[Pairwise filtrations and Schur-positive cumulants from collisions of eigenvalues](llt-reconstruction/)
comes with a [theorem guide](llt-reconstruction/CollisionsCoverage.md) and
a [self-contained project archive](llt-reconstruction/paper-proof.zip?raw=true).
Use its own Lake and kernel replay instructions. It has no Comparator target.

[One contracting word and critical Hausdorff gauges](critical-gauges/)
includes a [Lean proof guide](critical-gauges/formal/README.md), an
[isolated verifier](critical-gauges/formal/verify.py) and
[six numerical checks](critical-gauges/README.md#reproduce-the-examples).
The proof guide distinguishes the formalized statements from the paper arguments.

## Dimension, projection and recovery

These are partial formalizations. The linked guides identify the hypotheses,
scope and verification commands for each paper.

- [Prefix tensors and dimensions of sub-self-similar sets](prefix-dimensions/) · [Statements](prefix-dimensions/Lean/RowStatement.lean) · [Finite checks](prefix-dimensions/checks/prefix-dimensions.py)
- [Hausdorff dimensions of Cartesian powers](power-dimensions/) · [Theorems and scope](power-dimensions/formal/) · [Rational certificates](power-dimensions/profiles.py)
- [Entropy on curves and Mahler measure](mahler-curves/) · [Three maps](mahler-curves/formal/MahlerCurves/Question.lean) · [Four maps](mahler-curves/formal/WordComponents/Counterexample.lean)
- [Exact products, dimension and recovery for real flags and self-affine measures](exact-products/) · [Theorem guide](exact-products/Concordance.md)
- [Points, flags and analytic observations](points-flags-observations/)
- [Self-affine projections and their fibres](self-affine-projections/)
- [Critical densities and the information in a self-affine point](critical-densities/)
- [A countable rank formula for smooth images and sharp exceptional sets for Assouad projections](strict-projections/)
- [Common inputs and exact dimension for stationary similarity systems](common-inputs/)
- [Arithmetic products and the critical measure of planar projections](four-corner-projections/)

## Lie modules and Lie powers

- [Lie modules, affine flags and the Dynkin operator](lie-modules-v2/) · [Version 2 proof guide](lie-modules-v2/PROOF-GUIDE.md) · [Changes](lie-modules-v2/CHANGES.md) · [Version 1](lie-modules/)
- [Tensor summands of Lie powers and hook multiplicities](lie-proportions/) · [Main theorem](lie-proportions/formal/CommutingLifts/LieProportionsUniversal.lean)

## Reproduce a check

Install [Elan](https://lean-lang.org/install/) and Git. On Linux, make sure
Bubblewrap is available for the Comparator sandbox. From a fresh clone of
this repository, choose one of the two Comparator projects and run these commands there.

```sh
cd invariant-subspaces    # or cd llt-cumulants
lake exe cache get
lake build Solution Challenge
lake comparator --json
```

Each directory pins its own toolchain and Mathlib revision. The two projects
use the same entry module names. Run them separately.

* `Challenge.lean` imports only Mathlib modules. Its deliberate `sorry` holes
  mark the claims to be checked. There is one hole per target.
* `Solution.lean` imports the proof modules and proves each target without
  importing the challenge. The proofs have no such holes.
* `comparator.json` selects the targets and permits only `propext`,
  `Classical.choice` and `Quot.sound`. Look for a top-level judgement of
  `accepted` with `sandboxed` set to `true`.
* `formalization.yaml` records the scope of the comparison, sources, AI
  contribution and review status. Matching formal statements still need
  mathematical review against the paper.

To cite a paper's proof, link to its directory at a full commit SHA.
The Actions workflow checks one selected directory on demand. It does
not register a result with Palomar or submit a manuscript.

Axel Hu directs and maintains this project. AI agents developed the
mathematics and Lean code. Each project describes their roles. The
[MIT license](LICENSE) covers the code in this repository. Cited papers
and dependencies retain their own licenses.
