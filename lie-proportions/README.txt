Proofs and computations

Manuscript and proof revision 3d907f1a8aefb00812f6906938b0ef33eec97bc5
Lean 4.37.1 with mathlib pinned by lake-manifest.json.
The umbrella import is generated for this source selection.
Run bash verify.sh on Linux to check hashes, build and compare named checks.

LieProportions: 51 modules, 5957 lines


Start in this directory. Install the pinned toolchain and fetch dependencies
with lake. With mathlib sources available, lake exe cache get can provide
prebuilt mathlib objects. For a manual check run
    lake build CommutingLifts
    for f in checks/*.lean; do lake env lean "$f"; done
    for f in evidence/*-modules.list; do xargs -r -n3 lake env leanchecker -v < "$f"; done

Only run leanchecker with explicit module names. The named replays cover
51 modules with 310 named axiom queries using only propext, Classical.choice
and Quot.sound or subsets. No dependency cache is bundled.

In paper/ compile lie-proportions.tex three times with pdfLaTeX,
SOURCE_DATE_EPOCH=1798416000 and FORCE_SOURCE_DATE=1.
Local SHA256
a744f78c55d5e2f24952b1a03655cef1dadaafd0c094e729a2e9f8287b1d4df7

Tensor summands of Lie powers and hook multiplicities

Read LieProportionsUniversal.lean, Generators.both_proportions.
It gives one prime-field idempotent for all field extensions. The
inputs are Generators.Supply and Generators.Witt over the prime field.
Supply asks for idempotents in the smaller Lie ideals, a family spanning
their word spaces indexed by the actual elimination chains, and PBW
independence of ordinary products. Witt is the usual upper bound on Lie
dimension. These inputs are justified in the paper. The denominator of
the multilinear fraction is (n-1)! as in the classical dimension formula.

The prefix of every local module is CommutingLifts.LieProportions.
* Place, Substitution, Distinct, CollisionRank, RankLimit: word spaces,
  the right position action, its naturality and the distinct-letter bound.
* Radical through Maximal, Matrices through Assembly: universal projectors,
  change of field, self-injectivity, labelled splittings and tensor ranks.
* Return through Tree, Leading, Independent, Chains, Slots: the exact
  count of retained Lyndon words and the triangular column argument.
* Splice through Dynkin, TreeOps through Retained, Scalar, Nonzero and
  Universal: ordinary Lie powers, independent columns, both estimates.
* Radius through Fraction: formal series, the exponential estimates,
  asymptotic passage and the numeric comparison used in the proof.
* Dyadic, Catalan, Weighted. Section 7, scalar finite-cutoff majorants.
* TraceWords and TraceEstimate. Section 8, divisor correction and size.
  The identification of the trace uses the paper.
* Cocycles, Divided, Gaps, Mixed, Recover. Section 10, polynomial
  obstruction, in both directions over arbitrary fields. This includes
  the universal K-algebra formulation of the gradient criterion.
* Detection. Section 12, bijectivity after removing the free squares,
  from the two homologies. The paper proves the splitting, disk
  calculations and application to Lie spaces.

The three scripts use Python 3. The rank checks require numpy, scipy
and python-flint. Their exact integer tables are additional checks.

With assertions enabled run
    python3 tools/lie_edge_ranks.py
    python3 tools/lie_proportions.py
    python3 tools/lie_hooks.py
Compare with evidence/ logs by the corresponding name.
