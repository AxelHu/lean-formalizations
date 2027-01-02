# TriplePrice · key proofs for four papers on collinear tensors

Source at `4e058d474b80166c811c390d84243f92fd1a98a0`, tree `bed7d289e9940fbc695f5dacc0673c505069ade3`. The proof sources are taken from `formal/TriplePrice/`, the audit sources from `research/three-sites/`. This directory has a standalone Lake entry point. The root imports the same 203 proof modules. The reports, index, local verification script and documentation accompany the snapshot.

## Check the snapshot

In this directory with Python 3.10 or newer, run

```sh
python3 -B verify.py
```

This reads the SHA-256 manifest, reconciles proof files with the root imports, the module replay receipts, the named theorem list and both saved reports. It runs no Lean code. Use a separate copy for edits. A manifest protects against accidental changes when compared with the known archive digest.

## Reproduce with Lean

The lock is Lean 4.37.1 (Linux release `6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Keep `lake-manifest.json` and `lean-toolchain`. In a fresh working copy with the pinned toolchain available, the standard Lake route is

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
lake build TriplePrice
lake env python3 -B verify.py --lean
lake env leanchecker -v TriplePrice.OddPrimeMatrix TriplePrice.BinaryPrimeChannel TriplePrice.ReducedAction
```

The first two commands after the export are only needed to populate dependencies and project objects. With an existing matching `LEAN_PATH` and the pinned binaries on `PATH`, use `python3 -B verify.py --lean` and `leanchecker -v TriplePrice.OddPrimeMatrix` directly. Always name the modules to replay. Select further names from the first column of [replay.tsv](replay.tsv). For a targeted source check in a writable copy, run `lean -j2 -DwarningAsError=true -R . TriplePrice/OddPrimeMatrix.lean`. To incorporate edits into dependent modules, rebuild them and the root first. Running an audit alone reads the available objects.

## What was actually checked

* 38 unchanged modules inherit seven earlier replay batches. 165 additional modules were compiled incrementally with two threads and warnings as errors. 31 batches of targeted kernel replay cover these new sources. Two modules were simplified and replayed again. [replay.tsv](replay.tsv) identifies the final applicable batch, revision, blob and file digest. [verification.txt](verification.txt) includes both stages and selected rechecks.
* The author used the locked dependency cache. An isolated object directory held the additional Mathlib module `Mathlib.FieldTheory.Finite.Extension` built from the locked source. There was no full cold build of Mathlib or full cold Lake run. Separate copies with the parent project removed from the search path used matching cached objects. Five selected modules were recompiled and replayed at the 177-module stage. Three more, the root and both audits were checked at the final stage. The three selected modules passed kernel replay. The final audit reports matched the author build byte for byte.
* [AuditAll.lean](AuditAll.lean) requests axiom closures for the 812 publicly named theorems in [declarations.tsv](declarations.tsv). The index lists 1,184 public declarations, excluding a private helper. [AuditModules.lean](AuditModules.lean) additionally checks all 2,275 constants in the imported project module data, including generated declarations and private helpers. It rejects local axioms and any axiom dependency outside `propext`, `Classical.choice`, `Quot.sound`. Its 1,582 theorem constants include generated ones. [axioms.txt](axioms.txt) and [constant-counts.txt](constant-counts.txt) give the reports. The `--lean` option runs both audits with warnings as errors and compares their lines with multiplicities.
* [Audit.lean](Audit.lean) and [AuditFour.lean](AuditFour.lean) are retained for readers of the earlier selection. The two audits above cover the present library.

## Mathematical scope

| Paper | Proof entry points | Inputs still external to these entry points |
| --- | --- | --- |
| PathPrices | [FieldWitness](TriplePrice/FieldWitness.lean), `Descent.Chain.joint_field` and `Descent.finite_tests` | A fixed chain, sizes and compatible valuation-ring data. The cut argument, noncommutative rank and the asymptotic rate still require the paper. |
| PathProfiles | `Profile.Orbit.gauss_copies`, `Profile.paired_stability`, `Profile.on_given_charts` | Actual diagram assembly, an extension witness and the comparison trials in `Approx`. The finite-word argument via Noetherianity is qualitative. |
| AdelicFlags | `Flags.Diagram.half`, `Mean.roof_identity`, `Mean.prescribed_from_flags` | Supermodular degree data, local adapted bases, the exterior bounds, realizations of independent cuts and the price sandwich. |
| PairingPrices | `Charged.Moments.odd_matrix`, `Charged.Roots.binary_prime`, `Charged.Moments.reduced_action`, `Charged.Bands.odd_half_iff` | Exact optimization inputs and roots as stated. The identification with the original tensor, reduction and balance, and the final equivalence of prices require additional arguments. |

All names in the table start in namespace `TriplePrice`. The bundled papers and the companion correspondence distinguish theorems about actual matrices, conditional implications, combinatorics and numerical checks. The four papers have not been formalized end to end.
