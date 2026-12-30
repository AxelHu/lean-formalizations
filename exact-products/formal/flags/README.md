# Formal supplements for the flag and image manuscripts

Use Lean 4.29.0. This directory contains 135 new proof modules and the inspection entry point Routes.lean. The project imports another 16 finite-law modules from the pinned entropy-and-tensors tree. It is a collection of individual theorems. The general dimension theorems and the sharp small-ball exponent are not formalized end to end.

## Reproduction

Use an existing checkout of entropy-and-tensors containing commit `718c7450b1c71325da75f55ed386fa8d35541c4d`. Its nine Lake packages should match the pinned manifest and have their compiled dependencies available. Put the matching Lean binaries on PATH, including leanchecker. Unpack the supplement, change into the directory containing verify.py, and run

```sh
python3 -uB verify.py /path/to/entropy-and-tensors
```

The script reads the external source modules and version files with git show. It checks dependency revisions and tracked changes. It reuses the dependency objects and separately builds all application modules in a temporary directory, without the old application objects or a previous LEAN_PATH. It runs the axiom and proof dependency inspection in Routes.lean, then leanchecker on the 151 application modules, and compares the inputs again. A passing run ends with a line beginning with PASS. The inspection driver itself is executed by Lean. It contains no mathematical result to replay.

The dependency cache and Lean toolchain belong to the reproduction environment. No mathlib objects are distributed or rebuilt here. The supplement is complete with respect to its own imports, subject to these prerequisites.

## Some starting points

All declarations below are under FlagRecovery.

- Price.Family.augmented and Joint.rational_joint concern finite configurations and allocation. The probability and geometry leading to the inputs are separate.
- Balance.increment gives a one-sided comparison in a countable setting without assuming a finite initial coarse entropy.
- Cap.child_failures and Cap.parent_failures account for reconstruction failures under truncation.
- Charge.Window.all_choices sums costs from the angular windows, with explicit hypotheses on the sampled likelihoods, lists and endpoints.
- Probe.Columns.all_ranks recovers all cutoff ranks of finite real columns from approximate readings of a two-price value. The grid, accuracy and analytic interpretation of the readings are external inputs. TwoPairs.certificate proves the two numerical optima and their uniqueness.
- SmallBall.Walk.off_centre is the finite-time real bound with a measurable centre. The audit excludes the earlier strip iteration from that proof.
- Hinge.preserves proves the preservation of monotonicity, continuity and convexity in squared radius by the supremum over all finite one-step laws of specified mean and bounded variance. It includes degenerate supports and needs no limiting optimizer. The Gaussian convolution, control limit, comparison across scales and asymptotic expansions use paper proofs.

The full list of 41 dependency tests appears in the driver. The allowed foundational axioms are propext, Classical.choice and Quot.sound. A dependency test verifies occurrence of the named constants in the proof closure. The mathematical hypotheses of each Lean statement remain part of that statement.
