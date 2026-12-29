# One contracting word and critical Hausdorff gauges

This companion contains Lean proofs and exact numerical checks. The [statement guide](formal/README.md) gives the assumptions, product order and logarithm conventions. The mathematical source files are included here. No other research checkout is required.

## Starting points

| Question | Entry point |
| --- | --- |
| Does a strictly contracting word force arbitrarily small norms? | [FiniteCriterion.lean](formal/FiniteCriterion.lean) proves the finite-alphabet sign criterion and the repeated-visit test. |
| Can a single power improve all the norm costs? | [JointSpectrum.lean](formal/JointSpectrum.lean) passes from strict spectral inequalities to every sufficiently large common power. |
| What about real dimensions and observed marks? | [EuclideanVolumes.lean](formal/EuclideanVolumes.lean) connects exterior powers to singular values and to the common carrier for the affine series. |
| What survives merging return words with the same action? | [RenewalApplications.lean](formal/RenewalApplications.lean) and [RenewalSeparatorClock.lean](formal/RenewalSeparatorClock.lean) compare clocks, rates and the entropy of one merged symbol. |
| How much information can one collision destroy? | [RenewalSemigroup.lean](formal/RenewalSemigroup.lean) covers arbitrary semigroups. [RenewalWindowRelations.lean](formal/RenewalWindowRelations.lean) gives the lower bound for every fixed regrouping of injective maps. |
| What determines the exact fluctuation? | [SharpSimultaneous](formal/SharpSimultaneous.lean) and [SharpContracting](formal/SharpContracting.lean) start with the law and the growth rates, with explicit literature inputs. |
| How does the critical cover select prefixes? | [EuclideanPoints](formal/EuclideanPoints.lean) and [EuclideanFlags](formal/EuclideanFlags.lean) build the common model and derive the conditional carriers relative to the stated external inputs. |
| Which parts of the Cantor example require an external dimension theorem? | [CantorGauges](formal/CantorGauges.lean) separates the common gauge and distance estimates from the conditional dimension assertion. [NearbyStable](formal/NearbyStable.lean) handles the full open neighborhood. |

Consult the [proof guide](formal/README.md) for all inputs. In particular the finite unconditional results, the reductions for arbitrary iid laws and the external projection premise have different scopes.

## Reproduce the proofs

Use Linux with Git, [Elan](https://lean-lang.org/install/), Python 3.10 or newer, and enough disk space for mathlib. The commands below start in this directory, `critical-gauges`. The [toolchain](lean-toolchain) selects Lean 4.29.0. The [manifest](lake-manifest.json) pins mathlib and its dependencies. Leave Python assertions enabled.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
python3 -uB formal/verify.py
~~~

The verifier checks the nine dependency commits and their tracked sources. It copies the mathematical modules into a temporary directory, compiles them in order with warnings as errors, and runs [Routes.lean](formal/Routes.lean). The audit checks every local declaration for unsafe code, local axioms and transitive axioms beyond `propext`, `Classical.choice` and `Quot.sound`. It also checks selected paths through proof terms. Finally `leanchecker` replays every mathematical module. [Recorded audit](formal/replay.txt)

The default builds all project modules from source. Pass `--packages /path/to/.lake/packages` to use existing compiled dependencies at these exact commits. As with downloaded binary caches, trust in the dependency objects is required. The recorded run used a source-identical local build and incremental kernel replay. Its summary identifies each object and replay batch. The [guide](formal/README.md) explains the checks and their limits.

## Reproduce the examples

All six scripts use the Python standard library. They do not need Lean. These commands compare the actual output to the recorded output, including the rational bounds.

~~~sh
set -eu
result=$(mktemp)
trap 'rm -f "$result"' EXIT
for script in checks/*.py; do
    python3 -B "$script" > "$result"
    diff -u "$(dirname "$script")/$(basename "$script" .py).txt" "$result"
done
~~~

| Section | Program | Result |
| --- | --- | --- |
| 3 | [witness.py](checks/witness.py) | The four-letter system first admits a strict saving at length three. [Counts](checks/witness.txt) |
| 23 | [switch.py](checks/switch.py) | Invariant cones and six signs bracket three critical parameters. [Margins](checks/switch.txt) |
| 24 | [collisions.py](checks/collisions.py) | Finite checks of sharp collision bounds and of a code with variable-length spellings. [Counts](checks/collisions.txt) |
| 24 | [runs.py](checks/runs.py) | Exhaustive normal forms, biased fibre masses and finite entropy identities through length seven, using rational coefficients on logs of primes. [Counts](checks/runs.txt) |
| 24 | [entropy.py](checks/entropy.py) | Forward carry probabilities, entropy rate and the dimension budget for a gauge upper bound. [Enclosures](checks/entropy.txt) |
| 24 | [loss.py](checks/loss.py) | A second computation from two geometric runs using an independent series for logarithms. [Digits](checks/loss.txt) |

The last two computations do not prove a Hausdorff dimension lower bound. The three critical parameters in Section 23 do not imply the additional information equalities used in the conditional phase description.

## License

[MIT](LICENSE) for the proof and verification package. External dependencies retain their respective licenses.
