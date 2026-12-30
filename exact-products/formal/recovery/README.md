# Inverse ambiguity and conditional information

Use Lean 4.29.0 with the mathlib dependency tree locked at entropy-and-tensors commit 718c7450b1c71325da75f55ed386fa8d35541c4d. Place the matching Lean binaries on PATH. From this directory, run

    python3 -B verify.py /path/to/entropy-and-tensors

The default verification uses a temporary build with the dependencies and no prior project objects. All project sources are included. Routes.lean checks the proof dependencies and audits the transitive axioms. A developer with a local verified predecessor may use --reuse followed by the directory with the pinned archive, log and object manifest. The verifier checks both sources and objects before accepting them. INVERSE_VERIFIED_OUTPUT can name a pre-existing empty directory for saving verified objects.

## Where to start

All new declarations are in FlagRecovery.Increments. Information and entropy in this archive use natural logarithms and the extended nonnegative reals.

* ReverseInformation.lean proves overlap for consecutive words, the limit inverse_sup for a target coded by the record and tape, and inverse_balance at every time. It requires a stationary law, the conditional restart in Realizes, a record updated in both directions across a letter, a forward target update and finite one-letter information. The alphabet may be standard Borel. The finite-block identity overlap uses neither coding nor finiteness. The supremum identity inverse_sup uses coding alone in addition to Realizes.
* AtomicInverses.lean proves inverse_iff for a measurable inverse update, and inverse_fibres for almost every conditional law. No rank or countability assumption on the alphabet is used in either one.
* RankIntercept.lean uses an iid tape and a measurable monoid action with Rank. Apply essential for a threshold k and block length m. Then sharp_offset gives the expectation bound, identifies the first passage on the original tape, proves the limiting inverse entropy and bounds its tail by the probability of still waiting times the initial information and the mean passage time. See tape_balance for the exact decomposition at time n. These are results about words. Interpreting a word as an exact product without loss of information is a separate step, subject to the conditions of monoid_gains.

Concordance.md gives the component file names. For the earlier results see the sections on conditional information and joint sampling in the manuscript. This package does not prove the sample likelihood theorem, the formula at a random stopping time for a non-invertible target or the dimension statements for singular maps.
