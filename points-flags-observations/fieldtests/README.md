# Fixed reports and moving histories

Start with [the physical chart](FieldTrials/Charts.lean#L29) and [the clocks](FieldTrials/Clocks.lean#L37). Use [interchange](FieldTrials/Exchange.lean#L78) to switch a conditioning label, [at_prefix](FieldTrials/Prefix.lean#L78) for the sampled path, and [add_step](FieldTrials/Gain.lean#L130) to include a decodable test. The [passage theorem](FieldTrials/Passage.lean#L60) has two conclusions for the physical chain, an individual signed inequality and an absolute sum. See [from_steps](FieldTrials/Application.lean#L109) and [marked_gains](FieldTrials/Application.lean#L162) for the marked model.

The layer before this package proves a cardinality bound. Here the posterior used for a member of a random chain is always the posterior applied to that fixed member. The menu of possible experiments and the measurable retained sets are fixed before measuring errors.

## Reproduction

From this directory with Lean 4.29.0 on the path, run

```sh
python3 -B verify.py /path/to/entropy-and-tensors
```

Use the reference checkout with commit `718c7450b1c71325da75f55ed386fa8d35541c4d`, the nine pinned dependencies and their usual compiled files. The default builds all 516 local modules in a new temporary directory and replays them. Extra arguments may name compiled object roots for the 502 inherited modules. Reuse requires both source and object SHA-256 pins. The 14 FieldTrials modules are always compiled and replayed. [Routes](Routes.lean) checks the declarations of all local modules for unsafe declarations, local axioms and extra axiomatic dependencies, and prints the principal statements.
