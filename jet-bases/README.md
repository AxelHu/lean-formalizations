# The squaring sequence

The five Lean 4.29.0 modules prove the intrinsic obstruction in Section 2.3. The namespace is JetBases. The main theorem [no_value_lift_exp](JBObstruction.lean) concerns the sites exp(-2), exp(-4), exp(-8), ... and the origin. The preceding theorem no_finite_input works for all strictly positive sites at most 1/6 with each next site the square of its predecessor.

## What is proved

* [JBField](JBField.lean) defines jets as an array of factorial-normalized coefficients at the sites and at zero. BoundedAt is the full finite family of Taylor estimates against the origin through a specified order, including the order-zero bounds. Whitney means finite bounds at every order. The isolated values alone force the full origin sequence.
* [JBSeries](JBSeries.lean) proves a uniform coefficient envelope for growing products and a geometric tail estimate for exact polynomial Taylor coefficients.
* [JBWindows](JBWindows.lean) includes every root from the first site through the current one. It proves vanishing at the prescribed orders and a lower bound for the first surviving Taylor coefficient at the last root.
* [JBCut](JBCut.lean) removes every entry at the finitely many occupied sites. This preserves the Whitney estimates at each fixed stage and yields a small bound at a specified lower order.
* [JBObstruction](JBObstruction.lean) rules out a map on these arrays that preserves isolated values, gives equal outputs on data agreeing through a fixed order, and satisfies a degree-one estimate at each output order with arbitrary fixed loss. The hypotheses are required only on Whitney inputs. Additivity is unnecessary.

The argument on paper identifies the array seminorms with the usual Whitney topology for these sites, explains how a continuous linear operator would meet the bounds, and uses Vogt’s theorem for the implication from a Schauder basis. Those steps, the general window tests, the positive constructions and the curve are outside the Lean proof.

## Reproduction

With the pinned dependencies built under the .lake/packages directory of an existing Lake project, run the following command here.

```sh
python3 -B verify.py /path/to/project
```

[verify.py](verify.py) checks nine dependency revisions. It excludes the host project's own modules, compiles in an empty temporary tree with warnings as errors, runs [Routes](Routes.lean), and invokes leanchecker on each proof module. Routes checks 32 named results and audits all local constants. Only propext, Classical.choice and Quot.sound are permitted.
