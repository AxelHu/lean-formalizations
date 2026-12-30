# Local dimensions of a mixture of Lipschitz graphs

This is a standalone proof of the graph lemma in Section 13.6 of
*Exact products, dimension and recovery for real flags and self-affine
measures* (29 December version, Lemma 13.26). The proof uses Lean 4.29.0.

Read `DimensionLift.sample` in GraphDimension.lean. The point, base
point and parameter are random variables on one finite measure space.
The base has exact local dimension d almost surely. The joint law of
the base and parameter is absolutely continuous with respect to the
product of their laws. The graphs are measurable sections of a
contraction with measurable, possibly unbounded, Lipschitz bounds.
Only the representation of the random point by a graph is required
almost surely. The Besicovitch covering hypothesis on the ambient
space holds, in particular, in Euclidean spaces.

At almost every original sample the lower and upper local dimensions
of the point law are d plus the respective local dimensions of the
regular conditional law of the point given the base. The two
identities in `LogAddition` are stated by their cuts. For every
real t the lower limit is at least d+t exactly when the conditional
lower limit is at least t, and likewise for upper limits at most d+t
and t. This also describes an infinite upper limit. For an ordinary
limit see `LogAddition.at_value`. The ratio uses natural logarithms
of closed ball masses and radii tending to zero through positive values.

* LocalOrders.lean proves the scale comparisons and explicitly
  identifies power bounds with logarithmic limits.
* GraphMeasures.lean compares balls in an independent experiment,
  applies differentiation on a common part of two measures, proves
  measurability using rational scales and identifies the conditional
  law at the point.
* GraphDimension.lean combines these on the actual law. Its kernel
  formulation `graph_addition` also permits a reference distribution
  on the parameters different from their marginal.

In the application, constructing the two quotients of a random affine
product, obtaining the base dimension, verifying absolute continuity
and constructing the sections at the first prefix of stable rank
are separate arguments in the manuscript. This package has no
dependency on the earlier monograph.

For a source check and kernel replay run the following with Lean and
leanchecker 4.29.0 on PATH, Python 3.10 or later, and an existing
entropy-and-tensors checkout with the nine dependencies of
718c7450b1c71325da75f55ed386fa8d35541c4d and their build products.

```sh
python3 -B verify.py /path/to/entropy-and-tensors
```

The verifier checks revisions and hashes, compiles in an empty
temporary directory, inspects the axioms and local proof dependencies
and replays all three modules. The checkout contributes only the
locked upstream dependencies.
