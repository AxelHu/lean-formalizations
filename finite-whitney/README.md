# Finite distance tests for smooth Whitney extension

These files prove parts of the argument on polynomial samples, the one-dimensional estimates, the deletion criterion and the general labelled problem. The namespace is FiniteWhitney. The statements use the scale and dimension parameters explicitly. A verifier and an import file are included.

## Reproducing the checks

Use Lean 4.29.0. The directory supplied to the following command should be a Lake project with the pinned dependencies already built in its .lake/packages directory. Its own modules are excluded.

```sh
python3 -B verify.py /path/to/project
```

[verify.py](verify.py) checks the revisions and tracked state of nine dependencies, builds the 43 proof modules in a fresh temporary directory with warnings treated as errors, runs [Routes](Routes.lean) and invokes leanchecker on all 43. Routes prints the types and axiom dependencies of 177 named results. Its independent scan visits the local declarations, including generated proof constants. Only propext, Classical.choice and Quot.sound are allowed.

## Polynomial observations

* [FWResidual](FWResidual.lean), [FWTrace](FWTrace.lean), [FWEigen](FWEigen.lean) and [FWDeterminant](FWDeterminant.lean) give both directions of the estimates relating low coordinate recovery to the doubled determinant. The variable δ in the Gram matrix is the noise variance, the square of the parameter ρ of Section 4.
* [FWMonomials](FWMonomials.lean) indexes actual commutative monomials by symmetric powers, evaluates their cardinality and proves the normalized feature identity. [FWDistances](FWDistances.lean) specializes to distance matrices. [FWVolume](FWVolume.lean), [FWCost](FWCost.lean) and [FWCertificate](FWCertificate.lean) prove selection from a nonempty compact set and the converse bounds. The two final entries are select_certificate and certificate_norming.
* [FWTubes](FWTubes.lean) and [FWPower](FWPower.lean) prove the domain and exponent bookkeeping of the comparison argument in metric spaces. The one-step comparison and the initial analytic bounds are hypotheses. The Ohsawa–Takegoshi step and the applications to covering numbers are on paper.

## The line and growth of Markov factors

* [FWScore](FWScore.lean), [FWExtremal](FWExtremal.lean), [FWThreshold](FWThreshold.lean) and [FWReading](FWReading.lean) construct extremal sets and remove multiplicative slack from the products. The polynomial reading is stated on a compact patch with a degree cap. It is the consequence of the local estimate in Section 3 needed for this part of Section 5.
* [FWDepth](FWDepth.lean), [FWPotential](FWPotential.lean), [FWCluster](FWCluster.lean), [FWIterate](FWIterate.lean) and [FWDenominator](FWDenominator.lean) transfer the clipped log distances and obtain a product lower bound. [FWFekete](FWFekete.lean), [FWLagrange](FWLagrange.lean) and [FWGrowth](FWGrowth.lean) derive a first-derivative bound. The combined theorem markov_of_reading in [FWChain](FWChain.lean) takes an infinite compact subset of the line of diameter at most exp(−1) and UniformLocalReading. It proves the bound for each real exponent g greater than one, including the displayed polynomial prefactor in the Lean statement. The all-orders observation in the text is stronger than this formal first-derivative statement.
* [FWPeak](FWPeak.lean), [FWChebyshev](FWChebyshev.lean), [FWReflection](FWReflection.lean), [FWBernstein](FWBernstein.lean) and [FWEscape](FWEscape.lean) include the degree-sensitive estimates on the interval and the translation to a point of contact. Theorem uniform_amplification in [FWAmplify](FWAmplify.lean) treats a jointly continuous family of univariate polynomials on a compact parameter set. It constructs a single translate, normalization and composition with the bound 32. Using the family of restrictions to parallel lines and passing to a supremum are explained in Section 12.

## Multiplicities and skipped orders

* [FWDivided](FWDivided.lean) defines a divided difference by a polynomial remainder at a multiset, including repeated sites. [FWTrim](FWTrim.lean) proves the upper estimate with the binomial coefficient. The lower identity in the files uses a polynomial multiplier. The smooth multiplier, cutoffs and interpolation in the smooth quotient spaces are treated in the paper.
* [FWEnvelope](FWEnvelope.lean) and [FWSwing](FWSwing.lean) prove the relative error bound and the lower estimate for concentrating several roots at the center. [FWReplace](FWReplace.lean), [FWCentral](FWCentral.lean) and [FWProbe](FWProbe.lean) verify the two cases of the companion upper estimate. Theorem probe_estimates uses the same root product for the two estimates. The price U is given as an upper bound on all permitted deletions. The set Z specifies the sites where the multiplicity budget is finite.
* [FWSorted](FWSorted.lean) and [FWLastGap](FWLastGap.lean) prove the finite scale argument in Section 20. Theorem DistanceTail.uniform_price assumes the comparison at separated cuts, expressed using any nonnegative x with x raised to 2n no larger than the retained product. The conclusion uses the exact power 2n(L+1) of the chosen scale. The smooth interpolation bound giving the comparison and the converse construction on isolated groups remain on paper.

## Different closed sets for different derivatives

* [FWPairing](FWPairing.lean) proves simultaneous realization from a quadratic bound on an arbitrary algebraic demand space, using Hilbert space duality. [FWUniform](FWUniform.lean) obtains one truncation on an entire finite-dimensional space from increasing pointwise norm approximations. Its proof works with a noninjective limit map.
* [FWVariational](FWVariational.lean) proves the variational formula and order reversal for positive definite matrices. [FWLabels](FWLabels.lean) proves the Kronecker factorization and labelledTest_iff for the simultaneous finite matrix inequality, with row-first indexing. The choice of rapid weights, their removal, and the reconstruction of an operator on smooth functions are given in Sections 22–24.

The files do not define all the smooth spaces or prove all the extension theorems. The passage to the finite hypotheses, examples, compactness arguments for smooth functions and external results are identified in the text. No unproved analytic input is declared as a local axiom.
