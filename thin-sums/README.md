# Smooth images of Cartesian powers of thin Cantor sets

These 29 modules cover parts of Sections 3, 7, 8 and 9. Each of the six entries below is reached from the same source tree. All names are relative to `ThinSums`. A guide to what is proved and what has to be supplied follows the reproduction instructions.

## Reproduction

Use Lean 4.29.0 and a Lake project containing the dependencies pinned in verify.py, already built under .lake/packages. From the directory containing this file run

```sh
python3 -B verify.py /path/to/project
```

The verifier checks all nine dependency revisions, uses a temporary source tree, imports no local project modules from the supplied project, builds each of the 29 proof modules with warnings treated as errors, loads Routes.lean for the declaration and axiom audit, and invokes leanchecker on all 29 modules. The dependencies themselves are reused. No published object file is needed.

## Section 3. Recovery, volume and normals

1. [TSGraphVolume](TSGraphVolume.lean). The predicate `FullColumns A σ` requires linear independence for every choice of columns Aᵢpᵢ with σpᵢ = 1. With a fixed u satisfying σu = 1, `full_iff_recovery` proves its equivalence over any infinite field with the existence of an order and linear rows reading the diagonal and vanishing on the required horizontal spaces. See [TSPivot](TSPivot.lean), [TSRecovery](TSRecovery.lean) and [TSLast](TSLast.lean). In the square case `some_last_block` gives Aᵢx = (σx) Aᵢu for one i and every x. For real scalars, `RecoveryOn.graph_volume` proves that the recovered map of parameters preserves product Lebesgue measure. It allows different graph functions in the different blocks and requires only the sum identities and measurability of the composed scalar readings on the whole real line. [TSShear](TSShear.lean) proves the measure statement for triangular shifts.
2. [TSCodimension](TSCodimension.lean). With a real inner product target of dimension one more than the number of columns, `calibrated_normal` starts with FullColumns and σu = 1. It constructs an alternating top form, the normals it defines, a common normalization, and a nonzero point z in their closure. The norm of z is the greatest lower bound and every allowed normal has scalar product ‖z‖² with z. The form can differ from Euclidean volume by a scalar. [TSDeterminant](TSDeterminant.lean) and [TSOrientation](TSOrientation.lean) obtain the form from triangular recovery. [TSNormalDensity](TSNormalDensity.lean), [TSNormalFoot](TSNormalFoot.lean) and [TSNormals](TSNormals.lean) prove density and find the foot without assuming the infimum is attained. Rescaling the form, identifying the projected volume with a scalar product and using the isodiametric inequality are paper steps. The rational computation in Corollary 3.6 is also on paper.

## Section 7. Quantitative inverse estimate

3. [TSReverse](TSReverse.lean). In `reverse_on_graph`, there are q+1 blocks, so the Lean variable q is the largest possible row rank starting from zero. The vector x is a tuple of graph increments, v is the image increment, and a can be the largest absolute parameter increment. Inputs are the row identities and uniform bounds on rows and their compositions, the Hölder estimate for each graph factor and the Taylor bound. The output gives uniform constants chosen before the order, derivative, increments and radius. It bounds a by C R^(β^q) and the Taylor error by a constant times R^((1+α)β^(q+1)), including at R = 0. [TSRows](TSRows.lean) derives the recursion, [TSBootstrap](TSBootstrap.lean) iterates it, and [TSAbsorb](TSAbsorb.lean) absorbs the higher power. Constructing the good pieces, the diameter quotient and both measure inequalities are paper proofs.

## Section 8. Strict gain for curved choices

4. [TSCertificate](TSCertificate.lean). For 0 < a ≤ 1/1000, `Cubic.witness` produces a compact subset of the parameter plane of area strictly greater than π/2 with all output squared norms at most one. It includes the lower bound four on every straight Gram determinant. The more precise `Cubic.parameter_area` uses the fourth harmonic and polar integration, through [TSCubic](TSCubic.lean), [TSDisc](TSDisc.lean), [TSAngle](TSAngle.lean) and [TSRadial](TSRadial.lean).
5. [TSVolumeGain](TSVolumeGain.lean). For 0 < a ≤ 1/1000000, `Homogeneous.volume_gain` proves the strict volume inequality in the variables (w,X,Y). The auxiliary factor W can be any proper second countable normed additive group with a σ-finite Borel measure finite on compact sets and positive on open sets. Take Euclidean space with Lebesgue measure for the paper. [TSHomogeneous](TSHomogeneous.lean) contains `split_formula`, the scaled Gram determinant bound and the scaling identity. [TSHomogeneousBound](TSHomogeneousBound.lean), [TSHarmonics](TSHarmonics.lean), [TSHomogeneousArea](TSHomogeneousArea.lean) and [TSSlice](TSSlice.lean) prove the polynomial and angular bounds, the two-dimensional area gain and strict improvement on each positive slice. The final factor 3/5 from changing to (x,y), the explicit all-order radial average and the insertion of these data into the Hausdorff quotient are paper calculations.

## Section 9. Cancellation

6. [TSFlat](TSFlat.lean). `square_cancellation` selects a block using only full columns, a normalized vector and the target dimension. It then bounds the contribution of that block to the linearized image for every two-sided ramp step and every change of variables with the stated errors. [TSRamp](TSRamp.lean) gives the exact slope and [TSCancel](TSCancel.lean) propagates the approximation errors. The shared offsets may differ by coordinate and the unselected coordinates can be arbitrarily close to the cut. No factor involving the large velocity multiplies the errors. The construction of the smooth approximants and the use of the bound to cover all images remain on paper.

## Scope

The Cantor construction, the full volume formula, the independent-block dimension result, the Fourier and real analytic assertions, and the existence of a single change of variables satisfying all the conclusions have no end-to-end Lean claim here. The finite estimates use their displayed hypotheses. [Routes](Routes.lean) lists the signatures and checks the dependencies of proof constants in these modules.
