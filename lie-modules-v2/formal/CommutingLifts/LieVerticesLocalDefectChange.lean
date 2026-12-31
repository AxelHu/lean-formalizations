module
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Right exactness for the actual cokernel after change of scalars
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

variable (K : Type) [Field K] [Algebra R K]

def changedCokernel (F : Module.End R A) :
    K ⊗[R] (A ⧸ LinearMap.range F) ≃ₗ[K]
      (K ⊗[R] A) ⧸ LinearMap.range (F.baseChange K) := by
  rw [LinearMap.range_baseChange]
  exact TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := R) K R K F.range

variable [Module.Finite R A] [Module.Free R A]

theorem dimension [StrongRankCondition R] (F : Module.End R A) :
    finrank K (K ⊗[R] (A ⧸ LinearMap.range F)) +
      finrank K (LinearMap.range (F.baseChange K)) = finrank R A := by
  rw [(changedCokernel K F).finrank_eq,Submodule.finrank_quotient_add_finrank,
    Module.finrank_baseChange]

end
end CommutingLifts.LieVertices.LocalDefect
