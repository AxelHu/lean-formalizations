module

public import CommutingLifts.LieVerticesInducedCornerRange
public import CommutingLifts.LieVerticesBundleFunctions
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Coset coordinates and the rank of the induced projection
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)

/-- Coset coordinates in ordinary tensors, forgetting the group action. -/
def cosetEquiv : indSpace K H A.tensorRep.asModule ≃ₗ[K] (G ⧸ H → S ⊗[K] T) :=
  Bundle.evaluate.trans (LinearEquiv.piCongrRight fun _ => A.tensorRep.asModuleEquiv)

variable [Finite (G ⧸ H)]

/-- The dimension identity uses only finiteness of the coset space. -/
theorem induced_finrank :
    finrank K (indSpace K H A.tensorRep.asModule) = H.index * (finrank K S * finrank K T) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  let e := TensorProduct.piScalarRight K K (S ⊗[K] T) (G ⧸ H)
  rw [A.cosetEquiv.finrank_eq, ← e.finrank_eq, Module.finrank_tensorProduct, Module.finrank_pi,
    Module.finrank_tensorProduct, Subgroup.index_eq_card, Nat.card_eq_fintype_card, mul_comm]

variable [Fintype D] [DecidableEq D]

/-- The exact rank of the right-translation projection. -/
theorem range_finrank :
    finrank K A.proj.range = H.index * (finrank K S * finrank K T) :=
  A.rangeEquiv.finrank_eq.trans A.induced_finrank

omit [Finite (G ⧸ H)] in
/-- Equivalently, the rank is the number of left cosets times the dimension of the tensor. -/
theorem range_finrank_card [Fintype (G ⧸ H)] :
    finrank K A.proj.range = Fintype.card (G ⧸ H) * (finrank K S * finrank K T) := by
  rw [A.range_finrank, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end Data

end
end CommutingLifts.LieVertices.InducedCorner
