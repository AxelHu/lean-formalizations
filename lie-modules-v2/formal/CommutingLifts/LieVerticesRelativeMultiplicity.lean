module
public import CommutingLifts.LieVerticesRelativeBlocks
public import CommutingLifts.LieVerticesRelativeDimension

/-!
# One orbit per complement, one complement per quotient point in cardinality
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]


omit [FiniteDimensional K V] in
theorem inside_dimension (h : U ≤ m.plane) : finrank K (m.inside U) = finrank K U :=
  (Submodule.comapSubtypeEquivOfLe h).finrank_eq

def complementsEquiv (h : U ≤ m.plane) (hu : finrank K U = 1) :
    m.Complements U ≃ Sections (⊤ : Space K m.plane) (toDual (m.inside U)) :=
  (OrderDual.toDual : Submodule K m.plane ≃ Space K m.plane).subtypeEquiv (by
    intro X
    exact (point_complement ((m.inside_dimension h).trans hu)).symm)

theorem complement_count [Fintype K] (h : U ≤ m.plane) (hu : finrank K U = 1) :
    Nat.card (m.Complements U) = Nat.card (m.plane ⧸ m.inside U) := by
  let : Finite (m.plane ⧸ m.inside U) := Module.finite_of_finite K
  let := Fintype.ofFinite (m.plane ⧸ m.inside U)
  rw [Nat.card_congr (m.complementsEquiv h hu),count (cut_of_line ((m.inside_dimension h).trans hu)),
    dual_dim,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := K) (V := m.plane ⧸ m.inside U)]
  have := Submodule.finrank_quotient_add_finrank (m.inside U)
  congr 1
  omega

theorem orbit_count [Fintype K] (h : U ≤ m.plane) (hu : finrank K U = 1) (H : m.Complements U) :
    Nat.card (m.plane ⧸ H.val) = Fintype.card K := by
  rw [Nat.card_congr (Submodule.quotientEquivOfIsCompl _ _ H.property.symm).toEquiv,
    Nat.card_congr (Submodule.comapSubtypeEquivOfLe h).toEquiv,Vector.card,space_dim,hu,pow_one]

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
