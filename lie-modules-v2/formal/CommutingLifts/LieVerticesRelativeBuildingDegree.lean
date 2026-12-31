module
public import CommutingLifts.LieVerticesRelativeConcentration
public import CommutingLifts.LieVerticesRelativeDimension

/-!
# The ordinary relative building is free in its only possible reduced degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {D : Submodule K V} {a : List (Space K V)}


open Simplicial

variable [Fintype (Space K V)] (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]

theorem off_degree (hd : D ≠ ⊤) {n : ℕ} (hn : n ≠ finrank K D) :
    cycles R A (Face D) n = boundaries R A (Face D) n := by
  rcases lt_or_gt_of_ne hn with h|h
  · have he : Face D = Simplex ⊤ (toDual D) 0 ⊥ :=
      funext fun _ => propext (face_iff hd)
    rw [he]
    apply lower_exact R A le_top
    rw [dim_top]
    have := dim_add D
    omega
  refine le_antisymm ?_ ((face_ordered D).boundaries_le _ _ _)
  rintro f ⟨hf,_⟩
  have he : f = 0 := by
    funext a
    by_contra hn
    obtain ⟨ha,hl⟩ := hf hn
    have := face_bound hd ha
    omega
  rw [he]
  exact Submodule.zero_mem _

theorem building_vanish (hd : D ≠ ⊤) {n : ℕ} (hn : n ≠ finrank K D)
    (x : reduced R A (Face D) n) : x = 0 := by
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change f.val ∈ boundaries R A (Face D) n
  rw [← off_degree R A hd hn]
  exact f.property

def buildingCoords (hd : D ≠ ⊤) (d : Frame (⊤ : Space K V) (toDual D)) :
    reduced R R (Face D) (finrank K D) ≃ₗ[R] (d.Index → R) :=
  (buildingHomology R hd).trans (d.coords R R)

theorem building_free (hd : D ≠ ⊤) :
    Module.Free R (reduced R R (Face D) (finrank K D)) := by
  obtain ⟨d⟩ := Frame.exists_frame (le_top : toDual D ≤ ⊤)
  exact Module.Free.of_equiv (buildingCoords R hd d).symm

theorem building_finite (hd : D ≠ ⊤) :
    Module.Finite R (reduced R R (Face D) (finrank K D)) := by
  obtain ⟨d⟩ := Frame.exists_frame (le_top : toDual D ≤ ⊤)
  exact Module.Finite.equiv (buildingCoords R hd d).symm

theorem building_rank [Fintype K] [Nontrivial R] (hd : D ≠ ⊤) :
    finrank R (reduced R R (Face D) (finrank K D)) =
      ∏ j ∈ Ico (finrank K V - finrank K D) (finrank K V), (Fintype.card K ^ j - 1) :=
  (buildingHomology R hd).finrank_eq.trans (relative_rank R D)

end Primal

end
end CommutingLifts.LieVertices.Relative
