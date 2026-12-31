module
public import CommutingLifts.LieVerticesRelativeMaximal
public import CommutingLifts.LieVerticesRelativeDual

/-!
# Maximal flags in the actual relative building and its truncation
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


/-- The literal open-interval convention for the relative building.
The dual on the list changes only the order of the subspaces. -/
def Face (D : Submodule K V) (a : List (Space K V)) :=
  (a.map ofDual).Pairwise (· > ·) ∧
    ∀ x ∈ a, ⊥ < ofDual x ∧ ofDual x < ⊤ ∧ ofDual x ⊔ D = ⊤

/-- Remove the smallest possible dimension. When D is the whole
space, the size restriction simply removes zero. -/
def DeletedFace (D : Submodule K V) (a : List (Space K V)) :=
  Face D a ∧ ∀ x ∈ a, finrank K V - finrank K D < finrank K ↥(ofDual x)

theorem face_iff (hd : D ≠ ⊤) :
    Face D a ↔ Simplex ⊤ (toDual D) 0 ⊥ a := by
  rw [Face,List.pairwise_map]
  constructor
  · rintro ⟨ha,hx⟩
    refine ⟨ha,fun z hz => (hx z hz).2.1,?_⟩
    intro z hz
    have h : z ⊓ toDual D = ⊥ := (hx z hz).2.2
    refine ⟨le_top,h,?_⟩
    have he := Geometry.modular z (toDual D)
    rw [h,Geometry.zero] at he
    have := dim_le (le_top : z ⊔ toDual D ≤ ⊤)
    omega
  · intro ha
    refine ⟨ha.strict,?_⟩
    intro z hz
    have he : ofDual z ⊔ D = ⊤ := (ha.valid z hz).good
    refine ⟨bot_lt_iff_ne_bot.mpr ?_,ha.above z hz,he⟩
    intro hh
    rw [hh,bot_sup_eq] at he
    exact hd he

theorem deleted_iff : DeletedFace D a ↔ Simplex ⊤ (toDual D) 1 ⊥ a := by
  rw [DeletedFace,Face,List.pairwise_map]
  have hl (z : Space K V) :
      dim z + dim (toDual D) + 1 ≤ dim (⊤ : Space K V) ↔
        finrank K V - finrank K D < finrank K ↥(ofDual z) := by
    rw [dim_top,dual_dim]
    have h := dim_add (ofDual z)
    change finrank K ↥(ofDual z) + dim z = _ at h
    omega
  constructor
  · rintro ⟨⟨ha,hx⟩,hr⟩
    exact ⟨ha,fun z hz => (hx z hz).2.1,
      fun z hz => ⟨le_top,(hx z hz).2.2,(hl z).mpr (hr z hz)⟩⟩
  · intro ha
    have ht (z : Space K V) (hz : z ∈ a) := (hl z).mp (ha.valid z hz).bound
    refine ⟨⟨ha.strict,?_⟩,ht⟩
    intro z hz
    refine ⟨bot_lt_iff_ne_bot.mpr ?_,ha.above z hz,(ha.valid z hz).good⟩
    intro hh
    have := ht z hz
    rw [hh,finrank_bot] at this
    omega

theorem maximal_face (hd : D ≠ ⊤) :
    Chamber ⊤ (toDual D) a ↔ Face D a ∧ ∀ b, a.Sublist b → Face D b → a = b := by
  simp_rw [face_iff hd]
  exact (maximal_chamber le_top).symm

theorem maximal_deleted (hd : D ≠ ⊥) :
    Short ⊤ (toDual D) a ↔
      DeletedFace D a ∧ ∀ b, a.Sublist b → DeletedFace D b → a = b := by
  simp_rw [deleted_iff]
  exact (maximal_short (Y := toDual D) (E := ⊤) (bot_lt_iff_ne_bot.mpr hd)).symm

theorem deleted_length (ha : Short ⊤ (toDual D) a) : a.length + 1 = finrank K D := by
  have := ha.length
  rw [dim_top] at this
  have := dim_add D
  omega

end Primal

end
end CommutingLifts.LieVertices.Relative
