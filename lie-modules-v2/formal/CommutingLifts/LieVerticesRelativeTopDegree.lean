module
public import CommutingLifts.LieVerticesRelativeDeletionColumn

/-!
# Relative and truncated cycles in their actual simplicial degrees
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


theorem face_bound (hd : D ≠ ⊤) (ha : Face D a) : a.length ≤ finrank K D := by
  have hb := ((face_iff hd).mp ha).bound ⟨bot_le,by simp,by
    simpa [Geometry.zero] using dim_le (le_top : toDual D ≤ ⊤)⟩
  rw [Geometry.zero,dim_top] at hb
  have := dim_add D
  omega

theorem deleted_bound (hd : D ≠ ⊥) (ha : DeletedFace D a) :
    a.length + 1 ≤ finrank K D := by
  have hy : toDual D < ⊤ := bot_lt_iff_ne_bot.mpr hd
  have hb := (deleted_iff.mp ha).bound ⟨bot_le,by simp,by
    simpa [Geometry.zero] using Geometry.mono hy⟩
  rw [Geometry.zero,dim_top] at hb
  have := dim_add D
  omega

theorem chamber_degree (hd : D ≠ ⊤) :
    Chamber ⊤ (toDual D) a ↔ Face D a ∧ a.length = finrank K D := by
  rw [face_iff hd,chamber_iff_simplex,dim_top]
  have := dim_add D
  exact and_congr_right fun _ => by omega

theorem short_degree (hd : D ≠ ⊥) :
    Short ⊤ (toDual D) a ↔ DeletedFace D a ∧ a.length = finrank K D - 1 := by
  rw [deleted_iff,short_iff_simplex,dim_top]
  have hp := Geometry.mono (show toDual D < ⊤ from bot_lt_iff_ne_bot.mpr hd)
  rw [dim_top] at hp
  have := dim_add D
  exact and_congr_right fun _ => by omega

variable [Fintype (Space K V)] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

omit [FiniteDimensional K V] [Fintype (Space K V)] in
theorem face_strict (ha : Face D a) : a.Pairwise (· < ·) := by
  have hh := ha.1
  rw [List.pairwise_map] at hh
  exact hh

theorem relative_cycle (hd : D ≠ ⊤) {f : List (Space K V) → R} :
    f ∈ relative R D ↔
      (∀ ⦃a⦄, f a ≠ 0 → Face D a ∧ a.length = finrank K D) ∧ deletion f = 0 := by
  change Cycle ⊤ (toDual D) f ↔ _
  rw [cycle_deletion]
  simp_rw [OnFlags,chamber_degree hd]

theorem deleted_cycle (hd : D ≠ ⊥) {f : List (Space K V) → A} :
    f ∈ truncated R A ⊤ (toDual D) ↔
      (∀ ⦃a⦄, f a ≠ 0 → DeletedFace D a ∧ a.length = finrank K D - 1) ∧ deletion f = 0 := by
  change ShortCycle ⊤ (toDual D) f ↔ _
  rw [short_deletion]
  simp_rw [short_degree hd]

end Primal

end
end CommutingLifts.LieVertices.Relative
