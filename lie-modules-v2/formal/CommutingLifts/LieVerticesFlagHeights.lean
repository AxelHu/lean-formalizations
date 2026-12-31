module
public import CommutingLifts.LieVerticesSeamReduced

/-!
# Maximal flags and all their levels inside a bounded lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags.Ranked
variable {D : Type} [Lattice D] [BoundedOrder D] {r : D → ℕ} (hr : StrictMono r)

include hr

theorem level_eq {x : Full D} {i j : D} (hi : i ∈ x.val) (hj : j ∈ x.val)
    (h : r i = r j) : i = j := by
  by_contra hn
  rcases comparable x hi hj hn with h'|h'
  · exact (hr h').ne h
  · exact (hr h').ne h.symm

theorem image_card (x : Full D) : (x.val.image r).card = x.val.card :=
  card_image_of_injOn (fun _ hi _ hj => level_eq (x := x) hr hi hj)

theorem within (x : Full D) : x.val.image r ⊆ Finset.range (r ⊤ + 1) := by
  intro i hi
  obtain ⟨z,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.lt_succ_of_le (hr.monotone le_top))

theorem length_bound (x : Full D) : x.val.card ≤ r ⊤ + 1 := by
  simpa only [image_card hr,card_range] using card_le_card (within hr x)

theorem hit {x : Full D} (hx : x.val.card = r ⊤ + 1) (n : ℕ) (hn : n ≤ r ⊤) :
    ∃ i ∈ x.val, r i = n := by
  apply mem_image.mp
  rw [eq_of_subset_of_card_le (within hr x) (by rw [image_card hr,hx,card_range])]
  exact mem_range.mpr (Nat.lt_succ_of_le hn)

theorem bottom_step (zero : r ⊥ = 0) {x : Full D} {i : D} (hi : r i = 1) :
    position x.val i = 1 := by
  have ne : (⊥ : D) ≠ i := fun h => by rw [← h,zero] at hi; omega
  have h : x.val.filter (· < i) = {⊥} := by
    ext j
    rw [mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨_,hj⟩
      by_contra hn
      have := hr (bot_lt_iff_ne_bot.mpr hn)
      have := hr hj
      omega
    · rintro rfl
      exact ⟨x.property.first,bot_le.lt_of_ne ne⟩
  rw [position,h,card_singleton]

open Matrix

variable [Fintype D] (K : Type) [Field K]

def unitCycle (hr : StrictMono r) (x : Full D) (hx : x.val.card = r ⊤ + 1) :
    Cut.Z K (⊥ : D) ⊤ :=
  ⟨Pi.single x 1,by
    change Symmetry.mat D K *ᵥ Pi.single x 1 = 0
    rw [Matrix.mulVec_single]
    ext y
    have hn : Symmetry.mat D K y x = 0 := by
      by_contra hk
      have := ((incidence_ne K).mp (show incidence K y.val x.val ≠ 0 from hk)).card
      have := length_bound hr y
      omega
    simp [hn]⟩

end Flags.Ranked

end LieVertices

end
end CommutingLifts
