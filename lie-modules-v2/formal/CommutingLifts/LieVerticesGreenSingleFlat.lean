module
public import CommutingLifts.LieVerticesGreenFibre

/-!
# A transitive translation action fixes only the two-endpoint affine flag.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Equiv
open Flags Flags.Symmetry
open scoped Flags.Symmetry
namespace Green

def ends (D : Type) [Lattice D] [BoundedOrder D] : Full D :=
  ⟨{⊥,⊤},by
    refine ⟨by simp,by simp,fun _ _ => ⟨bot_le,le_top⟩,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) _ (rfl|rfl) <;> simp⟩

theorem fixed_ends {D G : Type} [Lattice D] [BoundedOrder D] [Group G] [Symmetry G D]
    (g : G) : g • ends D = ends D := by
  rw [fixes_flag]
  intro i hi
  change i ∈ ({⊥,⊤} : Finset D) at hi
  rw [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact (relabel g).map_bot
  · exact (relabel g).map_top

theorem flat_end {G V R : Type} [Group G] [AddCommGroup V] [Field R] [Module R V]
    (s : Flat.Shift G V) (hs : Function.Surjective s.move) :
    letI := s.symmetry R
    ∀ v : Full (AffineSubspace R V), (∀ g : G, g • v = v) →
      v = ends (AffineSubspace R V) := by
  let := s.symmetry R
  intro v hv
  apply Subtype.ext
  ext A
  change A ∈ v.val ↔ A ∈ ({⊥,⊤} : Finset (AffineSubspace R V))
  rw [mem_insert,mem_singleton]
  constructor
  · intro hA
    rcases A.eq_bot_or_nonempty with h|⟨x,hx⟩
    · exact Or.inl h
    right
    apply top_unique
    intro y _
    obtain ⟨g,hg⟩ := hs (y-x)
    have eq : Flat.Shift.translate R (s.move g) A = A :=
      (fixes_flag g v).mp (hv g) A hA
    rw [← eq,Flat.Shift.mem_translate,hg,sub_sub_cancel]
    exact hx
  · rintro (rfl|rfl)
    · exact v.property.first
    · exact v.property.last

end Green

end LieVertices

end
end CommutingLifts
