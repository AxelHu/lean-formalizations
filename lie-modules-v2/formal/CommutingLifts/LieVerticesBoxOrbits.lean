module
public import CommutingLifts.LieVerticesBoxFlags

/-!
# Local dimensions in homological grading for a free action
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction
namespace Flags
open Symmetry
open scoped Boolean Partition

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
  (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {P : Subgroup G} (gp : IsPGroup p P)

include gp in
theorem Boolean.orbits :
    (up G (Set X) K).At P (-(Fintype.card (Partition.Index P X) : ℤ)) := by
  obtain ⟨a,h⟩ := Boolean.top (X := X) P
  rw [Nat.card_eq_fintype_card] at h
  exact co_degree K gp a h

open Partition
include gp in
theorem Partition.orbits [Finite G] (x : X) (free : ∀ (g : G) (y : X), g • y = y → g = 1) :
    (up G (Setoid X) K).At P
      (-((Fintype.card (Index P X) : ℤ) - 1 + Nat.log p (Nat.card P))) := by
  obtain ⟨a,h,_⟩ := fixed_rule gp x
  have hz : stabilizer P x = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    exact Subtype.ext (free g.val x hg)
  rw [degree,hz,Chart.rank,Subgroup.index_bot] at h
  exact co_degree K gp a h

open Flat.Shift
namespace Flat.Shift

variable {V : Type} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (s : Shift G V)

include gp in
theorem chains_at [Finite G] (h : Function.Bijective s.move) :
    letI := s.symmetry (ZMod p)
    (down G (AffineSubspace (ZMod p) V) K).At P
      ((height p G : ℤ) - height p P + 1) := by
  let := s.symmetry (ZMod p)
  obtain ⟨a,ha⟩ := s.fixed_degree (ZMod p) P
  have hle : height p P ≤ height p G :=
    Nat.log_mono_right (Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective (p := (· ∈ P))))
  rw [s.shift_codim P h,Nat.cast_sub hle] at ha
  exact chain_degree K gp a ha

end Flat.Shift
end Flags

end LieVertices

end
end CommutingLifts
