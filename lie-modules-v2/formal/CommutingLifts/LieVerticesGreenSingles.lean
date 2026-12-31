module
public import CommutingLifts.LieVerticesGreenOnce
public import CommutingLifts.LieVerticesGreenPair

/-!
# Transport uniqueness back from the ambient algebra to the restricted module.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green

variable {G A B : Type} [Group G] (H : Subgroup G) [Ring A] [MulSemiringAction G A]
    [Ring B] [MulSemiringAction H B]
    (φ : B ≃+* A) (hφ : ∀ (g : H) b, φ (g • b) = g.val • φ b)

local notation "Φ" => fixedTransport H φ hφ

variable [Fintype H] [StablePowers A] [StablePowers B]
    (Q : Subgroup H)

theorem pull_singles (x y : invariantRing H B)
    (d : Singles Q (Φ x) (Φ y)) : Singles Q x y := by
  intro ι f z
  obtain ⟨i,hi,hk⟩ := d (z.map (Φ))
  have h : Same (Φ (z.p i)) (Φ y) := hi
  have h' := h.map (Φ).symm.toRingHom
  change Same ((Φ).symm (Φ (z.p i))) ((Φ).symm (Φ y)) at h'
  rw [(Φ).symm_apply_apply,(Φ).symm_apply_apply] at h'
  exact ⟨i,h',fun k => (send_vertex H φ hφ Q _ (z.prim k)).symm.trans (hk k)⟩

end Green

end LieVertices

end
end CommutingLifts
