module
public import CommutingLifts.LieVerticesRelativeReindex

/-!
# Each actual complement and coset, in the original vector space
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]


abbrev Complements (U : Submodule (ZMod p) V) :=
  {H : Submodule (ZMod p) V // IsCompl U H}

abbrev Labels (U : Submodule (ZMod p) V) :=
  Σ H : Complements p U, V ⧸ H.val

theorem lift_inside (U : Submodule (ZMod p) V) :
    Submodule.orderIsoMapComap (parameter p V) U =
      (standard (ZMod p) V).inside (direction p U) := by
  ext v
  obtain ⟨w,rfl⟩ := (parameter p V).surjective v
  change parameter p V w ∈ U.map (parameter p V).toLinearMap ↔ _
  rw [parameter_mem,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

def liftComplements (U : Submodule (ZMod p) V) :
    Complements p U ≃ (standard (ZMod p) V).Complements (direction p U) :=
  (Submodule.orderIsoMapComap (parameter p V)).toEquiv.subtypeEquiv (by
    intro H
    let e := Submodule.orderIsoMapComap (parameter p V)
    change IsCompl U H ↔ IsCompl ((standard (ZMod p) V).inside (direction p U)) (e H)
    rw [← lift_inside]
    exact e.isCompl_iff)

def liftQuotient {U : Submodule (ZMod p) V} (H : Complements p U) :
    (V ⧸ H.val) ≃ₗ[ZMod p] ((standard (ZMod p) V).plane ⧸ (liftComplements p U H).val) :=
  Submodule.Quotient.equiv H.val _ (parameter p V) rfl

theorem liftQuotient_at {U : Submodule (ZMod p) V} (H : Complements p U) (v : V) :
    liftQuotient p H (H.val.mkQ v) =
      (liftComplements p U H).val.mkQ (parameter p V v) := rfl

def liftLabels (U : Submodule (ZMod p) V) :
    Labels p U ≃ (standard (ZMod p) V).Labels (direction p U) :=
  Equiv.sigmaCongr (liftComplements p U) (fun H => (liftQuotient p H).toEquiv)

def shiftLabel (U : Submodule (ZMod p) V) (v : V) : Equiv.Perm (Labels p U) where
  toFun c := ⟨c.1,c.2 + c.1.val.mkQ v⟩
  invFun c := ⟨c.1,c.2 - c.1.val.mkQ v⟩
  left_inv c := by simp
  right_inv c := by simp

theorem liftLabels_shift (U : Submodule (ZMod p) V) (v : V) (c : Labels p U) :
    liftLabels p U (shiftLabel p U v c) =
      (standard (ZMod p) V).shiftLabel (direction p U) (parameter p V v) (liftLabels p U c) := by
  rcases c with ⟨H,q⟩
  change (⟨liftComplements p U H,liftQuotient p H (q + H.val.mkQ v)⟩ :
    (standard (ZMod p) V).Labels (direction p U)) = _
  rw [map_add,liftQuotient_at]
  rfl

open scoped Flags.Flat.Shift
variable [Finite V]

theorem complement_count (U : Submodule (ZMod p) V) (hu : finrank (ZMod p) U = 1) :
    Nat.card (Complements p U) = Nat.card (V ⧸ U) := by
  rw [Nat.card_congr (liftComplements p U),
    (standard (ZMod p) V).complement_count (into_plane p U) ((direction_dim p U).trans hu)]
  exact Nat.card_congr (Submodule.Quotient.equiv U _ (parameter p V) (lift_inside p U)).symm.toEquiv

end Affine

end
end CommutingLifts.LieVertices.Relative
