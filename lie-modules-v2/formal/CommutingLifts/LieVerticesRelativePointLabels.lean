module
public import CommutingLifts.LieVerticesRelativeRankZero

/-!
# At the full direction the coset labels are the original points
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


abbrev full (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] :=
  (⊤ : Submodule (ZMod p) V)

def pointLabel (v : V) : Labels p (full p V) :=
  ⟨⟨⊥,isCompl_top_bot⟩,(⊥ : Submodule (ZMod p) V).mkQ v⟩

def pointLabels (V : Type) [AddCommGroup V] [Module (ZMod p) V] :
    V ≃ Labels p (full p V) :=
  Equiv.ofBijective (pointLabel p) (by
    constructor
    · intro x y he
      have hq : (⊥ : Submodule (ZMod p) V).mkQ x = (⊥ : Submodule (ZMod p) V).mkQ y := by
        simpa only [pointLabel,Sigma.mk.injEq,heq_eq_eq,true_and] using he
      rw [← sub_eq_zero,← map_sub,Origin.code_zero,Submodule.mem_bot,sub_eq_zero] at hq
      exact hq
    · rintro ⟨⟨H,h⟩,q⟩
      have hh : H = ⊥ := by simpa only [full,top_inf_eq] using h.inf_eq_bot
      subst H
      obtain ⟨v,hv⟩ := (⊥ : Submodule (ZMod p) V).mkQ_surjective q
      exact ⟨v,by subst q; rfl⟩)

def groupLabels (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move) :
    G ≃ Labels p (full p V) :=
  (Equiv.ofBijective s.move hs).trans (pointLabels p V)

theorem groupLabels_at (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move) (g : G) :
    groupLabels p s hs g = pointLabel p (s.move g) := rfl

theorem groupLabels_shift (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move)
    (g b : G) :
    shiftLabel p (full p V) (s.move g⁻¹) (groupLabels p s hs b) =
      groupLabels p s hs (g⁻¹ * b) := by
  rw [groupLabels_at,groupLabels_at,s.add,add_comm]
  unfold pointLabel
  rw [map_add]
  rfl

end Affine

end
end CommutingLifts.LieVertices.Relative
