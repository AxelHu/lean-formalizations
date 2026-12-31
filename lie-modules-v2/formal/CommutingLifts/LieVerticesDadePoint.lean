module
public import CommutingLifts.LieVerticesDadeModels

/-!
# The unit for tensor products and the fixed line criterion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open scoped TensorProduct


namespace Space

variable {a b : Space G K} {s t : Subgroup G → ℤ}

def blank {w : X → ℤ} (n : ℤ) (d : Matrix X X K) (h : ∀ x, w x = n) :
    Morse.Matching w d n where
  up _ := False
  low i := i.val
  inj := Subtype.val_injective
  apart i := i.property.elim
  lead i := i.property.elim
  height _ := 0
  triangular i := i.property.elim
  degree i _ _ := h i

theorem line [DecidableEq X] (h : Nat.card X = 1)
    {w : X → ℤ} {d : Matrix X X K} (hs : Step w d) (hd : d*d = 0) :
    finrank K (Homology (lin d)) = 1 := by
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
  let c := blank (w x) d (fun i => congrArg w (hx i))
  have hc (i : X) : c.Critical i := ⟨id,fun j => j.property.elim⟩
  rw [(c.coords hs hd).finrank_eq,finrank_pi]
  exact Fintype.card_eq_one_iff.mpr ⟨⟨x,hc x⟩,fun y => Subtype.ext (hx y)⟩

def unit (G K : Type) [Group G] [Field K] : Box.System G K Unit where
  w _ := 0
  d := 0
  hw _ _ := rfl
  hd _ _ _ := rfl
  step _ _ _ := rfl
  square := zero_mul _

variable {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] (gp : IsPGroup p G)

include gp in
theorem start : (basic G K).Witness (fun _ => 0) := by
  let c := unit G K
  have hv : finrank K c.H = 1 := line (by simp) c.step c.square
  let u := LinearEquiv.ofFinrankEq K c.H ((finrank_self K).trans hv.symm)
  refine ⟨Unit,inferInstance,inferInstance,inferInstance,c,⟨u,fun g v =>
    line_fixed gp c.rep hv g (u v)⟩,?_,?_⟩
  · intro P
    exact (blank (w := fun _ => 0) 0 (restriction P c.d)
      (fun _ => rfl)).concentrated c.step_at
        (restricted_square (gp.to_subgroup P) c.hd c.square)
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨(),fun _ => rfl⟩,fun _ => Subsingleton.elim _ _⟩

end Space
end Dade

end LieVertices

end
end CommutingLifts
