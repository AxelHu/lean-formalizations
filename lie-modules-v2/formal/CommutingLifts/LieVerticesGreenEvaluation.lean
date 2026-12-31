module
public import CommutingLifts.LieVerticesGreenWindows
public import CommutingLifts.LieVerticesGreenCellTurn

/-!
# Translate the evaluation fibre before choosing representatives.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green
namespace Cells

variable {G X K : Type} [Group G] {P : Subgroup G} [MulAction P X]
open Bundle

variable [Fintype G] [Fintype X] [Field K] [DecidableEq X] (a : Box.System P K X)
    {S : Type} [AddCommGroup S] [Module K S] (e : a.H ≃ₗ[K] S)

local notation "D" => induced a

def atG (g : G) : Window (induced a).d a.d :=
  (Window.one (Bundle.big a) (g : G ⧸ P)).changed (toPerm (offset P g)) (a.hd _)

theorem atG_key (g : G) (x : X) : (atG a g).key x = position P g x := rfl

def coord (g : G) := (atG a g).eval (induced a).square a.square e

theorem coord_rep (i : G ⧸ P) (u : (induced a).H) :
    coord a e (rep i) u =
      Window.family (induced a).square a.square e (Bundle.big a) u i := by
  have h : atG a (rep i) = Window.one (Bundle.big a) i :=
    Window.equal (fun x => (atG_key a _ _).trans (position_rep i x))
  rw [coord,h]
  rfl

theorem coord_cell (g : G) (p : P) (u : (induced a).H) :
    coord a e (g*p.val) u =
      FlagAction.read a.square e (cyclePerm (toPerm p⁻¹) (a.hd p⁻¹)) (coord a e g u) := by
  have h : atG a (g*p.val) = (atG a g).changed (toPerm p⁻¹) (a.hd p⁻¹) := by
    apply Window.equal
    intro x
    change position P (g*p.val) x = position P g ((p⁻¹)⁻¹ • x)
    rw [position_mul,inv_inv]
  rw [coord,h]
  exact Window.change_eval (induced a).square a.square e (atG a g) _ _ u

theorem coord_left (s g : G) (u : (induced a).H) :
    coord a e (s*g) (FlagAction.read (induced a).square (LinearEquiv.refl K _)
      (cyclePerm (toPerm s) ((induced a).hd s)) u) = coord a e g u := by
  have q : cyclePerm (Equiv.refl X) (d := a.d) (fun _ _ => rfl) = 1 := by
    apply Subtype.ext
    ext i j
    change (if i = j then (1 : K) else 0) = (1 : Matrix X X K) i j
    rw [Matrix.one_apply]
  have h := (atG a g).transport (induced a).square a.square e (atG a (s*g)) (toPerm s)
    (Equiv.refl X) ((induced a).hd s) (fun _ _ => rfl)
    (fun x => (position_left s g x).symm) u
  rw [q,map_one,one_apply_eq_self] at h
  exact h

theorem coord_right {h : NormGroup P} (b : Turn h X)
    (hd : ∀ x y, a.d (b.τ x) (b.τ y) = a.d x y) (g : G) (u : (induced a).H) :
    coord a e g (FlagAction.read (induced a).square (LinearEquiv.refl K _)
      (b.globalCycle a hd) u) =
        FlagAction.read a.square e (cyclePerm b.τ hd) (coord a e (g*h.val) u) := by
  exact (atG a (g*h.val)).transport (induced a).square a.square e (atG a g) b.permute
    b.τ (b.preserves a hd) hd (fun x => by
      change b.send (position P (g*h.val) x) = position P g (b.τ x)
      rw [b.send_pos,mul_inv_cancel_right]) u

end Cells
end Green

end LieVertices

end
end CommutingLifts
