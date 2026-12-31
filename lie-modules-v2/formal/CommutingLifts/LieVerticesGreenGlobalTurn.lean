module
public import CommutingLifts.LieVerticesGreenGlobal

/-!
# The common character survives on the left and cancels from the right action.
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

variable [Module (MonoidAlgebra K P) S] [IsScalarTower K (MonoidAlgebra K P) S]
    (χ : G →* K) (hs : ∀ u, χ u * χ u = 1)
    (he : ∀ p : P, FlagAction.read a.square e (cyclePerm (toPerm p) (a.hd p)) =
      χ p.val • act K P S p)

local notation "Ω" => globalMap a e χ hs he

theorem global_apply (x : (induced a).H) (g : G) :
    ((Ω) x).val g = χ g • coord a e g x := rfl

theorem conjugates (z : cycles (induced a).d) (x : (induced a).H) (g : G) :
    (FlagAction.read (induced a).square Ω z ((Ω) x)).val g =
      χ g • coord a e g (FlagAction.read (induced a).square (LinearEquiv.refl K _) z x) := by
  have h := read_change (induced a).square (LinearEquiv.refl K _) Ω z x
  exact congrArg (fun v : indSpace K P S => v.val g) h

theorem global_left (u : G) (v : indSpace K P S) :
    FlagAction.read (induced a).square Ω (cyclePerm (toPerm u) ((induced a).hd u)) v =
      χ u • Actual.shift u v := by
  obtain ⟨x,rfl⟩ := (Ω).surjective v
  apply Subtype.ext
  funext g
  rw [conjugates]
  change _ = χ u • ((Ω) x).val (u⁻¹*g)
  have h := coord_left a e u (u⁻¹*g) x
  rw [mul_inv_cancel_left] at h
  rw [global_apply,h,smul_smul,← map_mul,mul_inv_cancel_left]

theorem global_right {h : NormGroup P} (b : Turn h X)
    (hd : ∀ x y, a.d (b.τ x) (b.τ y) = a.d x y) (α : End K S)
    (ha : FlagAction.read a.square e (cyclePerm b.τ hd) = χ h.val • α)
    (v : indSpace K P S) (g : G) :
    (FlagAction.read (induced a).square Ω (b.globalCycle a hd) v).val g =
      α (v.val (g*h.val)) := by
  obtain ⟨x,rfl⟩ := (Ω).surjective v
  rw [conjugates,coord_right,ha,global_apply,LinearMap.smul_apply,smul_smul,← map_mul,
    map_smul]

end Cells
end Green

end LieVertices

end
end CommutingLifts
