module
public import CommutingLifts.LieVerticesGreenTurnFixed
public import CommutingLifts.LieVerticesGreenGlobalTurn

/-!
# The fixed induced space as an honest regular representation, with evaluations.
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

local notation "T₀" => (⊤ : Subgroup P)
local notation "F" => fixedPoints (⊤ : Subgroup P) X
local notation "Z" => fixedPoints P (Cell P X)

variable [Fintype G] [Fintype X] [Field K] [DecidableEq X] (a : Box.System P K X)
    {p : ℕ} [Fact p.Prime] [CharP K p] (gp : IsPGroup p P)
    [Fintype (Weyl P)] (m : Homology (lin (restriction (⊤ : Subgroup P) a.d)) ≃ₗ[K] K)

def fixedBlocks : Blocks (restriction P (induced a).d) (fun _ : Weyl P => restriction T₀ a.d) where
  e := marks
  same w x y := by
    change (if ((fixedEquiv P).symm w).val = ((fixedEquiv P).symm w).val then
      a.d x.val y.val else 0) = a.d x.val y.val
    exact ite_eq_left rfl
  off w v hw x y := by
    change (if ((fixedEquiv P).symm w).val = ((fixedEquiv P).symm v).val then
      a.d x.val y.val else 0) = 0
    exact ite_eq_right (fun h => hw ((fixedEquiv P).symm.injective (Subtype.ext h)))

def localMap : Homology (lin (restriction P (induced a).d)) ≃ₗ[K] (Weyl P → K) :=
  Window.family (restricted_square gp (induced a).hd (induced a).square) (restricted_square (gp.to_subgroup T₀) a.hd a.square) m (fixedBlocks a)

theorem local_conjugates (z : cycles (restriction P (induced a).d)) (u : Homology (lin (restriction P (induced a).d))) :
    FlagAction.read (restricted_square gp (induced a).hd (induced a).square) (localMap a gp m) z (localMap a gp m u) =
      localMap a gp m (FlagAction.read (restricted_square gp (induced a).hd (induced a).square) (LinearEquiv.refl K _) z u) :=
  read_change (restricted_square gp (induced a).hd (induced a).square) (LinearEquiv.refl K _) (localMap a gp m) z u

theorem local_left (g : NormGroup P) (v : Weyl P → K) :
    FlagAction.read (restricted_square gp (induced a).hd (induced a).square) (localMap a gp m)
      (cyclePerm (localPerm _ g) (local_entries (induced a).hd g)) v =
        fun w => v ((toWeyl P g)⁻¹*w) := by
  obtain ⟨u,rfl⟩ := (localMap a gp m).surjective v
  rw [local_conjugates]
  funext w
  have he : cyclePerm (Equiv.refl F) (d := restriction T₀ a.d) (fun _ _ => rfl) = 1 := by
    apply Subtype.ext
    ext i j
    change (if i = j then (1 : K) else 0) = (1 : Matrix _ _ K) i j
    rw [Matrix.one_apply]
  have ht := (Window.one (fixedBlocks a) ((toWeyl P g)⁻¹*w)).transport (restricted_square gp (induced a).hd (induced a).square) (restricted_square (gp.to_subgroup T₀) a.hd a.square) m
    (Window.one (fixedBlocks a) w) (localPerm _ g) (Equiv.refl F)
    (local_entries (induced a).hd g) (fun _ _ => rfl) (fun x => by
      change localPerm _ g (denote ((toWeyl P g)⁻¹*w) x) = denote w x
      rw [denote_left,mul_inv_cancel_left]) u
  rw [he,map_one,one_apply_eq_self] at ht
  exact ht

end Cells
end Green

end LieVertices

end
end CommutingLifts
