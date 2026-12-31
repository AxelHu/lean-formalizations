module
public import CommutingLifts.LieVerticesGreenLocal
public import CommutingLifts.LieVerticesGreenAssemble

/-!
# A single fibre permutation yields a simultaneous global and local right translation.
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

variable {h : NormGroup P} (b : Turn h X)
    (hd : ∀ x y, a.d (b.τ x) (b.τ y) = a.d x y)
    (ε : K) (hε : ∀ x, FlagAction.read (restricted_square (gp.to_subgroup (⊤ : Subgroup P)) a.hd a.square) m
      (cyclePerm b.onFibre (b.fibre_entries a hd)) x = ε*x)

include hε in
theorem local_right (v : Weyl P → K) (w : Weyl P) :
    FlagAction.read (restricted_square gp (induced a).hd (induced a).square) (localMap a gp m) (b.localCycle a hd) v w =
      ε * v (w * toWeyl P h) := by
  obtain ⟨u,rfl⟩ := (localMap a gp m).surjective v
  rw [local_conjugates]
  have ht := (Window.one (fixedBlocks a) (w*toWeyl P h)).transport (restricted_square gp (induced a).hd (induced a).square) (restricted_square (gp.to_subgroup (⊤ : Subgroup P)) a.hd a.square) m
    (Window.one (fixedBlocks a) w) b.onCells b.onFibre
    (b.cells_entries a hd) (b.fibre_entries a hd) (fun x => by
      change b.onCells (denote (w*toWeyl P h) x) = denote w (b.onFibre x)
      rw [b.denote_right,mul_inv_cancel_right]) u
  rw [hε] at ht
  exact ht

variable {S : Type} [AddCommGroup S] [Module K S] (e : a.H ≃ₗ[K] S)
    [Module (MonoidAlgebra K P) S] [IsScalarTower K (MonoidAlgebra K P) S]
    (χ : G →* K) (hs : ∀ u, χ u * χ u = 1)
    (he : ∀ p : P, FlagAction.read a.square e (cyclePerm (toPerm p) (a.hd p)) =
      χ p.val • act K P S p)

include hε in
theorem rotation (α : End K S)
    (ha : FlagAction.read a.square e (cyclePerm b.τ hd) = χ h.val • α) :
    Rotation gp (induced a) (globalMap a e χ hs he) (localMap a gp m) h.val α
      (toWeyl P h) ε :=
  ⟨b.globalCycle a hd,b.localCycle a hd,b.commutes a hd,b.local_entries_eq a hd,
    global_right a e χ hs he b hd α ha,local_right a gp m b hd ε hε⟩

end Cells
end Green

end LieVertices

end
end CommutingLifts
