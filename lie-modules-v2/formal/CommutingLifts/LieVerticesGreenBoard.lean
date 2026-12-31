module
public import CommutingLifts.LieVerticesGreenDoublePerm
public import CommutingLifts.LieVerticesGreenJoint

/-!
# Transport the two action comparisons to the actual ambient modules.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G}
    (gp : IsPGroup p P) (a : Box.System G K X) (b : Box.System G K Y)

variable {M S : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]
    {U : Type} [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K (Weyl P)) U] [IsScalarTower K (MonoidAlgebra K (Weyl P)) U]

local notation "B" => Ambient K G M P S
local notation "I" => indSpace K P S
local notation "C" => Room K (Weyl P) U

variable (f : a.H ≃ₗ[K] M) (g : b.H ≃ₗ[K] (indSpace K P S))
    (l : Homology (lin (restriction P a.d)) ≃ₗ[K] U)
    (m : Homology (lin (restriction P b.d)) ≃ₗ[K] (Weyl P → K))

def look : B ≃ₗ[K] M × I :=
  tandem.trans (LinearEquiv.prodCongr (LinearEquiv.refl K M) (inducedRep K P S).asModuleEquiv)

def world : (a.sum b).H ≃ₗ[K] B := ((big a b).pair f g).trans look.symm

def point : Homology (lin (restriction P (a.sum b).d)) ≃ₗ[K] C := ((small gp a b).pair l m).trans view.symm

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem world_change (z : cycles (a.sum b).d) (v : B) :
    look (read (a.sum b).square (world a b f g) z v) =
      read (a.sum b).square ((big a b).pair f g) z (look v) := by
  generalize hv : look v = y
  rw [← look.symm_apply_eq.mpr hv.symm]
  rw [world,read_change,LinearEquiv.apply_symm_apply]

omit [Module (MonoidAlgebra K (Weyl P)) U] [IsScalarTower K (MonoidAlgebra K (Weyl P)) U] in
theorem point_change (z : cycles (restriction P (a.sum b).d)) (v : C) :
    view (read (restricted_square gp (a.sum b).hd (a.sum b).square)
      (point gp a b l m) z v) =
      read (restricted_square gp (a.sum b).hd (a.sum b).square)
        ((small gp a b).pair l m) z (view v) := by
  generalize hv : view v = y
  rw [← view.symm_apply_eq.mpr hv.symm]
  rw [point,read_change,LinearEquiv.apply_symm_apply]

theorem look_move (s : G) (x : B) :
    look (act K G B s x) = (act K G M s (look x).1,shift s (look x).2) := by
  rw [north]
  exact Prod.ext rfl ((inducedRep K P S).asModuleEquiv.apply_symm_apply (shift s (look x).2))

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem look_east (u : End K I) (x : B) :
    look (east M u x) = (0,u (look x).2) :=
  Prod.ext rfl ((inducedRep K P S).asModuleEquiv.apply_symm_apply (u (look x).2))

end Green

end LieVertices

end
end CommutingLifts
