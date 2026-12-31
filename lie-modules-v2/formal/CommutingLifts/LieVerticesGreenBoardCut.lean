module
public import CommutingLifts.LieVerticesGreenDoubleCycle

/-!
# The first projection is matched, and right chain operations pass to the second projection.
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

variable [Fintype G] {c : Model K P (Ambient K G M P S) (Room K (Weyl P) U)}
    (hc : Tracks gp (a.sum b).hd (a.sum b).square (world a b f g) (point gp a b l m) c)

include hc

theorem aligned : Aligned c := by
  have h₁ : ∀ (u : G) i j, (1 : cycles a.d).val (u • i) (u • j) =
      (1 : cycles a.d).val i j := by
    intro u i j
    change (1 : Matrix X X K) _ _ = (1 : Matrix X X K) _ _
    simp only [Matrix.one_apply,(MulAction.injective u).eq_iff]
  have h₂ : (1 : cycles (restriction P a.d)).val = restriction P (1 : cycles a.d).val := by
    ext i j
    change (1 : Matrix _ _ K) i j = (1 : Matrix _ _ K) i.val j.val
    simp only [Matrix.one_apply,Subtype.ext_iff]
  have hu (v : B) : look ((first K M P S).projector.val v) =
      (read a.square f 1 (look v).1,read b.square g 0 (look v).2) := by
    rw [map_one,map_zero,one_apply_eq_self,LinearMap.zero_apply]
    exact Prod.ext rfl (map_zero (inducedRep K P S).asModuleEquiv)
  apply LinearMap.ext
  intro v
  apply view.injective
  have hh := compare_blocks gp a b f g l m hc 1 0 h₁ (fun _ _ _ => rfl)
    1 0 h₂ rfl (first K M P S).projector hu v
  rw [map_one,map_zero,one_apply_eq_self,LinearMap.zero_apply] at hh
  exact hh.trans (Prod.ext rfl (map_zero (Regular.translate K (Weyl P) K).asModuleEquiv).symm)

theorem pass_right (y : cycles b.d)
    (hy : ∀ (u : G) i j, y.val (u • i) (u • j) = y.val i j)
    (y' : cycles (restriction P b.d)) (hy' : y'.val = restriction P y.val)
    (u : invariantRing G (End K B))
    (hu : u.val = east M (read b.square g y)) (v : C) :
    view ((c.realize (localize P u)).val v) =
      (0,read (restricted_square gp b.hd b.square) m y' (view v).2) := by
  have h (t : B) : look (u.val t) = (read a.square f 0 (look t).1,
      read b.square g y (look t).2) := by
    rw [hu,look_east,map_zero,LinearMap.zero_apply]
  rw [compare_blocks gp a b f g l m hc 0 y (fun _ _ _ => rfl) hy 0 y' rfl hy' u h,
    map_zero,LinearMap.zero_apply]

end Green

end LieVertices

end
end CommutingLifts
