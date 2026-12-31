module
public import CommutingLifts.LieVerticesGreenReduction
public import CommutingLifts.LieVerticesGreenApply

/-!
# Working simultaneously on the fixed coflags and the regular representation.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Green

variable {G Y K : Type} [Group G] [Field K] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]

def Room (K G Y : Type) [Field K] [Group G] := Y × (Regular.translate K G K).asModule

local notation "R" => Regular.translate K G K
local notation "B" => Room K G Y
local notation "L" => Y × Representation.asModule (Regular.translate K G K)

instance roomGroup : AddCommGroup B := inferInstanceAs (AddCommGroup L)
instance roomModule : Module K B := inferInstanceAs (Module K L)
instance roomAlgebra : Module (MonoidAlgebra K G) B :=
  inferInstanceAs (Module (MonoidAlgebra K G) L)
instance roomTower : IsScalarTower K (MonoidAlgebra K G) B :=
  inferInstanceAs (IsScalarTower K (MonoidAlgebra K G) L)

def view : B ≃ₗ[K] Y × (G → K) :=
  (show B ≃ₗ[K] L from LinearEquiv.refl K _).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl K Y) (Regular.translate K G K).asModuleEquiv)

theorem view_move (g : G) (v : B) :
    view (act K G B g v) = (act K G Y g (view v).1,fun w => (view v).2 (g⁻¹*w)) := by
  apply Prod.ext
  · rfl
  · apply (Regular.translate K G K).asModuleEquiv.symm.injective
    exact (LinearEquiv.symm_apply_apply _ _).trans
      (Representation.asModuleEquiv_symm_map_rho R g ((Regular.translate K G K).asModuleEquiv v.2)).symm

def west (u : invariantRing G (End K Y)) : invariantRing G (End K B) := by
  let a : End K (Y × (G → K)) := u.val.prodMap 0
  refine ⟨view.symm.conj a, Regular.invariant _ ?_⟩
  intro g
  apply LinearMap.ext
  intro v
  have hu := u.property g
  change act K G Y g * u.val * act K G Y g⁻¹ = u.val at hu
  have hu' : act K G Y g * u.val = u.val * act K G Y g := by
    have hv := congrArg (· * act K G Y g) hu
    rw [mul_assoc _ (act K G Y g⁻¹), ← map_mul,inv_mul_cancel,map_one,mul_one] at hv
    exact hv
  apply view.injective
  simp only [LinearMap.comp_apply,view_move,LinearEquiv.conj_apply,
    LinearEquiv.symm_symm,a,LinearMap.prodMap_apply,
    LinearMap.zero_apply]
  exact Prod.ext (LinearMap.congr_fun hu' (view v).1) rfl

theorem west_apply (u : invariantRing G (End K Y)) (v : B) :
    view ((west u).val v) = (u.val (view v).1,0) := LinearEquiv.apply_symm_apply view _

theorem west_same {x y : invariantRing G (End K Y)} (h : Same x y) :
    Same (west x) (west y) := by
  have hm (u v : invariantRing G (End K Y)) : west u * west v = west (u*v) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply view.injective
    change view ((west u).val ((west v).val x)) = _
    rw [west_apply,west_apply,west_apply]
    rfl
  obtain ⟨u,v,h₁,h₂⟩ := h
  exact ⟨west u,west v, by rw [hm,h₁], by rw [hm,h₂]⟩

end Green

end LieVertices

end
end CommutingLifts
