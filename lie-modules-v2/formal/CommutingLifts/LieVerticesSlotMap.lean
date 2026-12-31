module
public import CommutingLifts.LieVerticesFreeExpansion

/-!
# Linear operators on the first factor and spanning by single-slot pure tensors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Regular
open scoped TensorProduct
variable {G Z Y K I W : Type} [Group G] [Field K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y]
    [AddCommGroup W] [Module K W]
    (e : (I → Z ⊗[K] W) ≃ₗ[K] Y)

def pin (j : I) (w : W) : Z →ₗ[K] Y :=
  e.toLinearMap.comp ((LinearMap.single K (fun _ : I => Z ⊗[K] W) j).comp
    ((TensorProduct.mk K Z W).flip w))

theorem pin_apply (j : I) (w : W) (z : Z) :
    pin e j w z = e (Pi.single j (z ⊗ₜ[K] w)) := rfl

def operate (f : End K Z) : End K Y :=
  e.toLinearMap.comp ((LinearMap.pi (fun j : I =>
    (TensorProduct.map f (LinearMap.id : End K W)).comp (LinearMap.proj j))).comp
    e.symm.toLinearMap)

theorem operate_pin (f : End K Z) (j : I) (w : W) (z : Z) :
    operate e f (pin e j w z) = pin e j w (f z) := by
  rw [pin_apply,pin_apply]
  change e (fun t => TensorProduct.map f (LinearMap.id : End K W)
    (e.symm (e (Pi.single j (z ⊗ₜ[K] w))) t)) = _
  rw [e.symm_apply_apply]
  apply congrArg e
  funext t
  by_cases ht : t = j
  · subst t
    rw [Pi.single_eq_same,Pi.single_eq_same,TensorProduct.map_tmul,LinearMap.id_apply]
  rw [Pi.single_eq_of_ne ht,Pi.single_eq_of_ne ht,map_zero]

theorem pin_induction [Finite I] {P : Y → Prop} (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v)) (step : ∀ j w z, P (pin e j w z)) (x : Y) :
    P x := by
  let := Fintype.ofFinite I
  obtain ⟨f,rfl⟩ := e.surjective x
  have hs : (∑ j, e (Pi.single j (f j))) = e f := by
    rw [← map_sum,univ_sum_single]
  rw [← hs]
  refine sum_induction _ P add zero ?_
  intro j _
  generalize f j = t
  induction t using TensorProduct.inductionOn with
  | tmul z w => exact step j w z
  | add u v hu hv =>
    rw [Pi.single_add,map_add]
    exact add _ _ hu hv

theorem on_pins [Finite I] {Y' : Type} [AddCommGroup Y'] [Module K Y']
    (l r : Y →ₗ[K] Y') (h : ∀ j w z, l (pin e j w z) = r (pin e j w z)) :
    l = r := by
  apply LinearMap.ext
  apply pin_induction e (P := fun x => l x = r x) (by rw [map_zero,map_zero]) _ h
  intro a b ha hb
  rw [map_add,map_add,ha,hb]

end Regular

end LieVertices

end
end CommutingLifts
