module

public import CommutingLifts.LieVerticesLocalSplitLocalized

/-!
# The actual ring map on endomorphisms and reflection of units
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module S B]
    [IsScalarTower R S B] {f : A →ₗ[R] B} (hf : IsBaseChange S f)

/-- The change on all endomorphisms is a unital ring map. -/
def reduceEnd : Module.End R A →+* Module.End S B where
  toFun u := hf.lift (f.comp u)
  map_zero' := by
    apply hf.algHom_ext
    intro x
    rw [IsBaseChange.lift_eq,LinearMap.comp_apply,LinearMap.zero_apply,map_zero]
    rfl
  map_one' := by
    apply hf.algHom_ext
    intro x
    rw [IsBaseChange.lift_eq]
    rfl
  map_add' u v := by
    apply hf.algHom_ext
    intro x
    rw [IsBaseChange.lift_eq,LinearMap.comp_apply,LinearMap.add_apply,map_add,
      LinearMap.add_apply,IsBaseChange.lift_eq,IsBaseChange.lift_eq]
    rfl
  map_mul' u v := by
    apply hf.algHom_ext
    intro x
    rw [IsBaseChange.lift_eq,mul_apply_eq_comp,IsBaseChange.lift_eq,LinearMap.comp_apply,
      LinearMap.comp_apply,IsBaseChange.lift_eq]
    rfl

@[simp] theorem reduceEnd_apply (u : Module.End R A) (x : A) :
    (reduceEnd hf u) (f x) = f (u x) := hf.lift_eq _ x

theorem reduceEnd_local [Free R A] [Module.Finite R A] [IsLocalHom (algebraMap R S)] :
    IsLocalHom (reduceEnd hf) := by
  constructor
  intro u hu
  exact (Module.End.isUnit_iff u).mpr
    (reflect hf u _ (reduceEnd_apply hf u) ((Module.End.isUnit_iff _).mp hu))

theorem reduceEnd_iff [Free R A] [Module.Finite R A] [IsLocalHom (algebraMap R S)]
    (u : Module.End R A) :
    Function.Bijective (reduceEnd hf u) ↔ Function.Bijective u := by
  let := reduceEnd_local hf
  rw [← Module.End.isUnit_iff,← Module.End.isUnit_iff]
  exact ⟨IsUnit.of_map (reduceEnd hf) u,IsUnit.map (reduceEnd hf)⟩

end
end CommutingLifts.LieVertices.LocalSplit
