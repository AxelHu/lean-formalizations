module

public import CommutingLifts.LieVerticesMapInduceBaseComponents

/-!
# Two-sided inverses up to a single scalar
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]

/-- A bound for the cokernel and injectivity give both inverse identities using
the same scalar. In particular, no flatness will be needed to invert the map. -/
theorem clear_inverse (w : B →ₗ[R] A) (hi : Function.Injective w)
    (k : R) (hk : ∀ x, k • x ∈ w.range) :
    ∃ v : A →ₗ[R] B, (∀ x, w (v x) = k • x) ∧ ∀ y, v (w y) = k • y := by
  let c : A →ₗ[R] w.range := (k • LinearMap.id (R := R) (M := A)).codRestrict w.range hk
  let e := LinearEquiv.ofInjective w hi
  let v := e.symm.toLinearMap.comp c
  have h : ∀ x, w (v x) = k • x := fun x => congrArg Subtype.val (e.apply_symm_apply (c x))
  refine ⟨v,h,fun y => hi ?_⟩
  rw [h,map_smul]

variable {D : Type} [AddCommGroup D] [Module R D]

theorem unit_inverse (u : B →ₗ[R] D) (v : D →ₗ[R] B) (k : R) (hk : IsUnit k)
    (h : u.comp v = k • LinearMap.id) (h' : v.comp u = k • LinearMap.id) :
    Function.Bijective u := by
  constructor
  · intro x y he
    apply hk.smul_left_cancel.mp
    change (k • LinearMap.id (R := R) (M := B)) x =
      (k • LinearMap.id (R := R) (M := B)) y
    rw [← h',LinearMap.comp_apply,LinearMap.comp_apply,he]
  intro x
  obtain ⟨y,hy⟩ := hk.smul_bijective.2 x
  exact ⟨v y,(LinearMap.congr_fun h y).trans hy⟩

end
end CommutingLifts.LieVertices.MapInduce
