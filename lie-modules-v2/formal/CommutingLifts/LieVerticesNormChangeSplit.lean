module

public import CommutingLifts.LieVerticesNormChangeExtend

/-!
# Base change detected by a split source and a generated target
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {A X M N : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup X] [Module R X] [Module S X] [IsScalarTower R S X]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- A split submodule before base change and a generating surjection after
base change suffice. No flatness and no splitting after base change are assumed.
The two squares use the same ambient base change c and the proposed map f. -/
theorem base_of_split {c : A →ₗ[R] X} (hc : IsBaseChange S c) (f : M →ₗ[R] N)
    (i : M →ₗ[R] A) (p : A →ₗ[R] M) (j : N →ₗ[S] X) (F : A →ₗ[R] M) (H : X →ₗ[S] N)
    (hp : ∀ x, p (i x) = x) (hH : Function.Surjective H)
    (hi : ∀ x, j (f x) = c (i x)) (hF : ∀ x, H (c x) = f (F x)) :
    IsBaseChange S f := by
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let v := (hc.lift (g.comp p)).comp j
  have hv (x : M) : v (f x) = g x := by
    unfold v
    rw [LinearMap.comp_apply,hi,IsBaseChange.lift_eq,
      LinearMap.comp_apply,hp]
  refine ⟨v,LinearMap.ext hv,?_⟩
  intro w hw
  have hw' (x : M) : w (f x) = g x := LinearMap.congr_fun hw x
  have he : w.comp H = v.comp H := by
    apply hc.algHom_ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hF,hw',hv]
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := hH y
  exact LinearMap.congr_fun he z

end
end CommutingLifts.LieVertices.NormChange
