module

public import CommutingLifts.LieVerticesMapLiftPi

/-!
# Scalar extension on Hom, with its full coordinate identity
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {A B V W K : Type} [AddCommGroup A] [AddCommGroup B] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : A →ₗ[ℤ] V} (hf : Extension K f) (g : B →ₗ[ℤ] W)
    [Free ℤ A] [Module.Finite ℤ A]

/-- Extend the map on the images of a basis. The formula on *all*
integral vectors makes the construction independent of that choice. -/
def maps : (A →ₗ[ℤ] B) →ₗ[ℤ] (V →ₗ[K] W) := by
  let a := Free.chooseBasis ℤ A
  exact (((basis hf a).constr K (M' := W)).toLinearMap.restrictScalars ℤ).comp
    ((LinearMap.piMap fun _ => g).comp (a.constr ℤ).symm.toLinearMap)

theorem maps_apply (u : A →ₗ[ℤ] B) (x : A) :
    maps hf g u (f x) = g (u x) := by
  let a := Free.chooseBasis ℤ A
  have he : ((maps hf g u).restrictScalars ℤ).comp f = g.comp u := by
    apply a.ext
    intro i
    change (basis hf a).constr K (fun j => g (u (a j))) (f (a i)) = g (u (a i))
    rw [← basis_apply hf a,Basis.constr_basis]
  exact LinearMap.congr_fun he x

theorem maps_unique (u : A →ₗ[ℤ] B) (v : V →ₗ[K] W)
    (h : ∀ x, v (f x) = g (u x)) : v = maps hf g u :=
  map_ext hf (fun x => (h x).trans (maps_apply hf g u x).symm)

variable {g} [Free ℤ B] [Module.Finite ℤ B]

theorem extension_maps (hg : Extension K g) : Extension K (maps hf g) := by
  let a := Free.chooseBasis ℤ A
  have he := pi (f := fun _ : Free.ChooseBasisIndex ℤ A => g) (fun _ => hg)
  refine transport he (a.constr ℤ (M' := B)) ((basis hf a).constr K) ?_
  intro u
  apply (basis hf a).ext
  intro i
  rw [Basis.constr_basis,basis_apply,maps_apply,Basis.constr_basis]
  rfl

end
end CommutingLifts.LieVertices.MapLift
