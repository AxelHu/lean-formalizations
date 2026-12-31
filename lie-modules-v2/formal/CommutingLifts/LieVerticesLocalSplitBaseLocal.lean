module

public import CommutingLifts.LieVerticesLocalSplitDeterminant

/-!
# Descent of each actual endomorphism and ascent of locality
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module S B]
    [IsScalarTower R S B] {f : A →ₗ[R] B} (hf : IsBaseChange S f)

include hf in
theorem nontrivial_source (h : Nontrivial B) : Nontrivial A := by
  by_contra hs
  have he : (LinearMap.id : B →ₗ[S] B) = 0 := by
    apply hf.algHom_ext
    intro x
    rw [(not_nontrivial_iff_subsingleton.mp hs).elim x 0,map_zero,map_zero,map_zero]
  exact one_ne_zero (show (1 : Module.End S B) = 0 from he)

include hf in
theorem finite_target [Module.Finite R A] : Module.Finite S B := by
  exact Module.Finite.equiv hf.equiv

variable {G : Type} [Group G] {ρ : Representation R G A} {σ : Representation S G B}
    (ha : ∀ t x, f (ρ t x) = σ t (f x))

include ha in
theorem descend (u : A →ₗ[R] A) (hu : u ∈ MapLift.hom ρ ρ) :
    hf.lift (f.comp u) ∈ MapLift.hom σ σ :=
  MapInduce.base_move hf u hu ha ha

include hf ha in
theorem of_base [Free R A] [Module.Finite R A] [IsLocalHom (algebraMap R S)]
    (h : Local σ) : Local ρ := by
  intro u hu
  let v := hf.lift (f.comp u)
  have he : ∀ x, v (f x) = f (u x) := fun x => hf.lift_eq _ x
  rcases h v (descend hf ha u hu) with hv | hv
  · exact Or.inl (reflect hf u v he hv)
  right
  apply reflect hf _ _ _ hv
  intro x
  rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.id_apply,he,map_sub]

end
end CommutingLifts.LieVertices.LocalSplit
