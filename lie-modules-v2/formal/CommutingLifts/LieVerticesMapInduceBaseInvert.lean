module

public import CommutingLifts.LieVerticesMapInduceDenominator

/-!
# Uniform invertibility after adjoining the necessary denominator
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {A B C D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module S C] [IsScalarTower R S C]
    [AddCommGroup D] [Module R D] [Module S D] [IsScalarTower R S D]
    {a : A →ₗ[R] C} {b : B →ₗ[R] D}
    (ha : IsBaseChange S a) (hb : IsBaseChange S b)

include hb in
/-- Applying an arbitrary coefficient extension in which the denominator is
invertible. This also covers ramified coefficient rings. -/
theorem base_invert (w : A →ₗ[R] B) (hi : Function.Injective w)
    (k : R) (hk : ∀ y, k • y ∈ w.range) (hu : IsUnit (algebraMap R S k)) :
    Function.Bijective (ha.lift (b.comp w)) := by
  obtain ⟨v,h,h'⟩ := clear_inverse w hi k hk
  apply unit_inverse _ (hb.lift (a.comp v)) _ hu
  · apply hb.algHom_ext
    intro x
    rw [LinearMap.comp_apply,IsBaseChange.lift_eq,LinearMap.comp_apply,
      IsBaseChange.lift_eq,LinearMap.comp_apply,h,map_smul,
      LinearMap.smul_apply,LinearMap.id_apply,IsScalarTower.algebraMap_smul]
  apply ha.algHom_ext
  intro x
  rw [LinearMap.comp_apply,IsBaseChange.lift_eq,LinearMap.comp_apply,
    IsBaseChange.lift_eq,LinearMap.comp_apply,h',map_smul,
    LinearMap.smul_apply,LinearMap.id_apply,IsScalarTower.algebraMap_smul]

variable {G : Type} [Group G] {ρ : Representation R G A} {τ : Representation R G B}
    {ρ' : Representation S G C} {τ' : Representation S G D}

theorem base_move (w : A →ₗ[R] B) (hw : w ∈ MapLift.hom ρ τ)
    (ha' : ∀ t x, a (ρ t x) = ρ' t (a x)) (hb' : ∀ t x, b (τ t x) = τ' t (b x)) :
    ha.lift (b.comp w) ∈ MapLift.hom ρ' τ' := by
  intro t y
  let d := ha.lift (b.comp w)
  have he : d.comp (ρ' t) = (τ' t).comp d := by
    apply ha.algHom_ext
    intro x
    unfold d
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← ha',IsBaseChange.lift_eq,
      IsBaseChange.lift_eq,LinearMap.comp_apply,LinearMap.comp_apply,hw t x,hb']
  exact LinearMap.congr_fun he y

end
end CommutingLifts.LieVertices.MapInduce
