module

public import CommutingLifts.LieVerticesNormChangeSplit
public import CommutingLifts.LieVerticesNormChangeMaps
public import CommutingLifts.LieVerticesNormChangeProjection

/-!
# Base change of the invariant lattice to the actual norm image
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable {R S G T A X : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Group T]
    [AddCommGroup A] [Module R A] [AddCommGroup X] [Module R X]
    [Module S X] [IsScalarTower R S X]
    {ρ : Representation R G A} {τ : Representation S G X}
    (φ : G →* T) (c : A →ₗ[R] X) (hm : ∀ g x, c (ρ g x) = τ g (c x))
variable [Fintype G] [IsDomain R] [IsPrincipalIdealRing R] [Free R A] [Module.Finite R A]
    (h : invariants ρ φ ≤ normSpace ρ φ) (hc : IsBaseChange S c)

include hm h hc in
theorem base_to_image (U : Submodule S X) (lo : normSpace τ φ ≤ U) (hi : U ≤ normSpace τ φ)
    (f : invariants ρ φ →ₗ[R] U) (hf : ∀ x, (f x).val = c x.val) :
    IsBaseChange S f := by
  obtain ⟨r,hr⟩ := fixed_retraction ρ φ h
  refine base_of_split hc f (invariants ρ φ).subtype r U.subtype
    (normInto ρ φ _ (norm_le ρ φ)) (normInto τ φ U lo) hr
    (normInto_surjective τ φ U lo hi) hf ?_
  intro x
  apply Subtype.ext
  rw [hf,normInto_apply,normInto_apply,norm_commute φ c hm]

include hc in
/-- Integral norm coverage suffices for reduction to the true norm image,
even when the target characteristic divides the order of the kernel. -/
theorem normMap_base : IsBaseChange S (normMap φ c hm h) :=
  base_to_image φ c hm h hc (normSpace τ φ) le_rfl le_rfl _ (normMap_apply φ c hm h)

include h hc in
theorem fixedMap_base_of_covered (ht : invariants τ φ ≤ normSpace τ φ) :
    IsBaseChange S (fixedMap φ c hm) :=
  base_to_image φ c hm h hc (invariants τ φ) (norm_le τ φ) ht _ (fixedMap_apply φ c hm)

end
end CommutingLifts.LieVertices.NormChange
