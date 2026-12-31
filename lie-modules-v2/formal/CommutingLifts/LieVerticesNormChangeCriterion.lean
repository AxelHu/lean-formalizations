module

public import CommutingLifts.LieVerticesNormChangeToNorm

/-!
# Exact criterion for extension to all target invariants
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

section
variable {R S G T A X : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Fintype G] [Group T] [AddCommGroup A] [Module R A]
    [AddCommGroup X] [Module R X] [Module S X] [IsScalarTower R S X]
    {τ : Representation S G X} {φ : G →* T}

/-- If the prescribed vectors already lie in the norm image, they can
generate the full invariant space after base change only when it equals that image. -/
theorem covered_of_base {f : A →ₗ[R] invariants τ φ} (hf : IsBaseChange S f)
    (h : ∀ x, (f x).val ∈ normSpace τ φ) : invariants τ φ ≤ normSpace τ φ := by
  intro x hx
  exact hf.inductionOn (motive := fun z => z.val ∈ normSpace τ φ)
    ⟨x,hx⟩ h (fun s _ ht => (normSpace τ φ).smul_mem s ht)
    (fun _ _ h₁ h₂ => (normSpace τ φ).add_mem h₁ h₂)
end

section
variable {R S G T A X : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Group T]
    [AddCommGroup A] [Module R A] [AddCommGroup X] [Module R X]
    [Module S X] [IsScalarTower R S X]
    {ρ : Representation R G A} {τ : Representation S G X}
    (φ : G →* T) (c : A →ₗ[R] X) (hm : ∀ g x, c (ρ g x) = τ g (c x))
variable [Fintype G] [IsDomain R] [IsPrincipalIdealRing R] [Free R A] [Module.Finite R A]
    (h : invariants ρ φ ≤ normSpace ρ φ) (hc : IsBaseChange S c)

include h hc in
theorem fixedMap_base_iff :
    IsBaseChange S (fixedMap φ c hm) ↔ invariants τ φ ≤ normSpace τ φ := by
  refine ⟨fun hf => covered_of_base hf ?_,fixedMap_base_of_covered φ c hm h hc⟩
  intro x
  exact (normMap φ c hm h x).property
end

section
variable (p : ℕ) [Fact p.Prime] {G T A L B S : Type} [Group G] [Group T]
    [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L] [AddCommGroup B]
    [CommRing S] [Algebra (Zp p) S] [Module (Zp p) B] [Module S B] [IsScalarTower (Zp p) S B]
    {ρ : Representation ℤ G A} {ρl : Representation (Zp p) G L} {ρS : Representation S G B}
    (φ : G →* T) (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (c : A →ₗ[ℤ] B) (ha : ∀ g x, a (ρ g x) = ρl g (a x))
    (hm : ∀ g x, c (ρ g x) = ρS g (c x))
variable [Fintype G] [Free ℤ A] [Module.Finite ℤ A]
    (h : invariants ρ φ ≤ normSpace ρ φ)

include h in
/-- The exact condition is norm coverage over the target. Regular kernel
order is sufficient, but the criterion can also hold in positive characteristic. -/
theorem toFixed_base_iff (hc : IsBaseChange S c) :
    IsBaseChange S (toFixed p φ a c ha hm) ↔ invariants ρS φ ≤ normSpace ρS φ := by
  rw [← (local_fixed_base p φ a ha h).comp_iff, toFixed_comp]
  exact fixedMap_base_iff φ c hm h hc
end

end
end CommutingLifts.LieVertices.NormChange
