module

public import CommutingLifts.LieVerticesNormChangeBase
public import CommutingLifts.LieVerticesNormChangeInverse

/-!
# When the norm image equals the full invariant space after base change
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

section
variable {R G T A : Type} [CommRing R] [Group G] [Fintype G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T)

theorem norm_scalar (x : invariants ρ φ) :
    (Norms.sub ρ φ.ker).norm x.val = (Fintype.card φ.ker : R) • x.val := by
  rw [norm_apply,Nat.cast_smul_eq_nsmul,← card_univ,← sum_const]
  exact sum_congr rfl (fun k _ => x.property k)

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

include h hc hm in
theorem norm_inverse_base :
    ∃ B : End S X, (Norms.sub τ φ.ker).norm * B * (Norms.sub τ φ.ker).norm =
      (Norms.sub τ φ.ker).norm := by
  obtain ⟨B,hB⟩ := Smith.norm_inverse (Norms.sub ρ φ.ker) h
  exact ⟨_,inverse_base hc (norm_commute φ c hm) B hB⟩

include h hc hm in
theorem covered_of_regular (hr : IsRegular (Fintype.card φ.ker : S)) :
    invariants τ φ ≤ normSpace τ φ := by
  obtain ⟨B,hB⟩ := norm_inverse_base φ c hm h hc
  intro x hx
  apply mem_of_smul_mem hB (regular_base hc hr)
  exact ⟨x,norm_scalar τ φ ⟨x,hx⟩⟩

include h hc in
theorem fixedMap_base (hr : IsRegular (Fintype.card φ.ker : S)) :
    IsBaseChange S (fixedMap φ c hm) :=
  fixedMap_base_of_covered φ c hm h hc (covered_of_regular φ c hm h hc hr)
end

end
end CommutingLifts.LieVertices.NormChange
