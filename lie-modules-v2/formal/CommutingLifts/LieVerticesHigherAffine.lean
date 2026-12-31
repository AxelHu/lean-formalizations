module

public import CommutingLifts.LieVerticesHigherDerivedTensor

/-!
# Covariance follows from an action of the translation normalizer
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

namespace Affine

abbrev translations (G : Type) [Group G] := MulAction.toPermHom G G

/-- For an elementary abelian group this is the full affine group. -/
abbrev normalizer (G : Type) [Group G] :=
  Subgroup.normalizer ((translations G).range : Set (Equiv.Perm G))

def translation (G : Type) [Group G] : G →* normalizer G :=
  (Subgroup.inclusion Subgroup.le_normalizer).comp (translations G).rangeRestrict

theorem conjugate (φ : G ≃* G) (g : G) :
    φ.toEquiv * translations G g * φ.toEquiv⁻¹ = translations G (φ g) := by
  apply Equiv.Perm.ext
  intro x
  change φ (g * φ.symm x) = φ g * x
  rw [map_mul,φ.apply_symm_apply]

def linear (φ : G ≃* G) : normalizer G := by
  refine ⟨φ.toEquiv,Subgroup.mem_normalizer_iff.mpr ?_⟩
  intro h
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨φ g,(conjugate φ g).symm⟩
  rintro ⟨g,hg⟩
  refine ⟨φ.symm g,?_⟩
  apply mul_left_cancel (a := φ.toEquiv)
  apply mul_right_cancel (b := φ.toEquiv⁻¹)
  rw [conjugate,φ.apply_symm_apply,hg]

theorem commute (φ : G ≃* G) (g : G) :
    linear φ * translation G g = translation G (φ g) * linear φ := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro x
  exact map_mul φ g x

end Affine

variable {H : Type} [Group H]

def actionEquiv (ρ : Rep R H A) (s : H) : A ≃ₗ[R] A where
  toLinearMap := ρ s
  invFun := ρ s⁻¹
  left_inv x := by
    change ρ s⁻¹ (ρ s x) = x
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
    rfl
  right_inv x := by
    change ρ s (ρ s⁻¹ x) = x
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl

variable {E : Type} [CommGroup E]

theorem Covariant.ofAction (ρ : Rep R H A) (t : E →* H)
    (h : ∀ φ : E ≃* E, ∃ s : H, ∀ g, s * t g = t (φ g) * s) :
    Covariant (ρ.comp t) := by
  intro φ
  obtain ⟨s,hs⟩ := h φ
  refine ⟨actionEquiv ρ s,?_⟩
  intro g x
  change ρ s (ρ (t g) x) = ρ (t (φ g)) (ρ s x)
  rw [← mul_apply_eq_comp,← map_mul,hs,map_mul]
  rfl

theorem Affine.covariant (ρ : Rep R (Affine.normalizer E) A) :
    Covariant (ρ.comp (Affine.translation E)) :=
  Covariant.ofAction ρ _ (fun φ => ⟨Affine.linear φ,Affine.commute φ⟩)

end
end CommutingLifts.LieVertices.Higher
