import FlatIncidence.Schubert
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! From rank witnesses to a simultaneous cover by fixed incidence loci. -/

noncomputable section

namespace FlatIncidence

namespace Schubert

open Module

variable {𝕜 E F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [FiniteDimensional 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Rank-nullity on the actual intersection in the ambient vector space. -/
theorem map_inf (B : E →ₗ[𝕜] F) (L : Submodule 𝕜 E) :
    finrank 𝕜 (L.map B) + finrank 𝕜 (L ⊓ B.ker : Submodule 𝕜 E) = finrank 𝕜 L := by
  have h := (B.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

omit [FiniteDimensional 𝕜 E] in
theorem shrink (L : Submodule 𝕜 E) {m : ℕ} (hm : m ≤ finrank 𝕜 L) :
    ∃ D : Submodule 𝕜 E, D ≤ L ∧ finrank 𝕜 D = m := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hm
  let T := Submodule.span 𝕜 (Set.range v)
  refine ⟨T.map L.subtype, L.map_subtype_le T, ?_⟩
  rw [L.finrank_map_subtype_eq, show finrank 𝕜 T = _ from finrank_span_eq_card hv,
    Fintype.card_fin]

/-- Choose the comparison plane before the projection is specified. -/
theorem nested (L : Submodule 𝕜 E) {m : ℕ} (hm : m ≤ finrank 𝕜 E) :
    ∃ D : Submodule 𝕜 E, finrank 𝕜 D = m ∧ (L ≤ D ∨ D ≤ L) := by
  by_cases h : m ≤ finrank 𝕜 L
  · obtain ⟨D, hD, dimD⟩ := shrink L h
    exact ⟨D, dimD, .inr hD⟩
  obtain ⟨W, hW⟩ := L.exists_isCompl
  have sum := Submodule.finrank_add_eq_of_isCompl hW
  obtain ⟨U, hU, dimU⟩ := shrink W (show m - finrank 𝕜 L ≤ finrank 𝕜 W by omega)
  refine ⟨L ⊔ U, ?_, .inl le_sup_left⟩
  have zero : L ⊓ U = ⊥ := disjoint_iff.mp (hW.disjoint.mono_right hU)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq L U
  rw [zero, finrank_bot, add_zero] at eq
  omega

/-- Simultaneous incidence for all linear maps; the target dimension is irrelevant. -/
theorem incidence {p j : ℕ} {L D : Submodule 𝕜 E}
    (dimD : finrank 𝕜 D = p + j) (h : L ≤ D ∨ D ≤ L)
    (B : E →ₗ[𝕜] F) (hp : p ≤ finrank 𝕜 (L ⊓ B.ker : Submodule 𝕜 E))
    (hj : finrank 𝕜 (L.map B) ≤ j) :
    p ≤ finrank 𝕜 (D ⊓ B.ker : Submodule 𝕜 E) := by
  rcases h with inc | inc
  · exact hp.trans (Submodule.finrank_mono (inf_le_inf_right _ inc))
  · have h₁ := Submodule.finrank_mono (Submodule.map_mono (f := B) inc)
    have h₂ := map_inf B D
    omega

/-- A single countable family covers all exceptions whenever a countable rank list
is available. No minimizer is selected measurably as a function of the projection. -/
theorem list_cover {ι : Type*} (L : ι → Submodule 𝕜 E) {p j : ℕ}
    (hm : p + j ≤ finrank 𝕜 E) :
    ∃ D : ι → Submodule 𝕜 E, (∀ i, finrank 𝕜 (D i) = p + j) ∧
    ∀ B : E →ₗ[𝕜] F, (∃ i, p ≤ finrank 𝕜 (L i ⊓ B.ker : Submodule 𝕜 E) ∧
      finrank 𝕜 ((L i).map B) ≤ j) →
    ∃ i, p ≤ finrank 𝕜 (D i ⊓ B.ker : Submodule 𝕜 E) := by
  choose D dimD hD using fun i => nested (L i) hm
  refine ⟨D, dimD, ?_⟩
  rintro B ⟨i, hp, hj⟩
  exact ⟨i, incidence (dimD i) (hD i) B hp hj⟩

end Schubert

end FlatIncidence
