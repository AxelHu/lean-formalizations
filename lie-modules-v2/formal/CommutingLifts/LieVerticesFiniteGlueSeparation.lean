module

public import CommutingLifts.LieVerticesFiniteGlueLocal

/-!
# Separating finitely many localizations at maximal ideals
-/

@[expose] public section

namespace CommutingLifts.LieVertices.FiniteGlue
noncomputable section

open Finset
open scoped Classical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {A : MaximalSpectrum R → Type*} [∀ q, AddCommGroup (A q)] [∀ q, Module R (A q)]
  (f : ∀ q, M →ₗ[R] A q) [∀ q : MaximalSpectrum R, IsLocalizedModule q.asIdeal.primeCompl (f q)]
  [Finite M]

/-- A denominator at one point can be chosen to annihilate the localization at any other. -/
theorem separate (P Q : MaximalSpectrum R) (hne : P ≠ Q) :
    ∃ t : Q.asIdeal.primeCompl, ∀ x : M, f P ((t : R) • x) = 0 := by
  have h : ¬ P.asIdeal ≤ Q.asIdeal :=
    fun hle => hne (MaximalSpectrum.ext (P.isMaximal.eq_of_le Q.isMaximal.ne_top hle))
  obtain ⟨r, hr, hr'⟩ := Set.not_subset.mp h
  obtain ⟨i, hi⟩ := nilpotent P.asIdeal (f P) hr
  exact ⟨(⟨r, hr'⟩ : Q.asIdeal.primeCompl) ^ i, hi⟩

/-- A product of the separating denominators vanishes at all previously selected points. -/
theorem separate_finset (Q : MaximalSpectrum R) (s : Finset (MaximalSpectrum R)) (h : Q ∉ s) :
    ∃ t : Q.asIdeal.primeCompl, ∀ P ∈ s, ∀ x : M, f P ((t : R) • x) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert P s _ ih =>
    simp only [mem_insert, not_or] at h
    obtain ⟨u, hu⟩ := separate f P Q (Ne.symm h.1)
    obtain ⟨v, hv⟩ := ih h.2
    refine ⟨u * v, fun T hT x => ?_⟩
    rw [Submonoid.coe_mul]
    rcases mem_insert.mp hT with rfl | hT
    · rw [mul_smul, hu]
    · rw [mul_comm, mul_smul, hv T hT]

/-- Any prescription on a finite family of localizations has a simultaneous lift. -/
theorem prescribe (s : Finset (MaximalSpectrum R)) (y : ∀ q, A q) :
    ∃ x : M, ∀ q ∈ s, f q x = y q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert Q s hQ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨t, ht⟩ := separate_finset f Q s hQ
    have : Finite (A Q) := local_finite Q.asIdeal.primeCompl (f Q)
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective
      (IsLocalizedModule.smul_injective (f Q) t) (y Q - f Q x)
    obtain ⟨z, hz⟩ := local_surjective Q.asIdeal.primeCompl (f Q) w
    refine ⟨x + (t : R) • z, fun P hP => ?_⟩
    rw [map_add]
    rcases mem_insert.mp hP with rfl | hP
    · rw [map_smul, hz, show (t : R) • w = _ from hw, add_sub_cancel]
    · rw [ht P hP, add_zero, hx P hP]

end
end CommutingLifts.LieVertices.FiniteGlue
