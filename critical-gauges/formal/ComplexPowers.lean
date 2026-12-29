import WordExcursions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
## A complex spectral test for chronological products of real operators

We work in an arbitrary real basis, then take the *complex* spectral radius.
The induced matrix norm can differ from the original operator norm. Passing to
powers removes the need for an isometry.
-/

noncomputable section
open Filter Topology
open scoped Matrix.Norms.Operator

namespace FlagRecovery.Barrier.Passage

section Matrix

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (b : Module.Basis ι ℝ V)

/-- The matrix of the complex-linear extension in the complexified basis. -/
def complexMatrix (T : V →L[ℝ] V) : Matrix ι ι ℂ :=
  (LinearMap.toMatrixAlgEquiv b T.toLinearMap).map Complex.ofReal

theorem complexMatrix_pow (T : V →L[ℝ] V) (n : ℕ) :
    complexMatrix b (T ^ n) = complexMatrix b T ^ n := by
  change Complex.ofRealHom.mapMatrix
    (LinearMap.toMatrixAlgEquiv b ((T ^ n).toLinearMap)) =
      (Complex.ofRealHom.mapMatrix (LinearMap.toMatrixAlgEquiv b T.toLinearMap)) ^ n
  rw [ContinuousLinearMap.coe_pow, map_pow, map_pow]

variable [FiniteDimensional ℝ V]

theorem complexMatrix_embedding : IsEmbedding (complexMatrix b) := by
  let F : (V →L[ℝ] V) →ₗ[ℝ] Matrix ι ι ℂ :=
    (Algebra.ofId ℝ ℂ).mapMatrix.toLinearMap.comp
      ((LinearMap.toMatrixAlgEquiv b).toLinearMap.comp
        LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have h : Function.Injective F :=
    (Matrix.map_injective Complex.ofReal_injective).comp
      ((LinearMap.toMatrixAlgEquiv b).injective.comp LinearMap.toContinuousLinearMap.symm.injective)
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr h)).isEmbedding

theorem complexMatrix_power_limit (T : V →L[ℝ] V) :
    Tendsto (fun n : ℕ => T ^ n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => complexMatrix b T ^ n) atTop (𝓝 0) := by
  have zero : complexMatrix b 0 = 0 := by
    ext
    simp [complexMatrix]
  rw [(complexMatrix_embedding b).tendsto_nhds_iff, zero]
  simp only [Function.comp_def, complexMatrix_pow]

end Matrix

section Powers

theorem small_power_of_tendsto {R : Type*} [NormedRing R] {a : R}
    (h : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0)) :
    ∃ n : ℕ, 0 < n ∧ ‖a ^ n‖ < 1 := by
  have hn := h.norm.eventually (gt_mem_nhds (by simp : ‖(0:R)‖ < 1))
  exact ((eventually_gt_atTop (0 : ℕ)).and hn).exists

/-- Gelfand's formula is used over the complex numbers. -/
theorem spectral_small_power {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [NormOneClass R] (a : R) :
    spectralRadius ℂ a < 1 ↔ ∃ n : ℕ, 0 < n ∧ ‖a ^ n‖ < 1 := by
  constructor
  · intro h
    obtain ⟨n, hn, hroot⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((spectrum.gelfand_formula a).eventually (gt_mem_nhds h))).exists
    refine ⟨n, hn, ?_⟩
    by_contra! bad
    have le : 1 ≤ (‖a ^ n‖₊ : ENNReal) := ENNReal.one_le_coe_iff.mpr bad
    exact (ENNReal.one_le_rpow le (by positivity : 0 < 1 / (n : ℝ))).not_gt hroot
  · rintro ⟨n, hn, hs⟩
    have h : spectralRadius ℂ a ^ n < 1 :=
      (spectrum.spectralRadius_pow_le a n hn.ne').trans_lt
        ((spectrum.spectralRadius_le_nnnorm _).trans_lt (ENNReal.coe_lt_one_iff.mpr hs))
    exact lt_of_not_ge fun e => h.not_ge (one_le_pow₀ e)

end Powers

section RealPowers

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (b : Module.Basis ι ℝ V)

theorem complex_small_power (T : V →L[ℝ] V) :
    spectralRadius ℂ (complexMatrix b T) < 1 ↔
      ∃ n : ℕ, 0 < n ∧ ‖T ^ n‖ < 1 := by
  rw [spectral_small_power]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [← complexMatrix_pow] at h
    obtain ⟨m, hm, hsmall⟩ := small_power_of_tendsto
      ((complexMatrix_power_limit b (T ^ k)).mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h))
    exact ⟨k*m, Nat.mul_pos hk hm, by rw [pow_mul]; exact hsmall⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨m, hm, hsmall⟩ := small_power_of_tendsto
      ((complexMatrix_power_limit b (T ^ k)).mp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h))
    rw [complexMatrix_pow] at hsmall
    exact ⟨k*m, Nat.mul_pos hk hm, by rw [pow_mul]; exact hsmall⟩

end RealPowers

section Words

variable {I ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Repetition in chronological order, with the first letter acting first. -/
theorem prod_copies (T : I → V →L[ℝ] V) (w : List I) (n : ℕ) :
    prodOp T (List.replicate n w).flatten = prodOp T w ^ n := by
  induction n with
  | zero => simp [prodOp]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, prod_append, ih, pow_succ]

variable [Nontrivial V]

theorem small_word_nonempty {T : I → V →L[ℝ] V} {w : List I} (h : ‖prodOp T w‖ < 1) :
    w ≠ [] := by
  rintro rfl
  simp [prodOp] at h

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ V]
  (b : Module.Basis ι ℝ V)

/-- The words in the two statements need not have the same length. -/
theorem contracting_spectral (T : I → V →L[ℝ] V) :
    (∃ w : List I, w ≠ [] ∧ ‖prodOp T w‖ < 1) ↔
      ∃ w : List I, w ≠ [] ∧ spectralRadius ℂ (complexMatrix b (prodOp T w)) < 1 := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, (complex_small_power b _).mpr ⟨1, one_pos, by rwa [pow_one]⟩⟩
  · rintro ⟨w, _, h⟩
    obtain ⟨n, _, hn⟩ := (complex_small_power b _).mp h
    rw [← prod_copies] at hn
    exact ⟨_, small_word_nonempty hn, hn⟩

end Words

end FlagRecovery.Barrier.Passage
end
