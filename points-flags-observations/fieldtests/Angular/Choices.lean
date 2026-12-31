import Angular.Observations
import Mathlib.Analysis.PSeries

/-! # Simultaneous comparisons over menus of local experiments -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section Budget

def priceAt (n N : ℕ) : ℝ := log (4 * ((N:ℝ)+1) * ((n:ℝ)+1)^2)

lemma price_nn (n N : ℕ) : 0 ≤ priceAt n N := by
  apply log_nonneg
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

lemma budget_at (n N : ℕ) :
    (N:ℝ≥0∞) * (4 * ENNReal.ofReal (exp (-priceAt n N))) ≤
      ENNReal.ofReal (1/((n:ℝ)+1)^2) := by
  have h : (0:ℝ) < 4 * ((N:ℝ)+1) * ((n:ℝ)+1)^2 := by positivity
  rw [← ENNReal.ofReal_natCast N,← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  apply ENNReal.ofReal_le_ofReal
  rw [priceAt,Real.exp_neg,Real.exp_log h,←mul_assoc,←div_eq_mul_inv]
  rw [div_le_div_iff₀ h (by positivity)]
  nlinarith [sq_nonneg ((n:ℝ) + 1)]

theorem test_summable (N : ℕ → ℕ) :
    ∑' n, (N n:ℝ≥0∞) * (4 * ENNReal.ofReal (exp (-priceAt n (N n)))) ≠ ∞ := by
  have ha := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hb : Summable fun n : ℕ ↦ 1 / ((n:ℝ)+1)^2 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr ha
  exact ne_top_of_le_ne_top hb.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n ↦
    budget_at n (N n))

theorem price_le {n N d : ℕ} (h : N + 1 ≤ (n+2)^d) :
    priceAt n N ≤ log 4 + (d+2:ℝ)*log (n+2) := by
  have h₁ : (N:ℝ)+1 ≤ (n+2:ℝ)^d := by exact_mod_cast h
  have h₂ : (n+1:ℝ)^2 ≤ (n+2:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (Real.log_le_log (by positivity : 0 < 4*((N:ℝ)+1)*((n:ℝ)+1)^2)
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) h₂
      (by positivity) (by positivity))).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    log_pow,log_pow]
  push_cast
  ring

end Budget

section Simultaneous

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {A M : Type*} [MeasurableSpace A] [MeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i j : ℕ}
    {tag : Ω → M} {tape : Ω → ℕ → A}
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem menu_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (ht : Measurable tag)
    (ha : Measurable tape) {N : ℕ} (P : Fin N → Probe Ω V U W) (t : ℝ) :
    μ {x | ¬∀ i, (P i).ok μ tag tape t x} ≤ (N:ℝ≥0∞)*(4 * ENNReal.ofReal (exp (-t))) := by
  have he : {x | ¬∀ i, (P i).ok μ tag tape t x} =
      ⋃ i, {x | ¬(P i).ok μ tag tape t x} := by
    ext x
    simp
  rw [he]
  apply (measure_iUnion_fintype_le μ _).trans
  exact (Finset.sum_le_sum fun i _ ↦ (P i).budget μ ht ha t).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem simultaneous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : Measurable tag) (ha : Measurable tape)
    {N : ℕ → ℕ} (P : ∀ n, Fin (N n) → Probe Ω V U W) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i : Fin (N n), (P n i).ok μ tag tape (priceAt n (N n)) x := by
  have h := ae_eventually_notMem (ne_top_of_le_ne_top (test_summable N)
    (ENNReal.tsum_le_tsum fun n ↦ menu_bound μ ht ha (P n) (priceAt n (N n))))
  simpa only [mem_setOf_eq,not_not] using h

end Simultaneous

end Angular
end
