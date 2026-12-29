import SimultaneousRates
import ComplexPowers
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
## The finite-alphabet contracting-word criterion

The liminf is taken in the extended order. In particular, growth to positive
infinity cannot masquerade as a lower limit of zero. The normalized logarithm
uses base two for the norm and natural logarithms in the scale.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal

namespace FlagRecovery.Barrier.Passage
open Address

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Formula valid above exp(1). The values at early times do not affect a liminf. -/
def iteratedScale (n : ℕ) : ℝ := Real.sqrt (2 * n * Real.log (Real.log n))

theorem iteratedScale_large {n : ℕ} (h : Real.exp 1 < (n : ℝ)) :
    iteratedScale n = Real.sqrt 2 * wave n ∧ 0 < iteratedScale n := by
  have pos := (Real.exp_pos _).trans h
  have ll := Real.log_pos ((Real.lt_log_iff_exp_lt pos).mpr h)
  unfold iteratedScale
  constructor
  · rw [wave_large h.le, Real.sqrt_mul (by positivity : 0 ≤ 2 * (n : ℝ)),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  · exact Real.sqrt_pos_of_pos (by positivity)

/-- The lower envelope of the log norm in the normalization of Theorem 1.1. -/
def logLower (T : I → V →L[ℝ] V) (ω : ℕ → I) : EReal :=
  liminf (fun n : ℕ =>
    ((Real.logb 2 ‖prodOp T (readWord ω n)‖ / iteratedScale n : ℝ) : EReal)) atTop

/-- The lower envelope of the norm itself. -/
def normLower (T : I → V →L[ℝ] V) (ω : ℕ → I) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ENNReal.ofReal ‖prodOp T (readWord ω n)‖) atTop

section Paths

variable {T : I → V →L[ℝ] V} {ω : ℕ → I} {c : ℝ}

/-- The loss in changing conventions is the exact factor log(2) sqrt(2). -/
theorem logLower_of_hits (hc : 0 < c)
    (hit : ∀ A : ℝ, ∀ m : ℕ, ∃ n ≥ m,
      logOp T (readWord ω n) + c * wave n ≤ -A) :
    logLower T ω ≤ ((-(c / (Real.log 2 * Real.sqrt 2)) : ℝ) : EReal) := by
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have many : ∃ᶠ n : ℕ in atTop, logOp T (readWord ω n) + c * wave n ≤ 0 := by
    simpa only [frequently_atTop, neg_zero] using hit 0
  have late := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (Real.exp 1)
  apply liminf_le_of_frequently_le'
  refine (many.and_eventually late).mono ?_
  rintro n ⟨hn, hlarge⟩
  obtain ⟨scale, pos⟩ := iteratedScale_large hlarge
  apply EReal.coe_le_coe
  rw [Real.logb, div_le_iff₀ pos, div_le_iff₀ logtwo, scale]
  have eq : -(c / (Real.log 2 * Real.sqrt 2)) * (Real.sqrt 2 * wave n) * Real.log 2 =
      -(c * wave n) := by
    field_simp
  rw [eq]
  exact (le_neg_iff_add_nonpos_right.mpr hn)

theorem normLower_of_hits (hc : 0 < c)
    (hit : ∀ A : ℝ, ∀ m : ℕ, ∃ n ≥ m,
      logOp T (readWord ω n) + c * wave n ≤ -A) :
    normLower T ω = 0 := by
  apply le_antisymm _ bot_le
  by_contra! bad
  obtain ⟨r, _, pr, small⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
  apply small.not_ge
  apply liminf_le_of_frequently_le'
  rw [frequently_atTop]
  intro m
  obtain ⟨n, hnm, hn⟩ := hit (-Real.log r) m
  refine ⟨n, hnm, ENNReal.ofReal_le_ofReal ?_⟩
  have hr := ENNReal.ofReal_pos.mp pr
  by_contra! large
  have gap := Real.log_lt_log hr large
  rw [logOp, height, neg_neg] at hn
  exact gap.not_ge ((le_add_of_nonneg_right (mul_nonneg hc.le (wave_nonneg _))).trans hn)

variable [Nontrivial V]

theorem small_word_of_logLower (h : logLower T ω < 0) :
    ∃ w : List I, w ≠ [] ∧ ‖prodOp T w‖ < 1 := by
  by_contra! none
  apply h.not_ge
  refine le_liminf_of_le (h := ?_)
  apply Eventually.of_forall
  intro n
  have one : 1 ≤ ‖prodOp T (readWord ω n)‖ := by
    by_contra! lt
    exact lt.not_ge (none _ (small_word_nonempty lt))
  exact EReal.coe_nonneg.mpr (div_nonneg
    (div_nonneg (Real.log_nonneg one) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    (Real.sqrt_nonneg _))

theorem small_word_of_normLower (h : normLower T ω = 0) :
    ∃ w : List I, w ≠ [] ∧ ‖prodOp T w‖ < 1 := by
  have le : normLower T ω < 1 := h.trans_lt zero_lt_one
  unfold normLower at le
  obtain ⟨n, hn⟩ := (frequently_lt_of_liminf_lt (h := le)).exists
  have lt := ENNReal.ofReal_lt_one.mp hn
  exact ⟨_, small_word_nonempty lt, lt⟩

end Paths

section Finite

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
  [Nontrivial V] [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

theorem binary_growth (inj : ∀ i, Function.Injective (T i)) :
    ∀ᵐ ω ∂iid p, Tendsto
      (fun n : ℕ => Real.logb 2 ‖prodOp T (readWord ω n)‖ / n)
      atTop (𝓝 (exponent (law p hp) T / Real.log 2)) := by
  filter_upwards [logarithm_window p hp inj] with ω hω
  simpa only [Real.logb, logOp, height, div_right_comm _ _ (Real.log 2)]
    using hω.limit.div_const (Real.log 2)

theorem exponent_eq_zero_of_binary_growth (inj : ∀ i, Function.Injective (T i))
    (zero : ∀ᵐ ω ∂iid p, Tendsto
      (fun n : ℕ => Real.logb 2 ‖prodOp T (readWord ω n)‖ / n) atTop (𝓝 0)) :
    exponent (law p hp) T = 0 := by
  obtain ⟨_, e, h⟩ := ((binary_growth p hp inj).and zero).exists
  exact (div_eq_zero_iff.mp (tendsto_nhds_unique e h)).resolve_right
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (b : Module.Basis ι ℝ V)

/-- The sign criterion also holds at any nonpositive rate. The uniform
coefficient need not be optimal. -/
theorem finite_word_criterion (inj : ∀ i, Function.Injective (T i))
    (lo : exponent (law p hp) T ≤ 0) :
    List.TFAE [
      Excursions p (logOp T),
      ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂iid p, logLower T ω ≤ ((-δ : ℝ) : EReal),
      ∀ᵐ ω ∂iid p, logLower T ω < 0,
      ∀ᵐ ω ∂iid p, normLower T ω = 0,
      ∃ w : List I, w ≠ [] ∧ ‖prodOp T w‖ < 1,
      ∃ w : List I, w ≠ [] ∧ spectralRadius ℂ (complexMatrix b (prodOp T w)) < 1] := by
  tfae_have 1 → 2
  | ⟨c, hc, hit⟩ => by
    have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨c / (Real.log 2 * Real.sqrt 2), by positivity, ?_⟩
    filter_upwards [hit] with ω hw
    exact logLower_of_hits hc hw
  tfae_have 2 → 3
  | ⟨δ, hδ, ae⟩ => by
    filter_upwards [ae] with ω hw
    exact hw.trans_lt ((EReal.coe_lt_coe (neg_neg_of_pos hδ)).trans_eq EReal.coe_zero)
  tfae_have 3 → 5 := fun h => small_word_of_logLower h.exists.choose_spec
  tfae_have 5 → 1 := fun ⟨w, _, hw⟩ => (op_excursions p hp inj lo).mpr ⟨w, hw⟩
  tfae_have 1 → 4
  | ⟨_, hc, hit⟩ => by
    filter_upwards [hit] with ω hw
    exact normLower_of_hits hc hw
  tfae_have 4 → 5 := fun h => small_word_of_normLower h.exists.choose_spec
  tfae_have 5 ↔ 6 := contracting_spectral b T
  tfae_finish

include hp in
/-- The sign of the liminf in the four conditions of Theorem 1.1, with its
binary logarithms, natural iterated logs and pathwise zero rate. -/
theorem zero_growth_criterion (inj : ∀ i, Function.Injective (T i))
    (zero : ∀ᵐ ω ∂iid p, Tendsto
      (fun n : ℕ => Real.logb 2 ‖prodOp T (readWord ω n)‖ / n) atTop (𝓝 0)) :
    List.TFAE [
      ∀ᵐ ω ∂iid p, logLower T ω < 0,
      ∀ᵐ ω ∂iid p, normLower T ω = 0,
      ∃ w : List I, w ≠ [] ∧ ‖prodOp T w‖ < 1,
      ∃ w : List I, w ≠ [] ∧ spectralRadius ℂ (complexMatrix b (prodOp T w)) < 1] := by
  have all := finite_word_criterion p hp b inj (exponent_eq_zero_of_binary_growth p hp inj zero).le
  tfae_have 1 ↔ 2 := all.out 2 3
  tfae_have 2 ↔ 3 := all.out 3 4
  tfae_have 3 ↔ 4 := all.out 4 5
  tfae_finish

end Finite

section Recurrence

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
  [Nontrivial V] [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

/-- Infinitely many visits to the open unit ball on a set of positive
probability suffice to force both deterministic conditions. No drift is
assumed here. -/
theorem unit_visits_force (inj : ∀ i, Function.Injective (T i))
    (visits : ∃ᶠ ω in ae (iid p), ∃ᶠ n : ℕ in atTop, ‖prodOp T (readWord ω n)‖ < 1) :
    exponent (law p hp) T ≤ 0 ∧ ∃ w : List I, w ≠ [] ∧ ‖prodOp T w‖ < 1 := by
  obtain ⟨ω, hw, hr⟩ := (visits.and_eventually (logarithm_window p hp inj)).exists
  obtain ⟨m, hm⟩ := hw.exists
  refine ⟨?_, _, small_word_nonempty hm, hm⟩
  by_contra! pos
  obtain ⟨n, hn, growth⟩ := (hw.and_eventually (hr.limit.eventually_const_lt pos)).exists
  have neg := Real.log_neg (norm_pos_iff.mpr (inj_nonzero (prod_inj inj _))) hn
  exact growth.not_ge (div_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg _))

/-- A positive chance of recurrent strict contraction already implies
almost-sure excursions with a common positive iterated-logarithm gain. -/
theorem recurrent_unit_iff (inj : ∀ i, Function.Injective (T i)) :
    List.TFAE [
      ∃ᶠ ω in ae (iid p), ∃ᶠ n : ℕ in atTop, ‖prodOp T (readWord ω n)‖ < 1,
      exponent (law p hp) T ≤ 0 ∧ ∃ w : List I, w ≠ [] ∧ ‖prodOp T w‖ < 1,
      Excursions p (logOp T),
      ∀ᵐ ω ∂iid p, normLower T ω = 0] := by
  tfae_have 1 → 2 := unit_visits_force p hp inj
  tfae_have 2 → 3 := fun ⟨lo, w, _, h⟩ => (op_excursions p hp inj lo).mpr ⟨w, h⟩
  tfae_have 3 → 4
  | ⟨_, hc, hit⟩ => by
    filter_upwards [hit] with ω hw
    exact normLower_of_hits hc hw
  tfae_have 4 → 1
  | h => by
    refine h.frequently.mono ?_
    intro ω hw
    have small : normLower T ω < 1 := hw.trans_lt zero_lt_one
    unfold normLower at small
    exact (frequently_lt_of_liminf_lt (h := small)).mono
      fun _ hn => ENNReal.ofReal_lt_one.mp hn
  tfae_finish

end Recurrence

section NonzeroDrift

theorem scale_sublinear :
    Tendsto (fun n : ℕ => iteratedScale n / n) atTop (𝓝[>] 0) := by
  have late := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (Real.exp 1)
  have small : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have over : Tendsto (fun n : ℕ => Real.sqrt (2 * (Real.log n / n))) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (small.const_mul 2).sqrt
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds over
    · exact Eventually.of_forall fun n =>
        div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    filter_upwards [late] with n hn
    have pos := (Real.exp_pos _).trans hn
    have ll := (Real.lt_log_iff_exp_lt pos).mpr hn
    have hll := Real.log_pos ll
    have eq : iteratedScale n / n = Real.sqrt (2 * (Real.log (Real.log n) / n)) := by
      unfold iteratedScale
      calc
        _ = Real.sqrt (2 * n * Real.log (Real.log n)) / Real.sqrt ((n:ℝ)^2) := by
          rw [Real.sqrt_sq pos.le]
        _ = _ := by
          rw [← Real.sqrt_div (by positivity : 0 ≤ 2 * (n:ℝ) * Real.log (Real.log n))]
          congr 1
          field_simp
    rw [eq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_self (by linarith : 0 ≤ Real.log n)) pos.le)
      (by norm_num))
  · filter_upwards [late] with n hn
    exact div_pos (iteratedScale_large hn).2 ((Real.exp_pos _).trans hn)

theorem inv_scale_atTop :
    Tendsto (fun n : ℕ => (n:ℝ) / iteratedScale n) atTop atTop := by
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp scale_sublinear

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
  [Nontrivial V] [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

theorem negative_drift (inj : ∀ i, Function.Injective (T i))
    (neg : exponent (law p hp) T < 0) :
    ∀ᵐ ω ∂iid p, logLower T ω = ⊥ := by
  filter_upwards [binary_growth p hp inj] with ω hw
  have h := hw.neg_mul_atTop (div_neg_of_neg_of_pos neg (Real.log_pos (by norm_num)))
    inv_scale_atTop
  apply Tendsto.liminf_eq
  apply EReal.tendsto_coe_nhds_bot_iff.mpr
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_div_cancel₀ (by positivity : (n:ℝ) ≠ 0)

theorem positive_drift (inj : ∀ i, Function.Injective (T i))
    (pos : 0 < exponent (law p hp) T) :
    ∀ᵐ ω ∂iid p, logLower T ω = ⊤ := by
  filter_upwards [binary_growth p hp inj] with ω hw
  have h := hw.pos_mul_atTop (div_pos pos (Real.log_pos (by norm_num))) inv_scale_atTop
  apply Tendsto.liminf_eq
  apply EReal.tendsto_coe_nhds_top_iff.mpr
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_div_cancel₀ (by positivity : (n:ℝ) ≠ 0)

end NonzeroDrift

end FlagRecovery.Barrier.Passage
end
