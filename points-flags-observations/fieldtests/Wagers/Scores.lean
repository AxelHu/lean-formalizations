import Wagers.Approximation

/-! # Truncated likelihoods and the exponential fee -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Truncate

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ} {f g : E → ℝ}

def trunc (μ ν : Measure E) (n : ℕ) (x : E) :=
  if μ.rnDeriv ν x = 0 then -(n:ℝ) else clip n (llr μ ν x)

lemma trunc_m (μ ν : Measure E) (n : ℕ) : Measurable (trunc μ ν n) := by
  unfold trunc clip
  exact Measurable.ite (measurableSet_eq_fun (μ.measurable_rnDeriv ν) measurable_const)
    measurable_const (measurable_const.max (measurable_const.min (measurable_llr _ _)))

lemma trunc_bound (μ ν : Measure E) (n : ℕ) (x : E) : |trunc μ ν n x| ≤ n := by
  unfold trunc
  split
  · rw [abs_neg,abs_of_nonneg (by positivity)]
  exact clip_bound (by positivity) _

lemma score_limit (ha : μ ≪ ν) (hi : Integrable (llr μ ν) μ) :
    Tendsto (fun n ↦ ∫ x, trunc μ ν n x ∂μ) atTop (𝓝 (∫ x, llr μ ν x ∂μ)) := by
  have hpos : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≠ 0 := by
    filter_upwards [exp_llr_of_ac μ ν ha] with x hx
    intro hh
    rw [hh,ENNReal.toReal_zero] at hx
    exact (exp_pos _).ne' hx
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦
    (trunc_m μ ν n).aestronglyMeasurable) hi.norm (fun n ↦ ?_) ?_
  · filter_upwards [hpos] with x hx
    rw [trunc,if_neg hx,Real.norm_eq_abs,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · exact le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg _)) (neg_abs_le _))
    exact max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _))
      ((min_le_right _ _).trans (le_abs_self _))
  filter_upwards [hpos] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |llr μ ν x|)]
    with n hn
  rw [trunc,if_neg hx,clip,min_eq_right (abs_le.mp hn).2,max_eq_right (abs_le.mp hn).1]

lemma exp_int {ρ : Measure E} [IsFiniteMeasure ρ] (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ b) : Integrable (fun x ↦ exp (f x)) ρ :=
  (integrable_const (exp b)).mono' hm.exp.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (abs_le.mp (hf x)).2)

lemma exp_price (ha : μ ≪ ν) (n : ℕ) :
    (∫ x, exp (trunc μ ν n x) ∂ν) ≤ 1 + exp (-(n:ℝ)) := by
  have hi : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  refine le_trans (integral_mono_ae (exp_int (trunc_m μ ν n) (trunc_bound _ _ _))
    (hi.add (integrable_const (exp (-(n:ℝ))))) ?_) ?_
  · filter_upwards [exp_llr μ ν] with x hx
    simp only [Pi.add_apply,trunc]
    split
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    next h =>
      rw [if_neg h] at hx
      rw [clip]
      rcases le_total (min (n:ℝ) (llr μ ν x)) (-(n:ℝ)) with hn | hn
      · rw [max_eq_left hn]
        exact le_add_of_nonneg_left ENNReal.toReal_nonneg
      rw [max_eq_right hn]
      exact (exp_le_exp.mpr (min_le_right _ _)).trans
        (hx.le.trans (le_add_of_nonneg_right (exp_pos _).le))
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _),Measure.integral_toReal_rnDeriv ha]
  simp

end Truncate

section ApproxPrice

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ} {f g : E → ℝ}

def utility (μ ν : Measure E) (f : E → ℝ) :=
  (∫ x, f x ∂μ) + 1 - ∫ x, exp (f x) ∂ν

lemma exp_cost (x : ℝ) (h : x ≤ b) (y : ℝ) :
    exp x ≤ exp y + exp b * ‖y-x‖ := by
  rw [Real.norm_eq_abs]
  by_cases hy : y ≤ x
  case neg => exact (exp_le_exp.mpr (le_of_not_ge hy)).trans (le_add_of_nonneg_right (by positivity))
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x)=y by ring] at hh
  have h₀ := mul_le_mul (exp_le_exp.mpr h) (neg_le_abs (y-x)) (neg_nonneg.mpr (sub_nonpos.mpr hy)) (exp_pos b).le
  linarith only [hh,h₀]

lemma int {ρ : Measure E} [IsFiniteMeasure ρ] (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ b) : Integrable f ρ :=
  (integrable_const b).mono' hm.aestronglyMeasurable (ae_of_all _ hf)

lemma close (hm : Measurable f) (hf : ∀ x, |f x| ≤ b)
    (hm' : Measurable g) (hg : ∀ x, |g x| ≤ b) :
    utility μ ν f ≤ utility μ ν g +
      (1+exp b)*(∫ x, ‖f x-g x‖ ∂(μ+ν)) := by
  let r := fun x ↦ ‖f x-g x‖
  have hi (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable r ρ :=
    ((int hm hf).sub (int hm' hg)).norm
  have h₀ : (∫ x, f x ∂μ) - ∫ x, g x ∂μ ≤ ∫ x, r x ∂μ := by
    rw [← integral_sub (int hm hf) (int hm' hg)]
    exact integral_mono ((int hm hf).sub (int hm' hg)) (hi μ) fun _ ↦ le_abs_self _
  have h₁ : (∫ x, exp (g x) ∂ν) ≤
      (∫ x, exp (f x) ∂ν) + exp b * ∫ x, r x ∂ν := by
    rw [← integral_const_mul,← integral_add (exp_int hm hf) ((hi ν).const_mul _)]
    exact integral_mono (exp_int hm' hg) ((exp_int hm hf).add ((hi ν).const_mul _))
      fun x ↦ exp_cost (g x) (abs_le.mp (hg x)).2 (f x)
  rw [integral_add_measure (hi μ) (hi ν)]
  have hr (ρ : Measure E) : 0 ≤ ∫ x, r x ∂ρ := integral_nonneg (fun _ ↦ norm_nonneg _)
  unfold utility
  linarith only [h₀,h₁,hr ν,mul_nonneg (exp_pos b).le (hr μ)]

end ApproxPrice

end Wagers
end
