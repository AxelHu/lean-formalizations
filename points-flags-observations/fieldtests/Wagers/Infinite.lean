import Wagers.Scores

/-! # Singular laws and nonintegrable log likelihoods -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Singular

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ} {f g : E → ℝ}

lemma singular (h : ¬μ ≪ ν) (c : ℝ) :
    ∃ (b : ℝ) (f : E → ℝ), 0 ≤ b ∧ Measurable f ∧ (∀ x, |f x| ≤ b) ∧
      c < utility μ ν f := by
  obtain ⟨S,hs,hν,hμ⟩ : ∃ S, MeasurableSet S ∧ ν S = 0 ∧ μ S ≠ 0 := by
    by_contra! hn
    exact h (Measure.AbsolutelyContinuous.mk hn)
  have hp : 0 < μ.real S := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  obtain ⟨b,hb⟩ := exists_gt (max 0 (c / μ.real S))
  obtain ⟨hb,hc⟩ := max_lt_iff.mp hb
  let g := S.indicator (fun _ ↦ b)
  refine ⟨b,g,hb.le,measurable_const.indicator hs,?_,?_⟩
  · intro x
    by_cases hx : x ∈ S
    · simp [g,hx,abs_of_pos hb]
    simp [g,hx,hb.le]
  have he : (fun x ↦ exp (g x)) =ᵐ[ν] fun _ ↦ 1 := by
    filter_upwards [ae_iff.mpr (show ν {x | ¬x ∉ S} = 0 by simpa using hν)]
      with x hx
    simp [g,hx]
  unfold utility
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul,add_sub_cancel_right]
  unfold g
  rw [integral_indicator_const _ hs,smul_eq_mul]
  exact (div_lt_iff₀' hp).mp hc

lemma negative (ha : μ ≪ ν) : Integrable (fun x ↦ max 0 (-llr μ ν x)) μ := by
  apply (integrable_rnDeriv_smul_iff ha).mp
  have hm := (μ.measurable_rnDeriv ν).ennreal_toReal.smul
    ((measurable_const (a := (0:ℝ))).max (measurable_llr μ ν).neg)
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  let r := (μ.rnDeriv ν x).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  change ‖r • max 0 (-log r)‖ ≤ (1:ℝ)
  rw [smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg hr (le_max_left _ _)),mul_max_of_nonneg _ _ hr,mul_zero]
  refine max_le zero_le_one ?_
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_mul]; exact zero_le_one
  have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h'
  exact (mul_le_mul_of_nonneg_left (h'.trans (sub_le_self _ zero_le_one)) h.le).trans_eq
    (mul_inv_cancel₀ h.ne')

end Singular

section Unbounded

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ} {f g : E → ℝ}

lemma large_integral (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hn : ¬ Integrable f μ)
    (c : ℝ) : ∃ n : ℕ, c < ∫ x, min (n:ℝ) (f x) ∂μ := by
  let F := fun (n : ℕ) (x : E) ↦ min (n:ℝ) (f x)
  have h₀ (n x) : 0 ≤ F n x := le_min (Nat.cast_nonneg _) (hp _)
  have h₁ (n : ℕ) : Measurable (F n) := measurable_const.min hm
  have h₂ (n : ℕ) : Integrable (F n) μ :=
    int (h₁ n) (fun x ↦ by rw [abs_of_nonneg (h₀ n x)]; exact min_le_left _ _)
  let H := fun n x ↦ ENNReal.ofReal (F n x)
  have hH : Monotone H := fun _ _ h x ↦ ENNReal.ofReal_le_ofReal
    (min_le_min (Nat.cast_le.mpr h) le_rfl)
  have he (x : E) : ENNReal.ofReal (f x) = ⨆ n, H n x := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
    obtain ⟨n,h⟩ := exists_nat_gt (f x)
    exact le_iSup_of_le n (le_of_eq (by simp only [H,F,min_eq_right h.le]))
  by_contra! hc
  apply hn
  have h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal c := by
    simp_rw [he]
    rw [lintegral_iSup (fun n ↦ (h₁ n).ennreal_ofReal) hH]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (h₂ n) (ae_of_all _ (h₀ n))]
    exact ENNReal.ofReal_le_ofReal (hc n)
  have hi := (integrable_toReal_iff hm.ennreal_ofReal.aemeasurable
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_ne_top))).mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  exact hi.congr (ae_of_all _ (fun x ↦ ENNReal.toReal_ofReal (hp x)))

end Unbounded

section Infinite

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ} {f g : E → ℝ}

lemma infinite_score (ht : klDiv μ ν = ∞) (c : ℝ) :
    ∃ (b : ℝ) (f : E → ℝ), 0 ≤ b ∧ Measurable f ∧ (∀ x, |f x| ≤ b) ∧
      c < utility μ ν f := by
  by_cases ha : μ ≪ ν
  case neg => exact singular ha c
  have hn : ¬ Integrable (llr μ ν) μ := (klDiv_eq_top_iff.mp ht) ha
  let w := fun x ↦ max 0 (llr μ ν x)
  have hm : Measurable w := measurable_const.max (measurable_llr _ _)
  have hi : ¬ Integrable w μ := by
    intro h
    apply hn
    exact (h.sub (negative ha)).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply,w]
      rcases le_total 0 (llr μ ν x) with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
      rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg])
  obtain ⟨n,hc⟩ := large_integral hm (fun _ ↦ le_max_left _ _) hi (c+1)
  let g := fun x ↦ min (n:ℝ) (w x)
  have hg : Measurable g := measurable_const.min hm
  have hb (x) : |g x| ≤ n := by
    rw [abs_of_nonneg (show 0 ≤ g x from le_min (Nat.cast_nonneg _) (le_max_left _ _))]
    exact min_le_left _ _
  have hu : (∫ x, exp (g x) ∂ν) ≤ 1+1 := by
    have hρ : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
    refine (integral_mono_ae (exp_int hg hb) (hρ.add (integrable_const 1)) ?_).trans_eq ?_
    · filter_upwards [exp_llr μ ν] with x hx
      simp only [Pi.add_apply]
      refine (exp_le_exp.mpr (min_le_right (n:ℝ) (w x))).trans ?_
      unfold w
      rw [Real.exp_monotone.map_max,exp_zero,hx]
      exact max_le (le_add_of_nonneg_left ENNReal.toReal_nonneg)
        (by split
            · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
            exact le_add_of_nonneg_right zero_le_one)
    simp only [Pi.add_apply]
    rw [integral_add hρ (integrable_const _),Measure.integral_toReal_rnDeriv ha]
    simp
  refine ⟨n,g,Nat.cast_nonneg _,hg,hb,?_⟩
  change c+1 < ∫ x, g x ∂μ at hc
  unfold utility
  linarith only [hc,hu]

end Infinite

end Wagers
end
