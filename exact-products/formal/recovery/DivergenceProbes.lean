import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-! ### KLScore -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


namespace KLTest


def score (r t : ℝ) := r * t + 1 - exp t

lemma score_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : score r t ≤ klFun r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h,klFun_zero]
    simp only [score,zero_mul,zero_add]
    exact sub_le_self _ (exp_pos _).le
  have l := log_le_sub_one_of_pos (div_pos (exp_pos t) h)
  rw [Real.log_div (exp_pos _).ne' h.ne',Real.log_exp] at l
  have v := (le_div_iff₀ h).mp (le_sub_iff_add_le.mp l)
  unfold klFun score
  nlinarith

def test (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then - (n : ℝ) else if |log r| ≤ n then log r else 0

lemma measurable_test (n : ℕ) : Measurable (test n) := by
  unfold test
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_log) measurable_const)
      measurable_log measurable_const)

lemma bound_test (n : ℕ) (r : ℝ) : |test n r| ≤ n := by
  unfold test
  split
  · simp
  split
  · assumption
  simp

lemma score_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ score r (test n r) := by
  unfold test
  split
  · next h =>
      rw [h,score,zero_mul,zero_add]
      exact sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))
  · next h =>
      split
      · rw [score,exp_log (lt_of_le_of_ne hr (Ne.symm h))]
        have u := klFun_nonneg hr
        unfold klFun at u
        linarith
      simp [score]

lemma score_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ score r (test n r)) atTop (𝓝 (klFun r)) := by
  by_cases h : r = 0
  · subst r
    have ne : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    simpa [test,score,klFun_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_exp_atBot.comp ne)
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |log r|)]
    with n hn
  rw [test,if_neg h,if_pos hn,score,exp_log (lt_of_le_of_ne hr (Ne.symm h))]
  unfold klFun
  ring

end KLTest

end FlagRecovery.PositionTail
end

/-! ### KLEstimate -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


namespace KLTest


variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : X → ℝ} {b : ℝ}

/-- Exponentials of bounded measurable probes suffice. -/
def Bounds (P Q : Measure X) (b : ℝ) : Prop :=
  ∀ (f : X → ℝ) (_ : Measurable f) (K : ℝ) (_ : ∀ x, |f x| ≤ K),
    (∫ x, f x ∂P) + 1 ≤ b + ∫ x, exp (f x) ∂Q

lemma assess (h : P ≪ Q) (hf : Measurable f) {K : ℝ} (hk : ∀ x, |f x| ≤ K) :
    Integrable (fun x ↦ score ((P.rnDeriv Q x).toReal) (f x)) Q ∧
    (∫ x, score ((P.rnDeriv Q x).toReal) (f x) ∂Q) =
      (∫ x, f x ∂P) + 1 - ∫ x, exp (f x) ∂Q := by
  have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable K
    (ae_of_all _ fun x ↦ by simpa using hk x)
  have hu := (integrable_toReal_rnDeriv_mul_iff h).mpr hi
  have he : Integrable (fun x ↦ exp (f x)) Q :=
    Integrable.of_bound hf.exp.aestronglyMeasurable (exp K) <| ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hk x))
  refine ⟨(hu.add (integrable_const 1)).sub he,?_⟩
  have ha : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * f x + 1) Q :=
    hu.add (integrable_const 1)
  unfold score
  rw [integral_sub ha he,
    integral_add hu (integrable_const 1),integral_toReal_rnDeriv_mul h]
  simp

lemma upper (hb : 0 ≤ b) (h : klDiv P Q ≤ ENNReal.ofReal b) :
    Bounds P Q b := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hm := (integrable_klFun_rnDeriv_iff ha).mpr hi
  rw [klDiv_eq_lintegral_klFun_of_ac ha, ← ofReal_integral_eq_lintegral_ofReal hm
    (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg),ENNReal.ofReal_le_ofReal_iff hb] at h
  intro f hf K hk
  obtain ⟨hf',he⟩ := assess ha hf hk
  have hu := (integral_mono hf' hm fun _ ↦ score_le ENNReal.toReal_nonneg _).trans h
  rw [he] at hu
  exact sub_le_iff_le_add.mp hu

lemma Bounds.ac (h : Bounds P Q b) : P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_
  by_contra hn
  have hp : 0 < P.real s := ENNReal.toReal_pos hn (measure_ne_top _ _)
  let t := (b + 1) / P.real s
  let f := s.indicator fun _ ↦ t
  have hf : Measurable f := measurable_const.indicator hs
  have hk (x) : |f x| ≤ |t| := by
    by_cases hm : x ∈ s <;> simp [f,hm]
  have hu := h f hf _ hk
  have hq : (fun x ↦ exp (f x)) =ᵐ[Q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [show ∀ᵐ x ∂Q, x ∉ s from ae_iff.mpr (by simpa using hz)] with x hx
    have hn' : x ∉ s := hx
    simp [f,hn']
  have hv : (∫ x, f x ∂P) = b + 1 := by
    unfold f
    rw [integral_indicator_const _ hs,
      smul_eq_mul]
    exact mul_div_cancel₀ _ hp.ne'
  rw [hv,integral_congr_ae hq] at hu
  norm_num at hu


lemma Bounds.div_le (h : Bounds P Q b) : klDiv P Q ≤ ENNReal.ofReal b := by
  have ha := h.ac
  let r := fun x ↦ (P.rnDeriv Q x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let f := fun (n : ℕ) x ↦ test n (r x)
  let F := fun n x ↦ ENNReal.ofReal (score (r x) (f n x))
  have hf (n) : Measurable (f n) := (measurable_test n).comp hr
  have hF (n) : Measurable (F n) :=
    (((hr.mul (hf n)).add measurable_const).sub (hf n).exp).ennreal_ofReal
  have he (x) : liminf (fun n ↦ F n x) atTop = ENNReal.ofReal (klFun (r x)) :=
    (ENNReal.tendsto_ofReal (score_tendsto (r := r x) ENNReal.toReal_nonneg)).liminf_eq
  rw [klDiv_eq_lintegral_klFun_of_ac ha]
  refine le_trans ?_ ((lintegral_liminf_le (μ := Q) hF).trans ?_)
  · exact lintegral_mono fun x ↦ (he x).ge
  refine liminf_le_of_le (by isBoundedDefault) fun a hu ↦ ?_
  obtain ⟨n,hn⟩ := hu.exists
  have hk (x) : |f n x| ≤ n := bound_test n _
  obtain ⟨hi,hs⟩ := assess ha (hf n) hk
  apply le_trans hn
  unfold F r
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ score_nonneg n ENNReal.toReal_nonneg),hs]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr (h _ (hf n) _ hk))

end KLTest

end FlagRecovery.PositionTail
end
