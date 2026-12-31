import Likelihood.Iteration

/-! # Almost sure upper prefix bounds -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Subpower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}
    {x : Ω} {n : ℕ}

def size (t : ℝ) := ENNReal.ofReal (exp t)

lemma size_pos (t : ℝ) : 0 < size t := ENNReal.ofReal_pos.mpr (exp_pos _)
lemma size_neg (t : ℝ) : size (-t) = (size t)⁻¹ := by
  rw [size,size,exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos t)]
lemma size_add (t s : ℝ) : size (t+s) = size t * size s := by
  rw [size,size,size,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem subpower {u : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (u n))
    (hi : ∀ n, (∫⁻ x, u n x ∂μ) ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, u n x ≤ size (r * n) := by
  let E := fun n : ℕ ↦ {x | size (r * n) ≤ u n x}
  have hb (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (exp (-r) ^ n) := by
    have he := (meas_ge_le_lintegral_div (hm n).aemeasurable
      (size_pos (r*n)).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (hi n) _)
    apply he.trans_eq
    rw [one_div,← size_neg,size,← Real.exp_nat_mul]
    ring_nf
  have hh : (∑' n, μ (E n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    exact (summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos hr))).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hh] with x hx
  filter_upwards [hx] with n hn
  exact (lt_of_not_ge hn).le

end Subpower

section FactorLaw

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

def pair (v : (ℕ → A) → Y) (n : ℕ) (w : ℕ → A) := (v w,takeWord n w)

lemma pair_m (hv : Measurable v) (n : ℕ) : Measurable (pair v n) :=
  hv.prodMk (measurable_takeWord _)

def prior (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (n : ℕ) :=
  ((iid p).map v).prod (wordsLaw p n)

def likelihood (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (n : ℕ) :=
  ((iid p).map (pair v n)).rnDeriv (prior p v n) ∘ pair v n

lemma likelihood_m (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (n : ℕ) :
    Measurable (likelihood p v n) :=
  (Measure.measurable_rnDeriv ..).comp (pair_m hv n)

theorem integrate (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (ha : (iid p).map (read v) ≪ p.prod ((iid p).map v)) (n : ℕ)
    {H : Y × (Fin n → A) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ w, weight p v n w * H (pair v n w) ∂iid p) ≤ ∫⁻ t, H t ∂prior p v n := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  exact (tilt hv hU he ha n (hh.comp measurable_swap)).trans_eq
    (Measure.measurePreserving_swap.lintegral_comp hh)

theorem test (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (ha : (iid p).map (read v) ≪ p.prod ((iid p).map v)) (n : ℕ) :
    ∫⁻ w, weight p v n w * likelihood p v n w ∂iid p ≤ 1 := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) (pair_m hv n).aemeasurable
  let P := (iid p).map (pair v n)
  let Q := prior p v n
  haveI : IsProbabilityMeasure Q := by unfold Q prior; infer_instance
  apply le_trans (integrate hv hU he ha n (Measure.measurable_rnDeriv P Q))
  have h := Measure.withDensity_rnDeriv_le P Q univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at h
  exact h

end FactorLaw

section FullLaw

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

theorem dominated (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (ha : (iid p).map (read v) ≪ p.prod ((iid p).map v)) (n : ℕ) :
    (iid p).map (pair v n) ≪ prior p v n := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS h0
  let H := S.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hm : Measurable H := measurable_const.indicator hS
  have hh := integrate hv hU he ha n hm
  have hz : (∫⁻ z, H z ∂prior p v n) = 0 := (lintegral_indicator_one hS).trans h0
  have ht := (lintegral_eq_zero_iff ((weight_m p hv n).mul (hm.comp (pair_m hv n)))).mp
    (nonpos_iff_eq_zero.mp (hh.trans_eq hz))
  rw [Measure.map_apply (pair_m hv n) hS,← ae_eq_empty]
  filter_upwards [ht] with w hw
  change weight p v n w * H (pair v n w) = 0 at hw
  change (pair v n w ∈ S) = False
  apply eq_false
  intro h
  rw [show H (pair v n w) = 1 from indicator_of_mem h _,mul_one] at hw
  exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' hw

end FullLaw

section PrefixBound

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

lemma compare {x : ℝ≥0∞} {t u s : ℝ} (h : size (-s) * x ≤ size t)
    (hu : s ≤ u) : x ≤ size (u + t) := by
  have hs := size_pos s
  calc
    x = size s * (size (-s) * x) := by
      rw [size_neg,← mul_assoc,ENNReal.mul_inv_cancel hs.ne' ENNReal.ofReal_ne_top,one_mul]
    _ ≤ size u * size t := (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hu)) _).trans (mul_le_mul_right h _)
    _ = _ := (size_add u t).symm

variable [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}

/-- The log likelihood of the observed word and point has upper rate at
most the one-letter information, almost surely. No inverse is used. -/
theorem prefix_bound (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) (hr : s < r) :
    (∀ n, (iid p).map (pair v n) ≪ prior p v n) ∧
    ∀ᵐ w ∂iid p, ∀ᶠ n in atTop, likelihood p v n w ≤ ENNReal.ofReal (exp (r*n)) := by
  obtain ⟨ha,hℓ,hmean⟩ := cost hv hm hi hs
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  have hk := subpower (u := fun n w ↦ weight p v n w * likelihood p v n w)
    (fun n ↦ (weight_m p hv n).mul (likelihood_m p hv n)) (test hv hU he ha) (sub_pos.mpr hq')
  have hl := upper (ergodic p) ((one_m p v).comp (read_m hv)) hℓ (hmean.trans_lt hq)
  refine ⟨dominated hv hU he ha,?_⟩
  filter_upwards [hk,hl] with w h₁ h₂
  filter_upwards [h₁,h₂] with n h₁' h₂'
  have h := compare (s := score (tailSeq 1) (logStep p v) n w)
    (t := (r-q)*n) (x := likelihood p v n w) h₁' h₂'
  rw [show q*n + (r-q)*n = r*n by ring] at h
  exact h

end PrefixBound

section MeanScore

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}
    {x : Ω} {n : ℕ}

theorem expected (ht : MeasurePreserving T μ μ)
    (hf : Measurable f) (hi : Integrable f μ) (n : ℕ) :
    Integrable (score T f n) μ ∧
    (∫ x, score T f n x ∂μ) = n * (∫ x, f x ∂μ) := by
  have he (i : ℕ) := ht.iterate i
  have hu (i : ℕ) : Integrable (fun x ↦ f (T^[i] x)) μ :=
    (he i).integrable_comp_of_integrable hi
  have hh (i : ℕ) : (∫ x, f (T^[i] x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map (he i).measurable.aemeasurable hf.aestronglyMeasurable,(he i).map_eq]
  unfold score
  refine ⟨integrable_finset_sum _ fun i _ ↦ hu i,?_⟩
  rw [integral_finset_sum _ (fun i _ ↦ hu i)]
  simp only [hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end MeanScore

section LogRatio

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

def logRatio (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (n : ℕ) :=
  llr ((iid p).map (pair v n)) (prior p v n) ∘ pair v n

lemma ratio_m (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (n : ℕ) :
    Measurable (logRatio p v n) :=
  (measurable_llr ..).comp (pair_m hv n)

lemma exp_ratio (hv : Measurable v) (ha : (iid p).map (pair v n) ≪ prior p v n) :
    ∀ᵐ w ∂iid p, size (logRatio p v n w) = likelihood p v n w := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) (pair_m hv n).aemeasurable
  let P := (iid p).map (pair v n)
  let Q := prior p v n
  haveI : IsProbabilityMeasure Q := by unfold Q prior; infer_instance
  have he := exp_llr_of_ac P Q ha
  have hf := ha.ae_le (Measure.rnDeriv_lt_top P Q)
  filter_upwards [ae_of_ae_map (pair_m hv n).aemeasurable (Filter.Eventually.and he hf)] with w hw
  change size (llr P Q (pair v n w)) = P.rnDeriv Q (pair v n w)
  rw [size,show exp (llr P Q (pair v n w)) = _ from
    (show exp (llr P Q (pair v n w)) = (P.rnDeriv Q (pair v n w)).toReal from hw.1)]
  exact ENNReal.ofReal_toReal hw.2.ne

lemma test_log (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (ha : (iid p).map (read v) ≪ p.prod ((iid p).map v)) (n : ℕ) :
    ∫⁻ w, size (logRatio p v n w - score (tailSeq 1) (logStep p v) n w) ∂iid p ≤ 1 := by
  apply le_trans _ (test hv hU he ha n)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [exp_ratio hv (dominated hv hU he ha n)] with w hw
  rw [sub_eq_add_neg,size_add,hw,mul_comm]
  rfl

end LogRatio

end Likelihood
end
