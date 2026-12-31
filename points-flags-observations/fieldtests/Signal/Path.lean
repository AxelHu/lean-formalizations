import Signal.Predictor

/-! # Tracking a proposal with signed amplification -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section Gain

theorem floor_exp {u ε : ℝ} (hu : |u| ≤ ε) (he : ε ≤ 1/2) :
    exp (u - 2*ε^2) ≤ 1 + u := by
  have h : 1/2 ≤ 1+u := by linarith [(abs_le.mp hu).1]
  have hp : 0 < 1+u := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have h₀ : u^2 ≤ ε^2 := by nlinarith [sq_abs u, abs_nonneg u]
  have h₁ : (1 + u)⁻¹ ≤ 1 - (u - 2*ε^2) := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith only [h₀,mul_le_mul_of_nonneg_right h (sq_nonneg ε)]
  exact (Real.exp_le_exp.mpr (show u - 2*ε^2 ≤ Real.log (1+u) by linarith)).trans_eq
    (Real.exp_log hp)

namespace Witness

variable {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    {κ : Kernel Y A} (W : Witness κ)
    {m : (Y × A) × ℝ → ℝ} (hm : Measurable m) {ε : ℝ}

/-- At a nearby proposal the logarithmic gain is bounded below by the
score at the true location times the stake, up to a quadratic error. -/
lemma gain_lower (hε : 0 < ε) (he : ε ≤ 1/2) {y : Y × A} {r s : ℝ}
    (h : W.L * |s-r| ≤ ε) :
    mass (ε * W.value (y,s) - 3*ε^2) ≤ (W.bet ε hm).gain (y,r) := by
  have hu : |ε * W.value (y,r)| ≤ ε := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (W.bound _)
  have hv := (abs_le.mp ((W.vary y s r).trans h)).2
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (Real.exp_le_exp.mpr ?_) (floor_exp hu he)
  nlinarith only [mul_le_mul_of_nonneg_left hv hε.le]

end Witness

end Gain

section PeakBound

open Likelihood

variable {Ω : Type*} {T : Ω → Ω} {c : Ω → ℝ}

lemma peak_le {n : ℕ} {M : ℝ} {x : Ω}
    (h : ∀ i ≤ n, score T c i x ≤ M) :
    peak T c n x ≤ M := by
  induction n generalizing M x with
  | zero => simpa [score,peak] using h 0 (le_refl 0)
  | succ n ih =>
    rw [peak]
    refine max_le (by simpa [score] using h 0 (Nat.zero_le _)) ?_
    rw [add_comm, ← le_sub_iff_add_le]
    apply ih
    intro i hi
    have h₁ := h (i+1) (Nat.succ_le_succ hi)
    rw [score_succ] at h₁
    linarith

/-- Use the signed mean amplification. Cancelling increments cost nothing
in the exponent. -/
theorem high_water [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ht : Ergodic T μ) (hc : Measurable c) (hi : Integrable c μ) {C : ℝ}
    (h : max 0 (∫ x, c x ∂μ) < C) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, peak T c n x ≤ C*n := by
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨h₀,hb⟩ := max_lt_iff.mp hb
  have he : (∫ x, (c x - b) ∂μ) < 0 := by
    rw [integral_sub hi (integrable_const _), integral_const,probReal_univ,one_smul]
    exact sub_neg.mpr hb
  filter_upwards [Likelihood.bounded ht (hc.sub measurable_const)
    (hi.sub (integrable_const _)) he] with x hx
  obtain ⟨M,hM⟩ := hx
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
    (sub_pos.mpr hb')).eventually (eventually_ge_atTop M)] with n hn
  apply peak_le
  intro i hi
  have hi' := hM i
  simp only [score, Finset.sum_sub_distrib, Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at hi'
  unfold score
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) h₀.le
  linarith only [hn,hi',h₁]

end PeakBound

section Trajectory

open Likelihood

variable {Ω Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    {κ : Kernel Y A} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {Z c : Ω → ℝ} {m : (Y × A) × ℝ → ℝ} {ε : ℝ}

omit [MeasurableSpace Y] [MeasurableSpace A] in
/-- Only comparison with the true orbit is needed. -/
def Tracks (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (Z c : Ω → ℝ)
    (m : (Y × A) × ℝ → ℝ) (x : Ω) : Prop :=
  ∀ r, |Z (T x) - m ((v x,a x), r)| ≤ exp (c x) * |Z x - r|

def reading (W : Witness κ) (v : Ω → Y) (a : Ω → A) (Z : Ω → ℝ) (x : Ω) :=
  W.value ((v x, a x), Z x)

/-- Pay only the largest amplification among the preceding prefixes. -/
theorem stability (W : Witness κ) (hm : Measurable m)
    (hε : 0 < ε) (he : ε ≤ 1/2)
    (n : ℕ) (x : Ω) (r : ℝ)
    (h : ∀ i : ℕ, Tracks v a T Z c m (T^[i] x))
    (hr : W.L * |Z x-r| * exp (peak T c n x) ≤ ε) :
    mass (ε * score T (reading W v a Z) n x - 3*ε^2*n) ≤
      capital (W.bet ε hm) v a T n x r := by
  induction n generalizing x r with
  | zero => simp [score, capital, mass]
  | succ n ih =>
    have h₀ : W.L * |Z x-r| ≤ ε := by
      refine le_trans (le_mul_of_one_le_right (mul_nonneg W.L₀ (abs_nonneg _)) ?_) hr
      exact Real.one_le_exp (peak_nn ..)
    have hh : W.L * |Z x-r| * (exp (c x) * exp (peak T c n (T x))) ≤ ε := by
      rw [← exp_add]
      apply le_trans _ hr
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (le_max_right 0 _)) (mul_nonneg W.L₀ (abs_nonneg _))
    have h₁ := W.gain_lower hm hε he (y := (v x,a x)) h₀
    have h₂ : W.L * |Z (T x)-m ((v x,a x), r)| * exp (peak T c n (T x)) ≤ ε := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h 0 r) W.L₀) (exp_pos _).le) ?_
      convert hh using 1
      simp only [Function.iterate_zero_apply]
      ring
    have hs : ∀ i : ℕ, Tracks v a T Z c m (T^[i] (T x)) := by
      intro i
      rw [← Function.iterate_succ_apply]
      exact h _
    have h₃ := ih (T x) _ hs h₂
    rw [capital,score_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul' h₁ h₃)
    rw [mass_mul]
    unfold reading
    exact le_of_eq (congrArg mass (by ring))

end Trajectory

section ReturnEstimate

open Likelihood

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A}
    {T : Ω → Ω} {κ : Kernel Y A}
    {Z c : Ω → ℝ} {m : (Y × A) × ℝ → ℝ} {ε r C : ℝ}

omit [MeasurableSpace Y] [MeasurableSpace A] [IsProbabilityMeasure μ] in
lemma follows (ht : Ergodic T μ) (h : ∀ᵐ x ∂μ, Tracks v a T Z c m x) :
    ∀ᵐ x ∂μ, ∀ i : ℕ, Tracks v a T Z c m (T^[i] x) := by
  apply ae_all_iff.mpr
  intro i
  have hi := ht.toMeasurePreserving.iterate i
  exact ae_of_ae_map hi.measurable.aemeasurable (by rwa [hi.map_eq])

lemma sizes {L ε C r : ℝ} (hε : 0 < ε) (h : C < r) :
    ∀ᶠ n : ℕ in atTop, L * Mesh.depth r n * exp (C*n) ≤ ε := by
  have hh := tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr h))
  have hh' := hh.const_mul L
  rw [mul_zero] at hh'
  filter_upwards [hh'.eventually (eventually_le_nhds hε)] with n hn
  rw [Mesh.depth, mul_assoc, ← Real.exp_add, show -r*n+C*n = (C-r)*n by ring]
  exact hn

/-- On almost every true trajectory every sufficiently close proposal earns
an exponential return, eventually at all times. -/
theorem return_estimate (W : Witness κ) (ht : Ergodic T μ)
    (hv : Measurable v) (ha : Measurable a) (hz : Measurable Z) (hm : Measurable m)
    (hc : Measurable c) (hi : Integrable c μ)
    (h : ∀ᵐ x ∂μ, Tracks v a T Z c m x)
    (hε : 0 < ε) (he : ε ≤ 1/2)
    (hp : 4*ε < ∫ x, reading W v a Z x ∂μ) (hr : max 0 (∫ x, c x ∂μ) < r) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ u, |Z x-u| < Mesh.depth r n →
      mass (ε^2*n) ≤ capital (W.bet ε hm) v a T n x u := by
  obtain ⟨C,hC,hCr⟩ := exists_between hr
  have hf : Measurable (reading W v a Z) := W.measurable.comp ((hv.prodMk ha).prodMk hz)
  have hf' : Integrable (reading W v a Z) μ := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact W.bound _
  filter_upwards [follows ht h, Likelihood.lower ht hf hf' hp, high_water ht hc hi hC]
    with x hx hl hu
  filter_upwards [hl,hu,sizes (L := W.L) hε hCr] with n hn hm' hsize
  intro u hu
  have hh : W.L * |Z x-u| * exp (peak T c n x) ≤ ε := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu.le W.L₀) (exp_le_exp.mpr hm')
      (exp_pos _).le (mul_nonneg W.L₀ (Mesh.depth_pos _ _).le)).trans hsize
  refine le_trans ?_ (stability W hm hε he n x u hx hh)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hn hε.le]

end ReturnEstimate

end Signal
end
