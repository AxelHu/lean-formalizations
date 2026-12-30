import ClippedRows
import PosteriorPolygon

/-! ### TiltedEstimate -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder


theorem tilt {I q e : ℝ≥0∞}
    (hi : I ≠ ∞) (hq : q ≤ 1) (he : e ≤ 1)
    (h : ∀ (P : Plane) (N : ℕ), 0 < N → ENNReal.ofReal P.A ≤ bound P N I q e)
    (P : Price) {K t : ℝ} (hK : 0 ≤ K) (hk : P.A + P.B ≤ K)
    (hB : 1 ≤ P.B) (ht : 1 ≤ t) :
    P.A - exp (-t) ≤ I.toReal + ((P.B - exp (-t)) * q.toReal +
      4 * (K+1) * (K+t) * e.toReal) := by
  let Q := tilted P hK hk hB ht
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hg := ne_top_of_le_ne_top ENNReal.one_ne_top he
  have hb := (tendsto_const_div_atTop_nhds_zero_nat (Q.B + 2)).const_add
    (I.toReal + (Q.B * q.toReal + 4 * (K+1) * (K+t) * e.toReal))
  rw [add_zero] at hb
  change Q.A ≤ I.toReal + (Q.B * q.toReal + _)
  apply ge_of_tendsto hb
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact real_bound Q N hi hf hg (h Q N hN)

theorem near_one {I q e : ℝ≥0∞}
    (hi : I ≠ ∞) (hq : q ≤ 1) (he : e ≤ 1)
    (h : ∀ (P : Plane) (N : ℕ), 0 < N → ENNReal.ofReal P.A ≤ bound P N I q e)
    {t : ℝ} (ht : 1 ≤ t) :
    (2 * log 2 - exp (-t)) * (1 - q.toReal) ≤
      I.toReal + 20 * (4+t) * e.toReal := by
  have hh := tilt hi hq he h (line 1 one_pos) (K := 4) (by norm_num)
    (by simp only [line,Nat.cast_one,log_one,zero_add,div_one,first_price]
        linarith only [price_one.2])
    (by simpa only [line,first_price] using price_one.1) ht
  simp only [line,Nat.cast_one,log_one,zero_add,div_one,first_price] at hh
  linarith only [hh]

end FlagRecovery.Polygon
end

/-! ### PrefixTail -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder


open PairCost
variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {c : Y × (Z × Z) → ℝ≥0∞}

theorem finite_error (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (hi : excess μ v a g ≠ ∞) {t : ℝ} (ht : 1 ≤ t) :
    (2 * log 2 - exp (-t)) * (1 - (dispersion μ v g c).toReal) ≤
      (excess μ v a g).toReal + 20 * (4+t) *
        (dispersion μ (fun x ↦ (v x,a x)) g (miss c)).toReal := by
  exact near_one hi (dispersion_le hv hl μ g)
    (dispersion_le (hv.prodMk ha) (fun _ ↦ tsub_le_self) μ g)
    (polygon hv ha hg hc hl) ht

variable [StandardBorelSpace Y] [Nonempty Y] {T : Ω → Ω} {H : (Y × A) × Z → Z}

/-- The first segment retains its slope to within exp(-t), at
a penalty only linear in t times the posterior failure rate. -/
theorem prefix_tail (D : Record μ v T a) (hg : Measurable g)
    (hH : Measurable H) (he : ∀ᵐ x ∂μ, H ((v (T x),a x),g (T x)) = g x)
    (hc : Measurable c) (hl : ∀ z, c z ≤ 1) (n : ℕ)
    (hi : excess μ v a g ≠ ∞) {t : ℝ} (ht : 1 ≤ t) :
    (2 * log 2 - exp (-t)) * (1 - (dispersion μ v g c).toReal) ≤
      n * (excess μ v a g).toReal + 20 * (4+t) *
        (dispersion μ (fun x ↦ (v x,takeWord n (tape T a x))) g (miss c)).toReal := by
  have hf : n • excess μ v a g ≠ ∞ := by
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by finiteness) hi
  have ha := (measurable_takeWord n).comp (measurable_tape D.shift D.letter)
  have hh := near_one hf (dispersion_le D.observable hl μ g)
    (dispersion_le (D.observable.prodMk ha) (fun _ ↦ tsub_le_self) μ g)
    (prefix_polygon D hg hH he hc hl n) ht
  simpa only [nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast] using hh

end FlagRecovery.Polygon
end

/-! ### PriceError -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

lemma decay {x : ℝ} : x * exp (-x) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  linarith only [add_one_le_exp x]

lemma decay_bound {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    (4+x) * exp (-(c*x)) ≤ 4 + 1/c := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hx))
  have hh : x * exp (-(c*x)) ≤ 1/c := by
    rw [le_div_iff₀ hc,mul_comm _ c,← mul_assoc]
    exact decay
  linarith only [he,hh]

def remainder (C c : ℝ) : ℝ := 2 + 40 * C * (4 + 1/c)

/-- Uniform in the information rate down to zero. -/
lemma slope_error {p e δ x C c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (he : e ≤ C * exp (-(c*x)) * δ)
    (h : (2 * log 2 - exp (-x)) * p ≤ x * δ + 20 * (4+x) * e) :
    p ≤ (x / (2 * log 2) + remainder C c) * δ := by
  let B := 2 * log 2
  have hB : 1 ≤ B := price_one.1
  have h₁ : exp (-x) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp x,hx])
  have h₂ : 1/2 ≤ B - exp (-x) := by linarith
  have h₃ : exp (-x) * (x/B) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < B),one_mul,mul_comm]
    exact decay.trans hB
  have h₄ : 20*(4+x)*e ≤ 20*C*(4+1/c)*δ := by
    apply (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 20 * (4+x))).trans
    linarith only [mul_le_mul_of_nonneg_left (decay_bound (by linarith only [hx] : 0 ≤ x) hc)
      (show 0 ≤ C*δ from mul_nonneg hC hδ)]
  have h₅ : 0 ≤ remainder C c := by unfold remainder; positivity
  apply le_of_mul_le_mul_left _ (by linarith only [h₂] : 0 < B - exp (-x))
  refine h.trans (le_trans (add_le_add le_rfl h₄) ?_)
  have h₆ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg h₅ hδ)
  have h₇ := mul_div_cancel₀ x (by linarith : B ≠ 0)
  unfold remainder at *
  change _ ≤ (B - exp (-x)) * ((x/B + _) * δ)
  linarith only [h₆,congrArg (fun u ↦ u * δ) h₇,mul_le_mul_of_nonneg_right h₃ hδ]

end FlagRecovery.Polygon
end
