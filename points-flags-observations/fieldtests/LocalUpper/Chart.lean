import LocalUpper.Radii
import Readings.Scaling

/-! # Exact dimension of the actual pushforward under comparable charts -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalUpper
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood Mesh

section Chart

variable {Ω Y V : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [PseudoMetricSpace V] {μ : Measure Ω}
    {b : Ω → Y} {Z : Ω → V} {x : Ω} {D L : ℝ}

lemma scaled (a : ℝ) : Tendsto (fun t : ℝ ↦ exp (a-t)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun t ↦ exp_pos _⟩
  simpa only [Function.comp_def,sub_eq_add_neg,exp_add,mul_zero] using
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (exp a)

variable {ε : ℝ}

lemma scaled_bounds (h : ExactAt μ Z D x) (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ t in atTop, Readings.Bounds D ε t (μ {y | dist (Z y) (Z x) < exp (a-t)}) := by
  have he := half_pos hε
  have ht := tendsto_id.const_mul_atTop he
  filter_upwards [(scaled a).eventually (h.1 _ (sub_lt_self D he)),
    (scaled a).eventually (h.2 _ (lt_add_of_pos_right D he)),
    ht.eventually (eventually_ge_atTop (a*(D-ε/2))),
    ht.eventually (eventually_ge_atTop (-(a*(D+ε/2))))] with t hl hu ht₁ ht₂
  change a * (D-ε/2) ≤ ε/2*t at ht₁
  change -(a*(D+ε/2)) ≤ ε/2*t at ht₂
  constructor
  · apply le_trans _ hu
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
    linarith only [ht₂]
  apply le_trans hl
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
  linarith only [ht₁]

def ComparableAt (μ : Measure Ω) (b : Ω → Y) (Z : Ω → V) (x : Ω) :=
  ∃ L : ℝ, 0 < L ∧ ∀ᵐ y ∂μ,
    dist (b y) (b x) ≤ L * dist (Z y) (Z x) ∧
    dist (Z y) (Z x) ≤ L * dist (b y) (b x)

end Chart

section LawDimension

variable {Ω Y V : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [PseudoMetricSpace V] {μ : Measure Ω}
    {b : Ω → Y} {Z : Ω → V} {x : Ω} {D L : ℝ}

theorem output_scales (hb : Measurable b) (h : ExactAt μ Z D x)
    (hc : ComparableAt μ b Z x) : Readings.Scales (μ.map b) D (b x) := by
  obtain ⟨L,hL,hc'⟩ := hc
  intro ε hε
  filter_upwards [scaled_bounds h hε (-log L),scaled_bounds h hε (log L)]
    with t h₁ h₂
  rw [Readings.scaleMass,Measure.map_apply hb measurableSet_ball]
  constructor
  · apply h₁.1.trans
    apply measure_mono_ae
    filter_upwards [hc'] with y hy
    intro he
    change dist (Z y) (Z x) < exp (-log L-t) at he
    change dist (b y) (b x) < exp (-t)
    have ht : L * exp (-log L-t) = exp (-t) := by
      rw [← exp_log hL,log_exp,← exp_add,sub_eq_add_neg,add_neg_cancel_left]
    exact (hy.1.trans_lt (mul_lt_mul_of_pos_left he hL)).trans_eq ht
  apply le_trans _ h₂.2
  apply measure_mono_ae
  filter_upwards [hc'] with y hy
  intro he
  change dist (b y) (b x) < exp (-t) at he
  change dist (Z y) (Z x) < exp (log L-t)
  rw [sub_eq_add_neg,exp_add,exp_log hL]
  exact hy.2.trans_lt (mul_lt_mul_of_pos_left he hL)

variable [SecondCountableTopology Y] [IsFiniteMeasure μ]

theorem transfer (hb : Measurable b) (h : ∀ᵐ x ∂μ, ExactAt μ Z D x)
    (hc : ∀ᵐ x ∂μ, ComparableAt μ b Z x) : Readings.ExactDim (μ.map b) D := by
  apply Readings.at_output hb.aemeasurable
  filter_upwards [h,hc] with x hx hx'
  exact output_scales hb hx hx'

theorem output (hb : Measurable b) (h : ∀ᵐ x ∂μ, ExactAt μ b D x) :
    Readings.ExactDim (μ.map b) D :=
  transfer hb h (ae_of_all _ (fun x ↦ ⟨1,zero_lt_one,ae_of_all _ (fun y ↦ by simp)⟩))

end LawDimension

end LocalUpper
end
