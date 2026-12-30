import ConditionalPairs
import Mathlib.MeasureTheory.Integral.Layercake
import PosteriorPolygon
import StoppedProducts
import CompactActions

/-! ### StopLayer -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


open FlagRecovery.Decoder PairCost
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} {f : X → ℝ} {w : ℕ → Ω → ℝ}

def occupation (μ : Measure Ω) (w : ℕ → Ω → ℝ) (r : ℝ) :=
  ∑' i : ℕ, μ {x | r < w i x}

def mass (μ : Measure Ω) (w : ℕ → Ω → ℝ) :=
  ∑' i : ℕ, ∫⁻ x, ENNReal.ofReal (w i x) ∂μ

lemma layer (h0 : ∀ i x, 0 ≤ w i x) (hm : ∀ i, Measurable (w i)) :
    ∫⁻ r in Ioi 0, occupation μ w r = mass μ w := by
  have ha (i) : Measurable (fun r ↦ μ {x | r < w i x}) :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ he ↦ lt_of_le_of_lt h he
  unfold occupation mass
  rw [lintegral_tsum (fun i ↦ (ha i).aemeasurable)]
  exact tsum_congr fun i ↦
    (lintegral_eq_lintegral_meas_lt μ (ae_of_all _ (h0 i)) (hm i).aemeasurable).symm

theorem integrate_tails (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hm : ∀ i, Measurable (w i)) (h0 : ∀ i x, 0 ≤ w i x)
    {B C : ℝ≥0∞} (hB : B ≠ ∞) (hC : C ≠ ∞) (hs : mass μ w ≠ ∞)
    (h : ∀ r : ℝ, occupation μ w r ≠ ∞ →
      B * ν {x | r < f x} ≤ C * occupation μ w r) :
    B * (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ C * mass μ w := by
  have hl := layer (μ := μ) h0 hm
  have hu := ae_lt_top (μ := volume.restrict (Ioi 0)) (f := occupation μ w)
    (Antitone.measurable fun _ _ h' ↦ ENNReal.tsum_le_tsum fun _ ↦
      measure_mono fun _ he ↦ lt_of_le_of_lt h' he) (by rw [hl]; exact hs)
  rw [lintegral_eq_lintegral_meas_lt ν (ae_of_all _ hf0) hf.aemeasurable,
    ← hl,← lintegral_const_mul' B _ hB,← lintegral_const_mul' C _ hC]
  exact lintegral_mono_ae (hu.mono fun r hr ↦ h r hr.ne)

end FlagRecovery.Stopped
end

/-! ### StopPair -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] 
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]


def pair (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (g : Ω → Z) :=
  μ.map v ⊗ₘ (posterior μ v g ×ₖ posterior μ v g)

lemma pair_probability (hv : Measurable v) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → Z) : IsProbabilityMeasure (pair μ v g) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hv.aemeasurable
  unfold pair
  infer_instance

lemma evaluate (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (g : Ω → Z)
    {f : Y × (Z × Z) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂pair μ v g) = dispersion μ v g f := by
  rw [pair,Measure.lintegral_compProd hf]
  simp only [Kernel.prod_apply]
  rfl

lemma success {E : Set (Y × (Z × Z))} (he : MeasurableSet E) :
    dispersion μ v g (event E) = pair μ v g E := by
  rw [← evaluate μ v g (measurable_event he)]
  exact lintegral_indicator_one he

lemma price_failure {E : Set (Y × (Z × Z))} (he : MeasurableSet E)
    (hv : Measurable v) {H : ℝ≥0∞} (hh : H ≠ ∞)
    (h : log (1:ℕ) + tariff 1 / (1:ℕ) ≤ H.toReal +
      tariff 1 * (dispersion μ v g (event E)).toReal) :
    ENNReal.ofReal (2 * log 2) * pair μ v g Eᶜ ≤ H := by
  haveI := pair_probability hv μ g
  have hu := congrArg ENNReal.toReal (measure_add_measure_compl (μ := pair μ v g) he)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_univ,
    ENNReal.toReal_one] at hu
  have ht : tariff 1 = 2 * log 2 := by norm_num [tariff]
  rw [ht,success he] at h
  norm_num only [Nat.cast_one,log_one,zero_add,div_one] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (pair μ v g) Eᶜ),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_iff_le_toReal hh]
  linarith only [h,congrArg (fun x ↦ x * (2 * log 2)) hu]

end FlagRecovery.Stopped
end

/-! ### StopMoment -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]


variable [Monoid B] [MeasurableMul₂ B] [MulAction B Z] [MeasurableSMul₂ B Z]
    {K : Set Z} {L : A → B}

/-- At a product b the nonnegative loss is bounded by d(b) on its entire
image of K. The total budget sums the actual expected bounds along
the walk, starting at time zero. -/
theorem moment (D : Record μ v T a)
    (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hL : Measurable L)
    (he : ∀ᵐ w ∂μ, g w = L (a w) • g (T w)) (hd : excess μ v a g ≠ ∞)
    (hK : MeasurableSet {u : B × Z | ∃ x ∈ K, u.1 • x = u.2}) (hk : ∀ᵐ w ∂μ, g w ∈ K)
    {f : Y × (Z × Z) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {d : B → ℝ} (hm : Measurable d) (h0 : ∀ b, 0 ≤ d b)
    (hc : ∀ b y, ∀ x ∈ K, ∀ u ∈ K, f (y,b • x,b • u) ≤ d b)
    (hs : mass μ (fun i x ↦ d (word T a L i x)) ≠ ∞) :
    ENNReal.ofReal (2 * log 2) * dispersion μ v g (fun x ↦ ENNReal.ofReal (f x)) ≤
      excess μ v a g * mass μ (fun i x ↦ d (word T a L i x)) := by
  let w := fun i x ↦ d (word T a L i x)
  have hw (i) : Measurable (w i) :=
    hm.comp ((measurable_position hL i).comp ((measurable_takeWord i).comp
      (measurable_tape D.shift D.letter)))
  rw [← evaluate μ v g hf.ennreal_ofReal]
  refine integrate_tails hf hf0 hw (fun _ _ ↦ h0 _) ENNReal.ofReal_ne_top hd hs fun r hr ↦ ?_
  have hE := measurableSet_le hf (measurable_const (a := r))
  have hS := measurableSet_lt (measurable_const (a := r)) hm
  have hu := screen D hi hg hL he hd hK hk hE hS
    (fun b hb y x hx u hu ↦ (hc b y x hx u hu).trans (le_of_not_gt hb)) hr
    (fun n ↦ ENNReal.sum_le_tsum (f := fun i ↦ μ {x | r < w i x}) (Finset.range n)) 1 (by decide)
  have eq : {x | r < f x} = {x | f x ≤ r}ᶜ := by
    ext x
    simp
  rw [eq]
  refine price_failure hE D.observable (ENNReal.mul_ne_top hd hr) ?_
  rw [ENNReal.toReal_mul]
  exact hu

end FlagRecovery.Stopped
end

/-! ### StopPower -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]


variable [Monoid B] [MeasurableMul₂ B] [MulAction B Z] [MeasurableSMul₂ B Z]
    [TopologicalSpace B] [BorelSpace B]
    [MetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z] [ContinuousSMul B Z]
    {K : Set Z} {L : A → B}

/-- The linear moment bound with its explicit universal coefficient.
The right hand side uses the sum of expected powers of the image
diameters of K, for chronological products including the empty word. -/
theorem compact_moment (D : Record μ v T a)
    (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hL : Measurable L)
    (he : ∀ᵐ w ∂μ, g w = L (a w) • g (T w)) (hd : excess μ v a g ≠ ∞)
    (hK : IsCompact K) (hk : ∀ᵐ w ∂μ, g w ∈ K)
    {α : ℝ} (hα : 0 < α)
    (hs : mass μ (fun i x ↦ width K (word T a L i x) ^ α) ≠ ∞) :
    ENNReal.ofReal (2 * log 2) * dispersion μ v g
      (fun y ↦ ENNReal.ofReal (dist y.2.1 y.2.2 ^ α)) ≤
      excess μ v a g * mass μ (fun i x ↦ width K (word T a L i x) ^ α) := by
  have hf : Measurable (fun u : Y × (Z × Z) ↦ dist u.2.1 u.2.2 ^ α) :=
    (measurable_snd.fst.dist measurable_snd.snd).pow_const _
  exact moment D hi hg hL he hd (support_closed hK).measurableSet hk hf
    (fun _ ↦ rpow_nonneg dist_nonneg _) ((measurable_width hK).pow_const α)
    (fun _ ↦ rpow_nonneg Metric.diam_nonneg _)
    (fun b _ _ hx _ hz ↦ rpow_le_rpow dist_nonneg (le_width hK b hx hz) hα.le) hs

end FlagRecovery.Stopped
end
