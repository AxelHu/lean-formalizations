import Readings.Clocks

/-! # Exact local dimension using the full range of radii -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section AllRadii

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    {d ε δ t : ℝ} {y : Y} {w : ℕ → ℝ}

def scaleMass (μ : Measure Y) (y : Y) (t : ℝ) := μ (ball y (exp (-t)))

def Scales (μ : Measure Y) (d : ℝ) (y : Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, Bounds d δ t (scaleMass μ y t)

def AtPoint (μ : Measure Y) (d : ℝ) (y : Y) : Prop :=
  (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < μ (ball y r) ∧ μ (ball y r) ≠ ∞) ∧
  Tendsto (fun r : ℝ ↦ log (μ (ball y r)).toReal / log r) (𝓝[>] 0) (𝓝 d)

def ExactDim (μ : Measure Y) (d : ℝ) := ∀ᵐ y ∂μ, AtPoint μ d y

lemma scaleMono (μ : Measure Y) (y : Y) {u v : ℝ} (h : u ≤ v) :
    scaleMass μ y v ≤ scaleMass μ y u :=
  measure_mono (ball_subset_ball (exp_le_exp.mpr (neg_le_neg h)))

/-- The chosen clocks may depend on the point and on the accuracy. -/
lemma at_every_depth (hw : Times w) (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, Bounds d δ (w n) (scaleMass μ y (w n))) :
    ∀ᶠ t in atTop, Bounds d (δ+δ) t (scaleMass μ y t) := by
  have hn := hw.steps (δ / (|d|+δ+1)) (by positivity)
  have hn' : ∀ᶠ n in atTop, Bounds d δ (w (n+1)) (scaleMass μ y (w (n+1))) :=
    (tendsto_add_atTop_nat 1).eventually h
  filter_upwards [hw.crossing _ (h.and (hn'.and hn))] with t ht
  obtain ⟨n,⟨hu,hv,he⟩,hl,hr⟩ := ht
  exact interpolate hδ hl hr.le he hu hv (scaleMono μ y hr.le) (scaleMono μ y hl)

theorem Scales.exact (h : Scales μ d y) : AtPoint μ d y := by
  have hn := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have he (a : ℝ) (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < μ (ball y r) ∧ μ (ball y r) ≠ ∞ ∧
        dist (log (μ (ball y r)).toReal / log r) d ≤ a := by
    filter_upwards [self_mem_nhdsWithin,hn.eventually (eventually_gt_atTop 0),
      hn.eventually (h a ha)] with r hr ht hh
    have hl := hh.logs ht
    change 0 < r at hr
    simpa only [Function.comp_apply,scaleMass,neg_neg,exp_log hr] using hl
  refine ⟨(he 1 one_pos).mono fun _ hh ↦ ⟨hh.1,hh.2.1⟩,Metric.tendsto_nhds.mpr ?_⟩
  intro a ha
  filter_upwards [he _ (half_pos ha)] with r hr
  exact hr.2.2.trans_lt (half_lt_self ha)

end AllRadii

section Measurability

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    {d ε δ t : ℝ} {y : Y} {w : ℕ → ℝ}

theorem countable_test :
    Scales μ d y ↔ ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      Bounds d (1/((m:ℝ)+1)) n (scaleMass μ y n) := by
  constructor
  · exact fun h m ↦ tendsto_natCast_atTop_atTop.eventually (h _ (by positivity))
  intro h ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have ht : Times (fun n : ℕ ↦ (n:ℝ)) := by simpa only [one_mul] using Times.uniform one_pos
  have hδ : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
  filter_upwards [at_every_depth ht hδ (h m),eventually_ge_atTop 0] with t h₁ h₂
  exact h₁.relax h₂ (by linarith)

variable [BorelSpace Y] [SecondCountableTopology Y]

lemma measurable_balls (μ : Measure Y) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable fun y ↦ scaleMass μ y t := by
  let E := {p : Y × Y | dist p.2 p.1 < exp (-t)}
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  exact measurable_measure_prodMk_left (ν := μ) hE

theorem scales_set (μ : Measure Y) [IsFiniteMeasure μ] (d : ℝ) :
    MeasurableSet {y | Scales μ d y} := by
  simp only [countable_test,eventually_atTop,setOf_forall,setOf_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _
  exact (measurableSet_le measurable_const (measurable_balls μ n)).inter
    (measurableSet_le (measurable_balls μ n) measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {f : Ω → Y}

theorem at_output (hf : AEMeasurable f ρ)
    (h : ∀ᵐ x ∂ρ, Scales (ρ.map f) d (f x)) : ExactDim (ρ.map f) d :=
  ((ae_map_iff hf (scales_set (ρ.map f) d)).mpr h).mono fun _ hh ↦ hh.exact

end Measurability

end Readings
end
