import Coded.Forecast
import Mathlib.MeasureTheory.Measure.Support

/-! # Volume comparison at one radius -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section Loads

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {μ ν : Measure Y} {r : ℝ}

def load (μ : Measure Y) (r : ℝ) (f : Y → ℝ≥0∞) (z : Y) :=
  ∫⁻ x, (ball z r).indicator f x ∂μ

omit [SecondCountableTopology Y] in
theorem load_const (μ : Measure Y) (r : ℝ) (b : ℝ≥0∞) (z : Y) :
    load μ r (fun _ => b) z = b * μ (ball z r) := by
  rw [load, lintegral_indicator measurableSet_ball, setLIntegral_const]

theorem ball_kernel {Z : Type*} [MeasurableSpace Z] {g : Z → Y} {f : Y → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable f) (r : ℝ) :
    Measurable (Function.uncurry fun z x => (ball (g z) r).indicator f x) := by
  have he : MeasurableSet {p : Z × Y | dist p.2 (g p.1) < r} :=
    measurableSet_lt (measurable_snd.dist (hg.comp measurable_fst)) measurable_const
  exact (hf.comp measurable_snd).indicator he

theorem load_meas [SFinite μ] {f : Y → ℝ≥0∞} (hf : Measurable f) (r : ℝ) :
    Measurable (load μ r f) :=
  (ball_kernel measurable_id hf r).lintegral_prod_right

theorem mass_meas [SFinite μ] (r : ℝ) : Measurable (fun x => μ (ball x r)) := by
  have h := load_meas (μ := μ) (measurable_const (a := (1:ℝ≥0∞))) r
  simpa only [show load μ r (fun _ => (1:ℝ≥0∞)) =
    (fun x => μ (ball x r)) from funext fun x => (load_const μ r 1 x).trans (one_mul _)] using h

theorem forward [SFinite μ] [SFinite ν] {f : Y → ℝ≥0∞}
    (hf : Measurable f) (hv : ∀ y, ν (ball y r) ≤ 1) :
    (∫⁻ z, load μ r f z ∂ν) ≤ ∫⁻ y, f y ∂μ := by
  unfold load
  rw [lintegral_lintegral_swap (f := fun z x => (ball z r).indicator f x)
    (ball_kernel measurable_id hf r).aemeasurable]
  apply lintegral_mono
  intro x
  dsimp only
  have h (z : Y) : (ball z r).indicator f x =
      (ball x r).indicator (fun _ => f x) z := by
    by_cases h : x ∈ ball z r
    · rw [indicator_of_mem h,indicator_of_mem (mem_ball_comm.mp h)]
    rw [indicator_of_notMem h,indicator_of_notMem (mt mem_ball_comm.mpr h)]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_ball,setLIntegral_const]
  exact mul_le_of_le_one_right' (hv _)

omit [SecondCountableTopology Y] in
theorem reciprocal (μ : Measure Y) (r : ℝ) (z : Y) :
    load μ r (fun x => (μ (ball x (2*r)))⁻¹) z ≤ 1 := by
  apply le_trans _ ((load_const μ r (μ (ball z r))⁻¹ z).trans_le (ENNReal.inv_mul_le_one _))
  apply lintegral_mono
  intro x
  by_cases h : x ∈ ball z r
  · rw [indicator_of_mem h,indicator_of_mem h]
    apply ENNReal.inv_le_inv.mpr
    apply measure_mono
    apply ball_subset_ball'
    rw [dist_comm]
    linarith [mem_ball.mp h]
  rw [indicator_of_notMem h,indicator_of_notMem h]

theorem backward [SFinite μ] [SFinite ν] {U : Y → Y} {f : Y → ℝ≥0∞}
    (hU : Measurable U) (hf : Measurable f) (r : ℝ) :
    (∫⁻ x, ∫⁻ z, f z * (ball (U z) r).indicator
      (fun t => (μ (ball t (2*r)))⁻¹) x ∂ν ∂μ) ≤ ∫⁻ z, f z ∂ν := by
  have hb := (mass_meas (μ := μ) (2*r)).inv
  have hk : Measurable (Function.uncurry fun z x => f z *
      (ball (U z) r).indicator (fun t => (μ (ball t (2*r)))⁻¹) x) :=
    (hf.comp measurable_fst).mul (ball_kernel hU hb r)
  rw [← lintegral_lintegral_swap hk.aemeasurable]
  apply lintegral_mono
  intro z
  dsimp only
  rw [lintegral_const_mul (f := (ball (U z) r).indicator (fun x => (μ (ball x (2*r)))⁻¹)) (f z) (hb.indicator measurableSet_ball)]
  exact mul_le_of_le_one_right' (reciprocal μ r (U z))

omit [BorelSpace Y] in
theorem positive_ae (μ : Measure Y) (hr : 0 < r) :
    ∀ᵐ x ∂μ, 0 < μ (ball x r) := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hr)

end Loads

section Overlap

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {μ : Measure Y} {r : ℝ} {T : Y → Y} {c : Y → ℝ}

/-- A common measure on the range and a single decoder for each
transformation. Both may depend on the radius. Neither must depend
measurably on the transformation. -/
def Wide (μ : Measure Y) (T : Y → Y) (c : Y → ℝ) (r : ℝ) : Prop :=
  ∃ (ν : Measure Y) (_ : SFinite ν) (U : Y → Y), Measurable U ∧
    (∀ y, ν (ball y (3*r)) ≤ 1) ∧ ∀ᵐ x ∂μ,
      ENNReal.ofReal (exp (-c x)) ≤ ν (ball (T x) r ∩ U ⁻¹' ball x r)

omit [SecondCountableTopology Y] in
lemma charge {x z : Y} {f : Y → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ y, dist y x < 4*r → a ≤ f y) (hz : z ∈ ball x r) :
    a * μ (ball x (2*r)) ≤ load μ (3*r) f z := by
  have hsub : ball x (2*r) ⊆ ball z (3*r) := by
    apply ball_subset_ball'
    linarith [mem_ball.mp (mem_ball_comm.mp hz)]
  rw [← setLIntegral_const,← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro t
  by_cases ht : t ∈ ball x (2*r)
  · rw [indicator_of_mem ht,indicator_of_mem (hsub ht)]
    exact h t (by linarith [mem_ball.mp ht,show 0 ≤ dist t x from dist_nonneg])
  rw [indicator_of_notMem ht]
  exact zero_le _

theorem Wide.compare [SFinite μ] (hw : Wide μ T c r)
    {f ℓ : Y → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ x y, dist y (T x) < 4*r → ℓ (T x) ≤ f y) :
    (∫⁻ x, (ℓ (T x) * μ (ball (T x) (2*r))) * (μ (ball x (2*r)))⁻¹ *
      ENNReal.ofReal (exp (-c x)) ∂μ) ≤ ∫⁻ y, f y ∂μ := by
  obtain ⟨ν,hν,U,hU,hv,hh⟩ := hw
  apply le_trans _ ((backward (μ := μ) hU (load_meas hf _) r).trans (forward hf hv))
  apply lintegral_mono_ae
  filter_upwards [hh] with x hx
  apply le_trans (mul_le_mul_right hx _)
  rw [← setLIntegral_const,← lintegral_indicator (measurableSet_ball.inter (hU measurableSet_ball))]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : z ∈ ball (T x) r ∩ U ⁻¹' ball x r
  · rw [indicator_of_mem hz,indicator_of_mem (show x ∈ ball (U z) r from mem_ball_comm.mp hz.2)]
    exact mul_le_mul_left (charge (h x) hz.1) _
  rw [indicator_of_notMem hz]
  exact zero_le _

end Overlap

section BallLog

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {r : ℝ} {x y : Y}

def localCost (μ : Measure Y) (r : ℝ) (x : Y) :=
  -log (μ.real (ball x (2*r)))

theorem cost_meas (μ : Measure Y) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable (localCost μ r) :=
  (mass_meas (μ := μ) (2*r)).ennreal_toReal.log.neg

omit [BorelSpace Y] [SecondCountableTopology Y] in
theorem cost_nn (μ : Measure Y) [IsProbabilityMeasure μ] (r : ℝ) (x : Y) :
    0 ≤ localCost μ r x :=
  neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)

omit [BorelSpace Y] [SecondCountableTopology Y] in
theorem cost_identity (hx : 0 < μ (ball x (2*r))) (hy : 0 < μ (ball y (2*r))) (a c : ℝ) :
    ENNReal.ofReal (exp (a - c + (localCost μ r x - localCost μ r y))) =
      ENNReal.ofReal (exp a) * μ (ball y (2*r)) * (μ (ball x (2*r)))⁻¹ *
        ENNReal.ofReal (exp (-c)) := by
  have px : 0 < μ.real (ball x (2*r)) :=
    ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  have py : 0 < μ.real (ball y (2*r)) :=
    ENNReal.toReal_pos hy.ne' (measure_ne_top _ _)
  rw [show a - c + (localCost μ r x - localCost μ r y) =
      a + log (μ.real (ball y (2*r))) + -log (μ.real (ball x (2*r))) + -c by
        unfold localCost; ring,
    exp_add,exp_add,exp_add,exp_neg (log _),exp_log px,exp_log py,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (exp_pos a).le,ENNReal.ofReal_inv_of_pos px,
    Measure.real,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end BallLog

end LocalTest.Masked.Thickness
end
