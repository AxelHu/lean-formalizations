import Ranks.Marks
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Marked sources and analytic images -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Source

variable {Ω M Y : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [MeasurableSpace Y] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {mark : Ω → M} {Z : Ω → Y}

/-- Conditional law of the full sample. Auxiliary variables needed by
the proof need not be recoverable from the final observation. -/
def source (ν : Measure Ω) [IsFiniteMeasure ν] (mark : Ω → M) := condDistrib id mark ν

instance (ν : Measure Ω) [IsFiniteMeasure ν] (mark : Ω → M) :
    IsMarkovKernel (source ν mark) := by unfold source; infer_instance

theorem lift_ae (hm : Measurable mark) {P : Ω → Prop} (h : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ m ∂ν.map mark, ∀ᵐ x ∂source ν mark m, P x := by
  apply Measure.ae_ae_of_ae_bind (source ν mark).measurable.aemeasurable
  rw [source,condDistrib_comp_map hm.aemeasurable measurable_id.aemeasurable,Measure.map_id]
  exact h

theorem same_mark [MeasurableEq M] (hm : Measurable mark) :
    ∀ᵐ m ∂ν.map mark, ∀ᵐ x ∂source ν mark m, mark x = m := by
  have hv : ∀ᵐ p ∂ν.map mark ⊗ₘ (source ν mark), mark p.2 = p.1 := by
    rw [source,compProd_map_condDistrib measurable_id.aemeasurable]
    apply (ae_map_iff (hm.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst)).mpr
    exact ae_of_all _ fun _ ↦ rfl
  exact Measure.ae_ae_of_ae_compProd hv

theorem law [StandardBorelSpace Y] [Nonempty Y] (hm : Measurable mark) (hz : Measurable Z) :
    ∀ᵐ m ∂ν.map mark, condDistrib Z mark ν m = (source ν mark m).map Z := by
  have he : condDistrib Z mark ν =ᵐ[ν.map mark] (source ν mark).map Z := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hm hz
    rw [Measure.compProd_map hz,source,compProd_map_condDistrib measurable_id.aemeasurable,
      Measure.map_map (measurable_id.prodMap hz) (hm.prodMk measurable_id)]
    rfl
  filter_upwards [he] with m hv
  rw [hv,Kernel.map_apply _ hz]

end Source

section Visible

variable {d k : ℕ} {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)}
    {μ : Measure (Col d → ℝ)}

def observed (H : Mat d → Fin k → ℝ) (x : Col d → ℝ) := H (frame x)

def result (μ : Measure (Col d → ℝ)) (U : Set (Col d → ℝ)) (H : Mat d → Fin k → ℝ) :=
  (μ.restrict U).map (observed H)

theorem observed_on (h : onChart H U) : ContinuousOn (observed H) U := by
  intro x hx
  exact ((h x hx).continuousAt.comp (frame_analytic x).continuousAt).continuousWithinAt

lemma visible (hU : MeasurableSet U) (h : onChart H U) :
    Measurable (U.indicator (observed H)) :=
  (observed_on h).measurable_piecewise continuousOn_const hU

theorem result_ne (hU : MeasurableSet U) (h : onChart H U) (hp : μ U ≠ 0) :
    result μ U H ≠ 0 := by
  apply (Measure.map_ne_zero_iff ((observed_on h).aemeasurable hU)).mpr
  intro hz
  apply hp
  rw [← Measure.restrict_apply_univ,hz]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {Z : Ω → Col d → ℝ}

lemma visible_source (hU : MeasurableSet U) (h : onChart H U) (hz : Measurable Z) :
    Measurable ((Z ⁻¹' U).indicator (observed H ∘ Z)) := (visible hU h).comp hz

lemma result_source (ν : Measure Ω) (hU : MeasurableSet U) (h : onChart H U)
    (hz : Measurable Z) :
    result (ν.map Z) U H = (ν.restrict (Z ⁻¹' U)).map (observed H ∘ Z) := by
  rw [result,← Measure.map_congr (indicator_ae_eq_restrict (f := observed H) hU),
    Measure.restrict_map hz hU,Measure.map_map (visible hU h) hz]
  exact Measure.map_congr (indicator_ae_eq_restrict (f := observed H ∘ Z) (hz hU))

end Visible

end Readings
end
