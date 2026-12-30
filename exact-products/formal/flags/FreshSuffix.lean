import SampledDensity

/-!
The first piece matches a fixed pair. The second piece can use
a different posterior for every first piece. It must only match
the forward flag pulled back by that piece. No joint posterior
for the concatenation is required.
-/

noncomputable section
namespace FlagRecovery.Cover
open MeasureTheory Set Filter
open scoped ENNReal

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V}
  {A : Set U} {S : Set (U × V)} {r t : ℝ≥0∞}

/-- A posterior witness at a prescribed target. The threshold can,
for instance, be a quarter times the reciprocal density cap. -/
def Stage (μ : Measure U) (A : Set U) (r : ℝ≥0∞) : Prop :=
  ∃ (ρ : Measure U) (p d : ℝ≥0∞), IsProbabilityMeasure ρ ∧ ρ ≪ μ ∧
    p ≤ ρ A ∧ (∀ᵐ u ∂μ.restrict A, d * ρ.rnDeriv μ u ≤ 1) ∧ r ≤ d * p

theorem Stage.pass [IsProbabilityMeasure μ] (h : Stage μ A r) : r ≤ μ A := by
  obtain ⟨ρ,p,d,hρ,ac,low,small,cost⟩ := h
  letI := hρ
  refine cost.trans ((mul_le_mul_of_nonneg_left low (zero_le _)).trans ?_)
  rw [← Measure.setLIntegral_rnDeriv ac A, ← lintegral_const_mul _ (ρ.measurable_rnDeriv μ)]
  refine (lintegral_mono_ae small).trans_eq ?_
  rw [setLIntegral_const,one_mul]

def Matched (μ : Measure U) (ν : Measure V) (S : Set (U × V)) (r t : ℝ≥0∞) : Prop :=
  ∃ A : Set U, MeasurableSet A ∧ Stage μ A r ∧
    ∀ u ∈ A, Stage ν (Prod.mk u ⁻¹' S) t

theorem Matched.pass [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (meas : MeasurableSet S) (h : Matched μ ν S r t) : r * t ≤ μ.prod ν S := by
  obtain ⟨E,mE,first,second⟩ := h
  rw [Measure.prod_apply meas, mul_comm]
  refine (mul_le_mul_of_nonneg_left first.pass (zero_le _)).trans ?_
  rw [← lintegral_indicator_const mE]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    exact (second x hx).pass
  rw [indicator_of_notMem hx]
  exact zero_le _

end FlagRecovery.Cover
