import FibreCharge

/-! Posterior comparison with arbitrary Borel data in the base.
Only the fine kernel Q must be the conditional law given the data.
The comparison P can be any family of measures whose resulting
score is measurable. The reading can depend on the same data. -/

noncomputable section
namespace FlagRecovery.Charge
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

variable {Ω B I J : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {μ : Measure Ω}

structure Trial (μ : Measure Ω) (B I J : Type*) [MeasurableSpace B]
    [MeasurableSpace I] where
  data : Ω → B × I
  base : Measure B
  prob : IsProbabilityMeasure base
  Q : Kernel B I
  stochastic : IsMarkovKernel Q
  P : B → Measure I
  A : B → I → J
  sampled : μ.map data = base.compProd Q
  md : Measurable data
  measurable : Measurable (fun x : B × I => score (P x.1) (Q x.1) (A x.1) x.2)

namespace Trial
variable (u : Trial μ B I J)

def value (x : Ω) :=
  score (u.P (u.data x).1) (u.Q (u.data x).1) (u.A (u.data x).1) (u.data x).2

omit [MeasurableSingletonClass I] [Countable I] in
theorem measured : Measurable u.value := u.measurable.comp u.md

theorem fair : (∫⁻ x, u.value x ∂μ) ≤ 1 := by
  letI := u.prob
  letI := u.stochastic
  let g := fun x : B × I => score (u.P x.1) (u.Q x.1) (u.A x.1) x.2
  change (∫⁻ x, g (u.data x) ∂μ) ≤ 1
  rw [← lintegral_map (show Measurable g from u.measurable) u.md, u.sampled,
    Measure.lintegral_compProd (show Measurable g from u.measurable)]
  refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) ?_).trans_eq (by simp)
  intro b
  exact fibre (u.P b) (u.Q b) (u.A b)

end Trial
end FlagRecovery.Charge
