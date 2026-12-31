import Strict.Annuli
import BranchInformation

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict

namespace Future

variable {A E Y : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace Y]

open FlagRecovery.Stopped

/-- A one-step law absolutely continuous relative to independent marginals
gives domination simultaneously outside a single null set of labels. -/
theorem dominated [MeasurableSpace.CountablyGenerated Y]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure E} [IsProbabilityMeasure q]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : A × E → Y} (hf : Measurable f)
    (h : (p.prod q).map (fun z => (z.1, f z)) ≪ p.prod μ) :
    ∀ᵐ a ∂p, q.map (fun e => f (a,e)) ≪ μ := by
  rw [← law_joint p q hf, ← Measure.compProd_const] at h
  simpa only [law_apply, Kernel.const_apply] using h.kernel_of_compProd

end Future

end ExactA.Strict
end
