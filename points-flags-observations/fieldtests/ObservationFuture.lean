import ObservationChannel

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict

namespace Future

open FlagRecovery.Stopped

variable {A G H Y : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableSpace Y] [Monoid G] [MulAction G Y] [MeasurableSMul₂ G Y]

/-- Absolute continuity in the forward direction is enough. -/
def good (μ : Measure Y) (g : G) := μ.map (fun y => g • y) ≪ μ

omit [MeasurableSpace G] [MeasurableSMul₂ G Y] in
theorem identity_good (μ : Measure Y) : good μ (1 : G) := by
  simp only [good, one_smul, Measure.map_id', Measure.AbsolutelyContinuous.refl]

theorem good.mul {μ : Measure Y} {g h : G} (hg : good μ g) (hh : good μ h) :
    good μ (g*h) := by
  have hm (a : G) : Measurable (fun y : Y => a • y) := measurable_const.smul measurable_id
  have he := (Measure.AbsolutelyContinuous.map hh (hm g)).trans hg
  rw [Measure.map_map (hm g) (hm h)] at he
  simpa only [good, Function.comp_def, mul_smul] using he

/-- The auxiliary sample contains the actual future record H together
with one independent stationary tail Y. All tests here use the same channel. -/
def observe (L : A → G) (U : H → G) (z : A × H × Y) : H × Y :=
  (z.2.1, L z.1 • U z.2.1 • z.2.2)

theorem measurable_observe {L : A → G} {U : H → G}
    (hL : Measurable L) (hU : Measurable U) :
    Measurable (observe L U : A × H × Y → H × Y) := by
  exact measurable_snd.fst.prodMk
    ((hL.comp measurable_fst).smul ((hU.comp measurable_snd.fst).smul measurable_snd.snd))

theorem hold_fixed {U : H → G} (hU : Measurable U) (g : G) :
    Measurable (fun z : H × Y => g • U z.1 • z.2) :=
  measurable_const.smul ((hU.comp measurable_fst).smul measurable_snd)

theorem forward {μ : Measure Y} [IsProbabilityMeasure μ]
    {q : Measure H} [IsProbabilityMeasure q] {U : H → G} (hU : Measurable U)
    (hu : ∀ᵐ h ∂q, good μ (U h)) {g : G} (hg : good μ g) :
    (q.prod μ).map (fun z => (z.1, g • U z.1 • z.2)) ≪ q.prod μ := by
  rw [← law_joint q μ (hold_fixed hU g), ← Measure.compProd_const]
  apply Measure.AbsolutelyContinuous.compProd Measure.AbsolutelyContinuous.rfl
  filter_upwards [hu] with h hh
  rw [law_apply, Kernel.const_apply]
  simpa only [good, mul_smul] using hg.mul hh

end Future

end ExactA.Strict
end
