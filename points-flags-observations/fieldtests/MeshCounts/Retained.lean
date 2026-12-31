import MeshCounts.Fibres

/-! # Restriction to the retained set and determination by a history -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Retained

variable {Ω U V W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ : Measure Ω}
    {B : Set Ω} {x : Ω} {t c : ℝ}
variable [MeasurableSpace Y] [StandardBorelSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y}

theorem retained (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hB : MeasurableSet B) (hq : Measurable Q) (t : ℝ) :
    μ {x | x ∈ B ∧ (post μ v x) (B ∩ {w | Q w = Q x}) <
      mass (-t) * cell (post μ v x) Q (Q x)} ≤ mass (-t) := by
  let κ := Readings.source μ v
  let E := {p : Y × Ω | p.2 ∈ B ∧ κ p.1 (B ∩ {w | Q w = Q p.2}) <
    mass (-t) * cell (κ p.1) Q (Q p.2)}
  have hm : Measurable fun p : Y × U ↦ κ p.1 (B ∩ {w | Q w = p.2}) :=
    measurable_from_prod_countable_left fun u ↦ κ.measurable_coe (hB.inter (level hq u))
  have he : MeasurableSet E := (hB.preimage measurable_snd).inter
    (measurableSet_lt (hm.comp (measurable_fst.prodMk (hq.comp measurable_snd)))
      (measurable_const.mul (measurable_sample κ hq measurable_fst (hq.comp measurable_snd))))
  refine lift μ hv he fun y ↦ le_trans (measure_mono (fun _ hx ↦ hx.2))
    ((Readings.overcharge (κ y) Q B (cell (κ y) Q) (mass (-t))).trans ?_)
  rw [cellwise (κ y) hq,measure_univ,mul_one]

theorem supported (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v) :
    ∀ᵐ x ∂μ, ∀ᵐ w ∂post μ v x, v w = v x :=
  ae_of_ae_map hv.aemeasurable (on_fibre μ hv)

omit [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem determined (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (h : ∀ x y, v x = v y → R x = R y → Q x = Q y) :
    ∀ᵐ x ∂μ, extra (post μ v x) R Q x = 0 := by
  filter_upwards [supported μ hv] with x hx
  have he : cell (post μ v x) (pair R Q) (pair R Q x) = cell (post μ v x) R (R x) := by
    refine measure_congr ?_
    filter_upwards [hx] with w hw
    exact propext ⟨fun hh ↦ congrArg Prod.fst hh,fun hr ↦ Prod.ext hr (h w x hw hr)⟩
  rw [extra,loss,loss,he,sub_self]

end Retained

end MeshCounts
end
