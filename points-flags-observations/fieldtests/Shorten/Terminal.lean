import Shorten.Sections
import Shorten.Choice

/-! # A common earlier endpoint with high conditional probability -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Terminal

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ξ × Ω → Ξ × Ω} {E : Set (Ξ × Ω)} {x : Ξ}
variable {U : ℕ → Set (Ξ × Ω)}

/-- The full set of references is independent of the amount of shortening.
The length can depend on the reference and on the target length only. -/
theorem terminal (ht : Ergodic T (ν.prod μ)) (hg : Large (ν.prod μ) U) (hu : Monotone U) :
    ∀ᵐ x ∂ν, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ M : ℕ → ℕ, (∀ n, M n ≤ n) ∧ Tendsto M atTop atTop ∧
        (∀ᶠ n in atTop, (1-δ)*n ≤ (M n:ℝ)) ∧
        Large μ (fun n ↦ {w | T^[M n] (x,w) ∈ U (M n)}) := by
  have hav := ae_all_iff.mpr fun j ↦ section_limit ht (hg.measurable j).compl
  have ha := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hg.tendsto
  rw [ENNReal.toReal_zero] at ha
  filter_upwards [hav] with x hx
  intro δ hd hδ
  let u (j : ℕ) := chance μ T (U j)ᶜ x
  have hm : ∀ j k m, j ≤ k → u k m ≤ u j m := by
    intro j k m hjk
    exact measureReal_mono fun w hw ↦ fun h ↦ hw (hu hjk h)
  obtain ⟨M,hM,hm,hc,h⟩ := diagonal (u := u) (a := fun j ↦ (ν.prod μ).real (U j)ᶜ)
    (fun _ _ ↦ measureReal_nonneg) hm hx ha hd hδ
  refine ⟨M,hM,hm,hc,fun n ↦ check_m ht.measurable (hg.measurable _) _ _,?_⟩
  have hh := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at hh
  refine hh.congr fun n ↦ ?_
  unfold u chance
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

end Terminal

end Shorten
end
