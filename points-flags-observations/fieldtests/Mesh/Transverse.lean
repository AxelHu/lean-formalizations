import Mesh.Reports
import Likelihood.Directions

/-! # First plane from lists of actual samples -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section ChangedDraw

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open Likelihood LocalTest.Masked.CutRecovery
variable {k : ℕ} {j : Fin k} {δ : ℝ}
    {Ω B C W : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace B] [MeasurableEq C]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → B} {F : Ω → ℝ} {P : Survey k Ω B W C} {T : Set Ω}

/-- The list is needed on good samples only, even if compatibility
accepts arbitrarily many cells for an alternative word. -/
theorem transverse (hb : Measurable b) (hδ : 0 < δ) (ha : P.Accurate b j F δ)
    (hg : P.Geometry b) (hs : P.Spread μ)
    (hc : Cells μ (P.label ∘ b) P.word P.good P.sizes.count P.sizes.light)
    (ht : MeasurableSet T)
    (hu : Ceiling μ b P.word T (μ.map P.word) P.sizes.density) :
    redraw μ hb id {z | 3*δ ≤ |F z.1 - F z.2|} ≤
      μ P.goodᶜ + (μ P.goodᶜ + P.sizes.count * P.sizes.heavy⁻¹ + μ Tᶜ) +
      P.sizes.bill k δ := by
  have hl : Listed μ P.word (P.label ∘ b) (P.test b j δ) P.sizes.count
      (P.sizes.fee k δ) := by
    filter_upwards [hs,Typical.posterior_here μ P.word_m] with a hm hw
    obtain ⟨A,hn,hg'⟩ := hc.list a
    refine ⟨A,hn,?_,fun i _ z ↦ P.section_cost hb hδ ha hg hw hm z i⟩
    filter_upwards [hw] with x hx
    exact fun z hz ↦ hg' x hz.1 hx
  have hq : redraw μ (P.label_m.comp hb) P.word (P.test b j δ) ≤
      P.sizes.count * P.sizes.fee k δ :=
    average (posterior μ (P.label ∘ b) P.word) P.word_m (P.label_m.comp hb)
      (P.test_m hb j δ) hl
  refine le_trans (substitute hb P.word_m (P.label_m.comp hb) (fun _ _ h ↦ congrArg P.label h)
    P.good_m ht (P.test_m hb j δ) hu hc.list hc.light P.sizes.heavy
    (fun _ hx _ hy he hz ↦ P.detect ha hx hy he hz)) (add_le_add le_rfl ?_)
  apply le_trans (mul_le_mul_right (mul_le_mul_right hq _) _)
  unfold Scale.bill
  exact le_of_eq (by ac_rfl)

end ChangedDraw

section TrimSurvey

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open Likelihood LocalTest.Masked.CutRecovery
variable {k : ℕ} {j : Fin k} {δ : ℝ}
    {Ω B C W : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace B] [MeasurableEq C]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → B} {F : Ω → ℝ} {P : Survey k Ω B W C} {T : Set Ω}

variable {S : Set Ω}

theorem trimmed_transverse (hb : Measurable b) (hδ : 0 < δ) (ha : P.Accurate b j F δ)
    (hg : P.Geometry b) (hs : P.Spread μ)
    (hc : Cells μ (P.label ∘ b) P.word S P.sizes.count P.sizes.light)
    (ht : MeasurableSet T)
    (hu : Ceiling μ b P.word T (μ.map P.word) P.sizes.density) :
    redraw μ hb id {z | 3*δ ≤ |F z.1 - F z.2|} ≤
      μ (P.good ∩ S)ᶜ + (μ (P.good ∩ S)ᶜ + P.sizes.count * P.sizes.heavy⁻¹ + μ Tᶜ) +
      P.sizes.bill k δ := by
  let Q : Survey k Ω B W C :=
    {P with good := P.good ∩ S, good_m := P.good_m.inter hc.measurable}
  have h₁ : Q.Accurate b j F δ := fun x hx ↦ ha x hx.1
  have h₂ : Q.Geometry b :=
    ⟨hg.diameter,fun x hx y hy ↦ hg.model x hx.1 y hy.1,hg.strip,hg.volume,hg.perturb⟩
  have h₃ : Q.Spread μ := by
    filter_upwards [hs] with a ha'
    intro y
    apply le_trans _ (ha' y)
    exact measure_mono fun _ h ↦ ⟨h.1.1,h.2⟩
  refine transverse hb hδ h₁ h₂ h₃ ⟨Q.good_m,?_,fun x hx ↦ hc.light x hx.2⟩ ht hu
  intro a
  obtain ⟨R,hR,hl⟩ := hc.list a
  exact ⟨R,hR,fun x hx ↦ hl x hx.2⟩

end TrimSurvey

end Mesh
end
