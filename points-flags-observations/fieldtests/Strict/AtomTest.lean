import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith

/-! Volume A, §8.2. Local tests force countable support.
The test, its gap and its neighbourhood need not depend measurably on the label.
No topology on the label space and no measurable choice of a lift are needed. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory

namespace ExactA.Strict

variable {A X Y : Type*} [MeasurableSpace Y]

def density (ν ρ : Measure Y) [IsFiniteMeasure ρ] : Y →₁[ν] ℝ :=
  Measure.integrable_toReal_rnDeriv.toL1 (fun y ↦ (ρ.rnDeriv ν y).toReal)

theorem test_le_dist {ν ρ σ : Measure Y}
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hρ : ρ ≪ ν) (hσ : σ ≪ ν) (E : Set Y) :
    ρ.real E - σ.real E ≤ dist (density ν ρ) (density ν σ) := by
  let f := density ν ρ
  let g := density ν σ
  have hf : ∫ y in E, f y ∂ν = ρ.real E :=
    (integral_congr_ae (ae_restrict_of_ae
      (Measure.integrable_toReal_rnDeriv (μ := ρ) (ν := ν)).coeFn_toL1)).trans
      (Measure.setIntegral_toReal_rnDeriv hρ E)
  have hg : ∫ y in E, g y ∂ν = σ.real E :=
    (integral_congr_ae (ae_restrict_of_ae
      (Measure.integrable_toReal_rnDeriv (μ := σ) (ν := ν)).coeFn_toL1)).trans
      (Measure.setIntegral_toReal_rnDeriv hσ E)
  have he : ∫ y in E, (f - g) y ∂ν = ρ.real E - σ.real E := by
    refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub f g))).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (L1.integrable_coeFn f).integrableOn
      (L1.integrable_coeFn g).integrableOn, hf, hg]
  rw [dist_eq_norm, L1.norm_eq_integral_norm, ← he]
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (L1.integrable_coeFn (f - g)).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)))

variable [TopologicalSpace X] [SecondCountableTopology X]

/-- If each label can be isolated in an observable second countable space,
there are only countably many labels, even for an arbitrary encoding. -/
theorem countable_labels {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    {s : Set A} (code : A → Z)
    (h : ∀ a ∈ s, ∃ U : Set Z, IsOpen U ∧ code a ∈ U ∧
      ∀ b ∈ s, code b ∈ U → b = a) : s.Countable := by
  choose U ho hu hi using fun a : s ↦ h a a.property
  obtain ⟨t, ht, he⟩ := eq_open_union_countable U ho
  refine (ht.image Subtype.val).mono ?_
  intro a ha
  have hh : code a ∈ ⋃ i ∈ t, U i := he ▸ mem_iUnion.mpr ⟨⟨a, ha⟩, hu ⟨a, ha⟩⟩
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp hh
  exact ⟨b, hb, (hi b a ha hab).symm⟩

variable [MeasurableSpace A] [MeasurableSpace.CountablyGenerated Y]
    {p : Measure A} [IsProbabilityMeasure p] {κ : Kernel A Y} [IsMarkovKernel κ]

/-- Tests are local at one label. They may depend on the alternative. -/
def Separates (κ : Kernel A Y) (chart : A → X) (s : Set A) (a : A) : Prop :=
  ∃ (U : Set X) (ε : ℝ), IsOpen U ∧ chart a ∈ U ∧ 0 < ε ∧
    ∀ b ∈ s, chart b ∈ U → b ≠ a →
      ∃ E : Set Y, ε ≤ (κ a).real E - (κ b).real E

theorem countable_of_dominated {s : Set A} (chart : A → X)
    (ν : Measure Y) [IsFiniteMeasure ν]
    (hd : ∀ a ∈ s, κ a ≪ ν) (ht : ∀ a ∈ s, Separates κ chart s a) :
    s.Countable := by
  let f := fun a ↦ density ν (κ a)
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  haveI : SecondCountableTopology (Y →₁[ν] ℝ) := inferInstance
  apply countable_labels (fun a ↦ (chart a, f a))
  intro a ha
  obtain ⟨U, ε, ho, hu, hp, h⟩ := ht a ha
  refine ⟨U ×ˢ Metric.ball (f a) ε, ho.prod Metric.isOpen_ball,
    ⟨hu, Metric.mem_ball_self hp⟩, ?_⟩
  intro b hb hmem
  by_contra hba
  obtain ⟨E, hE⟩ := h b hb hmem.1 hba
  have hdist : dist (f b) (f a) < ε := hmem.2
  rw [dist_comm] at hdist
  exact (not_le.mpr hdist) (hE.trans (test_le_dist (hd a ha) (hd b hb) E))

/-- A single joint absolute continuity hypothesis suffices. In particular no
uniform bounds on likelihood ratios or on testing radii are required. -/
theorem countable_support (chart : A → X) (ν : Measure Y) [IsFiniteMeasure ν]
    (hjoint : p ⊗ₘ κ ≪ p.prod ν)
    {s : Set A} (hs : ∀ᵐ a ∂p, a ∈ s) (ht : ∀ a ∈ s, Separates κ chart s a) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, a ∈ t := by
  rw [← Measure.compProd_const] at hjoint
  have hd : ∀ᵐ a ∂p, κ a ≪ ν := by
    simpa only [Kernel.const_apply] using hjoint.kernel_of_compProd
  refine ⟨s ∩ {a | κ a ≪ ν}, countable_of_dominated chart ν (fun a ha ↦ ha.2) ?_,
    hs.and hd⟩
  intro a ha
  obtain ⟨U, ε, ho, hu, hp, h⟩ := ht a ha.1
  exact ⟨U, ε, ho, hu, hp, fun b hb ↦ h b hb.1⟩

end ExactA.Strict
