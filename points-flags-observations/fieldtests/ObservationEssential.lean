import ObservationChannel

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict

namespace Future

variable {A X Y : Type*} [MeasurableSpace A] {p : Measure A}
    [TopologicalSpace X] [SecondCountableTopology X]

/-- The null set of competitors may depend on the centre. Neither
the code nor the set of centres is required to be measurable. -/
theorem essential_labels (code : A → X) (s : Set A)
    (hs : ∀ a ∈ s, ∃ U : Set X, IsOpen U ∧ code a ∈ U ∧
      ∀ᵐ b ∂p, code b ∈ U → b = a) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ b ∂p, b ∈ s → b ∈ t := by
  choose U ho hu hi using fun a : s => hs a a.property
  obtain ⟨t, ht, he⟩ := eq_open_union_countable U ho
  have h : ∀ᵐ b ∂p, ∀ a ∈ t, code b ∈ U a → b = a :=
    (ae_ball_iff ht).mpr fun a _ => hi a
  refine ⟨Subtype.val '' t, ht.image _, ?_⟩
  filter_upwards [h] with b hb
  intro hmem
  have hh : code b ∈ ⋃ i ∈ t, U i := he ▸ mem_iUnion.mpr ⟨⟨b,hmem⟩, hu ⟨b,hmem⟩⟩
  obtain ⟨a, ha, hab⟩ := mem_iUnion₂.mp hh
  exact ⟨a, ha, (hb a ha hab).symm⟩

variable [MeasurableSpace Y]

def Gap (p : Measure A) (κ : Kernel A Y) (chart : A → X) (a : A) : Prop :=
  ∃ (U : Set X) (ε : ℝ), IsOpen U ∧ chart a ∈ U ∧ 0 < ε ∧
    ∀ᵐ b ∂p, chart b ∈ U → b ≠ a →
      ∃ E : Set Y, ε ≤ (κ a).real E - (κ b).real E

theorem essential_support [MeasurableSpace.CountablyGenerated Y]
    (κ : Kernel A Y) [IsMarkovKernel κ] (chart : A → X) (ν : Measure Y) [IsFiniteMeasure ν]
    (hd : ∀ᵐ a ∂p, κ a ≪ ν) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, Gap p κ chart a → a ∈ t := by
  let f := fun a => density ν (κ a)
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  haveI : SecondCountableTopology (Y →₁[ν] ℝ) := inferInstance
  let s := {a | κ a ≪ ν ∧ Gap p κ chart a}
  have ht : ∀ a ∈ s, ∃ U : Set (X × (Y →₁[ν] ℝ)), IsOpen U ∧ (chart a, f a) ∈ U ∧
      ∀ᵐ b ∂p, (chart b, f b) ∈ U → b = a := by
    rintro a ⟨ha, U, ε, ho, hu, hp, h⟩
    refine ⟨U ×ˢ Metric.ball (f a) ε, ho.prod Metric.isOpen_ball,
      ⟨hu, Metric.mem_ball_self hp⟩, ?_⟩
    filter_upwards [hd,h] with b hb he
    intro hm
    by_contra hba
    obtain ⟨E,hE⟩ := he hm.1 hba
    have hdist : dist (f b) (f a) < ε := hm.2
    rw [dist_comm] at hdist
    exact (not_le.mpr hdist) (hE.trans (test_le_dist ha hb E))
  obtain ⟨t, htc, hfull⟩ := essential_labels (fun a => (chart a, f a)) s ht
  refine ⟨t, htc, ?_⟩
  filter_upwards [hd,hfull] with a ha hf
  exact fun hg => hf ⟨ha, hg⟩

end Future

end ExactA.Strict
end
