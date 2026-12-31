import Strict.AtomTest

/-! Fixed finite masks are chosen *before* the product length. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace ExactA.Strict

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]

omit [IsProbabilityMeasure p] in
theorem discard_null_singletons {s : Set A} (hc : s.Countable)
    (hs : ∀ᵐ a ∂p, a ∈ s) : ∀ᵐ a ∂p, a ∈ s ∧ 0 < p {a} := by
  let z := s ∩ {a | p {a} = 0}
  have hz : p (⋃ a ∈ z, {a}) = 0 :=
    (measure_biUnion_null_iff (hc.mono inter_subset_left)).mpr (fun _ ha ↦ ha.2)
  have hn : ∀ᵐ a ∂p, a ∉ ⋃ b ∈ z, {b} := by
    simpa [ae_iff] using hz
  filter_upwards [hs, hn] with a ha hna
  exact ⟨ha, pos_iff_ne_zero.mpr (fun he ↦ hna (mem_iUnion₂.mpr ⟨a, ⟨ha, he⟩, rfl⟩))⟩

theorem finite_atoms [MeasurableSingletonClass A]
    (hc : ∃ s : Set A, s.Countable ∧ ∀ᵐ a ∂p, a ∈ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set A, E.Finite ∧ E.Nonempty ∧ (∀ a ∈ E, 0 < p {a}) ∧ p.real Eᶜ ≤ δ := by
  obtain ⟨s, cs, hs⟩ := hc
  let t := s ∩ {a | 0 < p {a}}
  have ht : ∀ᵐ a ∂p, a ∈ t := discard_null_singletons cs hs
  obtain ⟨x, hx⟩ := ht.exists
  obtain ⟨f, hf⟩ := (cs.mono (inter_subset_left (t := {a | 0 < p {a}}))).exists_eq_range ⟨x,hx⟩
  let E := fun n : ℕ ↦ f '' Iic n
  have hE (n : ℕ) : (E n).Finite := (finite_Iic n).image f
  have hsub (n : ℕ) : E n ⊆ t := by
    change f '' Iic n ⊆ s ∩ {a | 0 < p {a}}
    rw [hf]
    exact image_subset_range _ _
  have hm : Monotone E := fun _ _ h ↦ image_mono (Iic_subset_Iic.mpr h)
  have hall : ∀ᵐ a ∂p, a ∈ ⋃ n, E n := by
    filter_upwards [ht] with a ha
    change a ∈ s ∩ {a | 0 < p {a}} at ha
    rw [hf] at ha
    obtain ⟨n, rfl⟩ := ha
    exact mem_iUnion.mpr ⟨n, n, mem_Iic.mpr le_rfl, rfl⟩
  have hz : p (⋂ n, (E n)ᶜ) = 0 := by
    simpa only [← compl_iUnion, compl_setOf, mem_setOf_eq] using (ae_iff.mp hall)
  have hlim := tendsto_measure_iInter_atTop (μ := p)
    (s := fun n ↦ (E n)ᶜ)
    (fun n ↦ (hE n).measurableSet.compl.nullMeasurableSet)
    (fun i j hij ↦ compl_subset_compl.mpr (hm hij))
    ⟨0, measure_ne_top _ _⟩
  rw [hz] at hlim
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at hr
  obtain ⟨n, hn⟩ := (hr.eventually (eventually_lt_nhds hδ)).exists
  exact ⟨E n, hE n, ⟨f n, n, mem_Iic.mpr le_rfl, rfl⟩,
    fun _ ha ↦ (hsub n ha).2, le_of_lt hn⟩

end ExactA.Strict
