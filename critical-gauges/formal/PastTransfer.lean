import KnownGains

/-! The martingale typically lives on a two-sided extension. Only the
observed price has to descend to the one-sided process. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
namespace Critical.Selected

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure W}

theorem measurable_peak {u : ℕ → X → ℝ} (m : ∀ n, Measurable (u n)) (k : ℝ) :
    MeasurableSet {x | Ties.Peak (fun n => u n x) k} := by
  let δ (j : ℕ) : ℝ := 1/(j+1:ℝ)
  let high j n := {x | u n x < k + δ j}
  let low j n := {x | k - δ j < u n x}
  have e : {x | Ties.Peak (fun n => u n x) k} =
      ⋂ j, (⋃ i : ℕ, ⋂ n ≥ i, high j n) ∩ (⋂ i : ℕ, ⋃ n ≥ i, low j n) := by
    ext x
    simp only [high,low,mem_setOf_eq,mem_iInter,mem_inter_iff,mem_iUnion,exists_prop]
    constructor
    · intro h j
      have p : 0 < δ j := by unfold δ; positivity
      exact ⟨eventually_atTop.mp (h _ p).1,frequently_atTop.mp (h _ p).2⟩
    · intro h ε he
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt he
      have le : δ j < ε := hj
      exact ⟨(eventually_atTop.mpr (h j).1).mono fun _ h' =>
        h'.trans (add_lt_add_right le _),
        (frequently_atTop.mpr (h j).2).mono fun _ h' =>
          (sub_lt_sub_left le k).trans h'⟩
  rw [e]
  apply MeasurableSet.iInter
  intro j
  exact (MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_lt (m n) measurable_const).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (m n))

theorem descend_peak {π : W → X} (law : MeasurePreserving π ν μ)
    {u : ℕ → X → ℝ} (m : ∀ n, Measurable (u n)) {k : ℝ}
    (g : ∀ᵐ w ∂ν, Ties.Peak (fun n => u n (π w)) k) :
    ∀ᵐ x ∂μ, Ties.Peak (fun n => u n x) k := by
  rw [← law.map_eq]
  exact (ae_map_iff law.measurable.aemeasurable (measurable_peak m k)).mpr g

end Critical.Selected
