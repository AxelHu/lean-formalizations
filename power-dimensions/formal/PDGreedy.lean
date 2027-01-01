import PDFill

/-! # Mixed colors and repeated occurrences of labels -/

noncomputable section
open Finset
open scoped Classical

namespace ProductRates

variable {ι V : Type*} [AddCommMonoid V] {D : V → ℝ}

/-- Section 5. No extra hypothesis on the number of copies of a label.
Every subfamily containing at most one occurrence of each label pays at most w. -/
theorem greedy (h : Cost D) (S : Finset ι) (n : ι → ℕ) (c : ι → V)
    (w : ℝ) (hw : D (∑ i ∈ S, c i) ≤ w) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ D (c i)) ∧
      (∀ T ⊆ S, ∑ i ∈ T, x i ≤ w) ∧
      D (∑ i ∈ S, n i • c i) ≤ ∑ i ∈ S, n i • x i := by
  obtain ⟨x, hx, hb, hl⟩ := fill_layers S n (fun i => D (c i))
    (fun i => h.nonneg (c i)) w ((h.nonneg _).trans hw)
  refine ⟨x, hx, ?_, ?_⟩
  · intro T hT
    exact le_trans (sum_le_sum_of_subset_of_nonneg hT fun i _ _ => (hx i).1) hb
  · rw [← sum_layers S n c, ← sum_layers S n x]
    refine (h.sum_le _ _).trans (sum_le_sum ?_)
    intro k _
    rw [hl]
    exact h.paid c hw (filter_subset _ _)

/-- A whole group of witnesses can be larger than the set of labels used. -/
theorem partial_group (h : Cost D) {T S : Finset ι} (e : T ⊆ S)
    (n : ι → ℕ) (c : ι → V) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ D (c i)) ∧
      (∀ A ⊆ T, ∑ i ∈ A, x i ≤ D (∑ i ∈ S, c i)) ∧
      D (∑ i ∈ T, n i • c i) ≤ ∑ i ∈ T, n i • x i :=
  greedy h T n c _ (h.sum_mono e c)

end ProductRates
