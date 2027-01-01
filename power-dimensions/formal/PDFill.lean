import PDLayer

/-! # One allocation saturates every threshold set -/

noncomputable section
open Finset
open scoped Classical

namespace ProductRates

variable {ι : Type*}

theorem take_first {w a b : ℝ} (hb : 0 ≤ b) :
    min w a + min (w - min w a) b = min w (a + b) := by
  rcases le_total w a with h | h
  · rw [min_eq_left h, sub_self, min_eq_left hb, add_zero,
      min_eq_left (show w ≤ a + b by linarith)]
  · rw [min_eq_right h, min_def, min_def]
    split_ifs <;> linarith

/-- Start with a position of maximal multiplicity. The same recursive allocation
saturates all superlevel sets, including those tied at the largest value. -/
theorem fill_layers (S : Finset ι) (n : ι → ℕ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (w : ℝ) (hw : 0 ≤ w) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ c i) ∧
      (∑ i ∈ S, x i) ≤ w ∧
      ∀ k, (∑ i ∈ layer S n k, x i) = min w (∑ i ∈ layer S n k, c i) := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => 0, fun i => ⟨le_rfl, hc i⟩, by simpa,
        fun k => by simp [layer, min_eq_right hw]⟩
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image n hS
    obtain ⟨y, hy, hb, hl⟩ := ih (S.erase i) (erase_ssubset hi)
      (w - min w (c i)) (sub_nonneg.mpr (min_le_left _ _))
    let x := Function.update y i (min w (c i))
    have xi : x i = min w (c i) := by simp [x]
    have rest (A : Finset ι) (h : A ⊆ S.erase i) :
        (∑ j ∈ A, x j) = ∑ j ∈ A, y j :=
      sum_congr rfl fun _ hj => Function.update_of_ne (mem_erase.mp (h hj)).1 _ _
    refine ⟨x, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · rw [hj, xi]
        exact ⟨le_min hw (hc _), min_le_right _ _⟩
      · simpa only [x, Function.update_of_ne hj] using hy j
    · rw [← insert_erase hi, sum_insert (notMem_erase _ _), xi, rest _ Subset.rfl]
      linarith
    · intro k
      by_cases hki : k < n i
      · have ht : layer (S.erase i) n k ⊆ S.erase i := filter_subset _ _
        have hnot : i ∉ layer (S.erase i) n k := fun h => notMem_erase i S (ht h)
        have e : layer S n k = insert i (layer (S.erase i) n k) := by
          conv_lhs => rw [← insert_erase hi]
          simp only [layer, filter_insert, if_pos hki]
        rw [e, sum_insert hnot, sum_insert hnot, xi, rest _ ht, hl k]
        exact take_first (sum_nonneg fun _ _ => hc _)
      · have e : layer S n k = ∅ := by
          ext j
          simp only [layer, mem_filter, notMem_empty, iff_false]
          exact fun hj => hki (lt_of_lt_of_le hj.2 (hmax _ hj.1))
        simp [e, min_eq_right hw]

end ProductRates
