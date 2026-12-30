import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Windows


variable {ι : Type*} [DecidableEq ι]

def span (a b : ι → ℕ) (i : ι) : Finset ℕ := Ico (a i) (a i + b i)

/-- A largest interval pays for all the intervals that it removes.
Indices are kept to handle labelled, possibly repeated, intervals. -/
theorem select (a b : ι → ℕ) (s : Finset ι) :
    ∃ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (span a b i) (span a b j)) ∧
      (s.biUnion (span a b)).card ≤ 3 * ∑ i ∈ t, b i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := exists_max_image s b hs
      let r := s.filter fun j => j ≠ i ∧ Disjoint (span a b i) (span a b j)
      have hr : r ⊆ s := filter_subset _ _
      have ni : i ∉ r := by simp [r]
      have ht : r ⊂ s := ⟨hr, fun h => ni (h hi)⟩
      obtain ⟨t, htr, pair, cost⟩ := ih r ht
      have avoid : ∀ j ∈ t, Disjoint (span a b i) (span a b j) :=
        fun j hj => (mem_filter.mp (htr hj)).2.2
      refine ⟨insert i t, insert_subset hi (htr.trans hr), ?_, ?_⟩
      · intro x hx y hy hne
        by_cases hxi : x = i
        · subst x
          exact avoid y ((mem_insert.mp hy).resolve_left (Ne.symm hne))
        have hxt := (mem_insert.mp hx).resolve_left hxi
        by_cases hyi : y = i
        · subst y
          exact (avoid x hxt).symm
        exact pair x hxt y ((mem_insert.mp hy).resolve_left hyi) hne
      let wide := Ico (a i - b i) (a i + 2 * b i)
      have small : wide.card ≤ 3 * b i := by
        dsimp [wide]
        rw [Nat.card_Ico]
        omega
      have sub : s.biUnion (span a b) ⊆ wide ∪ r.biUnion (span a b) := by
        intro x hx
        obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
        have hlen := hmax j hj
        by_cases he : j = i
        · subst j
          apply mem_union_left
          simp only [span, wide, mem_Ico] at hx ⊢
          omega
        by_cases h : Disjoint (span a b i) (span a b j)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, he, h⟩, hx⟩)
        obtain ⟨m, hmi, hmj⟩ := not_disjoint_iff.mp h
        apply mem_union_left
        simp only [span, wide, mem_Ico] at hx hmi hmj ⊢
        omega
      have total := (card_le_card sub).trans (card_union_le _ _)
      rw [sum_insert (fun h => ni (htr h))]
      omega
    · refine ⟨∅, empty_subset _, ?_, ?_⟩
      · simp
      · simp [not_nonempty_iff_eq_empty.mp hs]

end Windows

end FlagRecovery.Pressure
