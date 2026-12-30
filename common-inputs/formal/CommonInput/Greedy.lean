import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Greedy partitions of a hereditary family on weighted support. -/

noncomputable section

namespace CommonInput

namespace Cover

open Finset

variable {A : Type*} [DecidableEq A]

/-- A cost certificate for the greedy removal index.  Every admissible set
can be tested, including sets that were never chosen. -/
theorem schedule (p : A → ℝ) (pos : ∀ a, 0 < p a) (ok : Finset A → Prop)
    (empty : ok ∅) (sing : ∀ a, ok {a})
    (down : ∀ {C D}, C ⊆ D → ok D → ok C) (T : Finset A) :
    ∃ j : A → ℕ,
      (∀ a ∈ T, 1 ≤ j a ∧ j a ≤ T.card) ∧
      (∀ i, ok (T.filter fun a => j a = i)) ∧
      ∀ D ⊆ T, ok D → ∑ a ∈ D, p a * (j a : ℝ) ≤ ∑ a ∈ T, p a := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : T.Nonempty
    · let family := T.powerset.filter ok
      have eligible (D : Finset A) : D ∈ family ↔ D ⊆ T ∧ ok D := by
        simp [family]
      obtain ⟨b,hb⟩ := ht
      have hb' := (eligible {b}).mpr ⟨singleton_subset_iff.mpr hb, sing b⟩
      obtain ⟨C, hc, largest⟩ :=
        exists_max_image family (fun s => ∑ a ∈ s, p a) ⟨{b},hb'⟩
      obtain ⟨sub, good⟩ := (eligible C).mp hc
      have nonempty : C.Nonempty := by
        by_contra h
        have hmax := largest {b} hb'
        rw [not_nonempty_iff_eq_empty.mp h, sum_empty, sum_singleton] at hmax
        exact (pos b).not_ge hmax
      have less := sdiff_ssubset sub nonempty
      obtain ⟨k, bounds, rows, cost⟩ := ih (T \ C) less
      let j := fun a => if a ∈ C then 1 else k a + 1
      refine ⟨j, ?_, ?_, ?_⟩
      · intro a ha
        have lt := card_lt_card less
        by_cases h : a ∈ C
        · simp only [j, if_pos h]
          omega
        · have := bounds a (mem_sdiff.mpr ⟨ha,h⟩)
          simp only [j, if_neg h]
          omega
      · intro i
        by_cases h : i = 1
        · apply down _ good
          intro a ha
          obtain ⟨atT, eq⟩ := mem_filter.mp ha
          by_contra off
          have := bounds a (mem_sdiff.mpr ⟨atT,off⟩)
          simp only [j, if_neg off] at eq
          omega
        · apply down _ (rows (i-1))
          intro a ha
          obtain ⟨atT, eq⟩ := mem_filter.mp ha
          have off : a ∉ C := by
            intro mem
            exact h (by simpa [j,mem] using eq.symm)
          simp only [j, if_neg off] at eq
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨atT,off⟩, by omega⟩
      · intro D hdt hd
        have hdc : D \ C ⊆ T \ C := by
          intro a ha
          obtain ⟨ad, ac⟩ := mem_sdiff.mp ha
          exact mem_sdiff.mpr ⟨hdt ad,ac⟩
        have hc' := cost (D \ C) hdc (down sdiff_subset hd)
        have hd' := largest D ((eligible D).mpr ⟨hdt,hd⟩)
        calc
          _ = ∑ a ∈ D, ((if a ∉ C then p a * (k a : ℝ) else 0) + p a) := by
            apply sum_congr rfl
            intro a _
            by_cases h : a ∈ C <;> simp [j,h,mul_add]
          _ = (∑ a ∈ D \ C, p a * (k a : ℝ)) + ∑ a ∈ D, p a := by
            rw [sum_add_distrib, ← sum_filter]
            have he : D.filter (fun a => a ∉ C) = D \ C := by ext; simp
            rw [he]
          _ ≤ _ := (add_le_add hc' hd').trans_eq (sum_sdiff sub)
    · refine ⟨fun _ => 0, ?_⟩
      simp [not_nonempty_iff_eq_empty.mp ht, empty]

end Cover

end CommonInput
