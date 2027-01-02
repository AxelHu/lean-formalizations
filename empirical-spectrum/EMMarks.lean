import EMLayer
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset

/-! # Spaced tests with descriptions of sublinear length -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- All allowed descriptions for a suffix in a word of length n. Only the
residue and a subset of at most floor(n/L)+1 possible positions are written. -/
def descriptions (n L : ℕ) : Finset (Finset ℕ) :=
  (range L).biUnion fun r =>
    ((range (n/L+1)).image fun a => r+L*a).powerset

theorem description_count (n L : ℕ) :
    (descriptions n L).card ≤ L * 2^(n/L+1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ range L, 2^(n/L+1) := by
      apply sum_le_sum
      intro r _
      rw [card_powerset]
      apply Nat.pow_le_pow_right (by decide)
      exact card_image_le.trans (le_of_eq (card_range _))
    _ = _ := by simp

theorem marks_recorded (s : Finset ℕ) {L n r : ℕ} (hr : r < L)
    (hi : ∀ i ∈ s, i ≤ n) (he : ∀ i ∈ s, i % L = r) :
    s ∈ descriptions n L := by
  refine mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_powerset.mpr ?_⟩
  intro x hx
  apply mem_image.mpr
  exact ⟨x/L,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hi _ hx))),
    by rw [← he _ hx, Nat.mod_add_div]⟩

theorem residue_marks (s : Finset ℕ) {L n : ℕ} (hL : 0 < L)
    (hi : ∀ i ∈ s, i ≤ n) :
    ∃ S ∈ descriptions n L, S ⊆ s ∧ s.card ≤ L*S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j := by
  obtain ⟨r,hr,hr'⟩ := exists_max_image (range L)
    (fun r => (s.filter fun x => x % L = r).card) (nonempty_range_iff.mpr hL.ne')
  let S := s.filter fun x => x % L = r
  refine ⟨S,marks_recorded S (mem_range.mp hr)
    (fun _ h => hi _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2),
    filter_subset _ _, ?_, ?_⟩
  · have h : Set.MapsTo (fun x => x % L) (↑s : Set ℕ) (↑(range L) : Set ℕ) :=
      fun _ _ => mem_range.mpr (Nat.mod_lt _ hL)
    rw [card_eq_sum_card_fiberwise h]
    simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul _ _ _ hr'
  · intro i h j h' hij
    have hd : L ∣ j-i := (Nat.modEq_iff_dvd' hij.le).mp
      (show i % L = j % L from (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    have := Nat.le_of_dvd (show 0 < j-i by omega) hd
    omega

end Empirical
