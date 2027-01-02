import BZRank

/-! # Obstructions to a one-cell extension -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι : Type} {r : Finset ι → ℕ} {A B S T : Finset ι} {i : ι}

theorem obstruction (w : Width r) (hs : Free r S) (h : ¬ Free r (insert i S)) :
    ∃ A, Tight r S A ∧ r (insert i A) = r A := by
  unfold Free at h
  push Not at h
  obtain ⟨K,hk,hc⟩ := h
  have hi : i ∈ K := by
    by_contra hn
    apply not_le_of_gt hc
    apply hs
    intro j hj
    rcases mem_insert.mp (hk hj) with rfl|e
    · exact False.elim (hn hj)
    exact e
  have ha : K.erase i ⊆ S := fun j hj =>
    (mem_insert.mp (hk (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  have hcard := card_erase_add_one hi
  have h0 := hs ha
  have h1 := w.mono (erase_subset i K)
  have h2 := w.mono (singleton_subset_iff.mpr hi)
  rw [w.unit] at h2
  refine ⟨K.erase i,⟨ha,card_pos.mp (by omega),by omega⟩,?_⟩
  rw [insert_erase hi]
  omega

theorem same_span (w : Width r) (ha : A.Nonempty) (hab : A ⊆ B)
    (h : r (insert i A) = r A) : r (insert i B) = r B := by
  have hs : A ⊆ insert i A ∩ B := subset_inter (subset_insert _ _) hab
  have hm := w.meet (ha.mono hs)
  have ht := w.mono hs
  rw [insert_union, union_eq_right.mpr hab, h] at hm
  have hh := w.mono (subset_insert i B)
  omega

theorem tight_union (w : Width r) (hs : Free r S)
    (a : Tight r S A) (b : Tight r S B) (h : (A ∩ B).Nonempty) : Tight r S (A ∪ B) := by
  have hu := union_subset a.1 b.1
  have i := hs ((inter_subset_left (s₂ := B)).trans a.1)
  have u := hs hu
  have m := w.meet h
  rw [a.2.2, b.2.2] at m
  have n := card_union_add_card_inter A B
  exact ⟨hu,a.2.1.mono subset_union_left,by omega⟩

theorem block_disjoint (w : Width r) (hs : Free r S)
    (a : Block r S A) (b : Block r S B) (h : A ≠ B) : Disjoint A B := by
  rw [disjoint_left]
  intro j hj hj'
  have u := tight_union w hs a.1 b.1 ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩
  exact h ((a.2 u subset_union_left).trans (b.2 u subset_union_right).symm)

end BoxRank
