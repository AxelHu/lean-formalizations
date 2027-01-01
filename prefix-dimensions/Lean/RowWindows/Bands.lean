module
public import RowWindows.CutFlow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A common test for an arbitrary tuple of independently shifted addresses

A batch may be spoiled by the size of the translation or by the first
row transition. Thin the batches to have disjoint danger intervals.
Only an average bound is needed. For each batch all k-element subsets
of its label alphabet are assigned slots before the tuple is specified.
-/

@[expose] public section
namespace RowWindows.Bands
open Finset

variable {R m : ℕ}

structure Clocks (R : ℕ) where
  lo : Fin R → ℕ
  hi : Fin R → ℕ
  gap : ∀ i j, i < j → hi i ≤ lo j

def danger (c : Clocks R) (x y : Fin m → ℕ) (i : Fin R) : Finset (Fin m) :=
  univ.filter fun j => c.lo i < x j ∧ x j < c.hi i ∨ c.lo i < y j ∧ y j < c.hi i

theorem hit_once (c : Clocks R) (z : ℕ) :
    (univ.filter fun i => c.lo i < z ∧ z < c.hi i).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,hi₁,hi₂⟩ := mem_filter.mp hi
  obtain ⟨_,hj₁,hj₂⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with he | he | he
  · have := c.gap i j he
    omega
  · exact he
  · have := c.gap j i he
    omega

theorem sum_danger (c : Clocks R) (x y : Fin m → ℕ) :
    (∑ i, (danger c x y i).card) ≤ 2*m := by
  simp only [danger, card_filter]
  rw [sum_comm]
  have aux (j : Fin m) :
      ∑ i : Fin R, (if c.lo i < x j ∧ x j < c.hi i ∨
        c.lo i < y j ∧ y j < c.hi i then 1 else (0 : ℕ)) ≤ 2 := by
    rw [← card_filter]
    have h := card_union_le
      (univ.filter fun i => c.lo i < x j ∧ x j < c.hi i)
      (univ.filter fun i => c.lo i < y j ∧ y j < c.hi i)
    refine le_trans (card_le_card ?_) (h.trans
      (Nat.add_le_add (hit_once c (x j)) (hit_once c (y j))))
    intro i
    simp
  refine (sum_le_sum fun j _ => aux j).trans ?_
  simp [Nat.mul_comm]

theorem good_batch (c : Clocks R) (hR : R > 0) (x y : Fin m → ℕ) :
    ∃ i, R * (danger c x y i).card ≤ 2*m := by
  have hn : (univ : Finset (Fin R)).Nonempty := ⟨⟨0,hR⟩,mem_univ _⟩
  have hs : (∑ i, R * (danger c x y i).card) ≤ ∑ _ : Fin R, 2*m := by
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ (sum_danger c x y)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le hn hs
  exact ⟨i,hi⟩

def events (N k : ℕ) := powersetCard k (univ : Finset (Fin N))

theorem slot_count (N k : ℕ) :
    Fintype.card ↥(events N k) = N.choose k := by
  rw [Fintype.card_coe,events,card_powersetCard,card_univ,Fintype.card_fin]

theorem covers {N k : ℕ} (hm : m ≤ k) (hk : k ≤ N) (f : Fin m → Fin N) :
    ∃ E : ↥(events N k), ∀ j, f j ∈ E.val := by
  have hc : (univ.image f).card ≤ k := card_image_le.trans (by simpa using hm)
  obtain ⟨u,hu,hs,hcard⟩ := exists_subsuperset_card_eq
    (subset_univ (univ.image f)) hc (by simpa using hk)
  exact ⟨⟨u,mem_powersetCard.mpr ⟨hs,hcard⟩⟩,fun j => hu (mem_image_of_mem _ (mem_univ j))⟩

/-- Slot maps are chosen before all shifts, first transitions and labels. -/
theorem simultaneous (c : Clocks R) (hR : R > 0) (N k L : Fin R → ℕ)
    (hk : ∀ i, k i ≤ N i) (hc : ∀ i, (N i).choose (k i) ≤ L i) :
    ∃ assign : ∀ i, ↥(events (N i) (k i)) ↪ Fin (L i),
      ∀ (m : ℕ), (∀ i, m ≤ k i) → ∀ (x y : Fin m → ℕ)
          (f : ∀ i, Fin m → Fin (N i)),
        ∃ i E, (assign i E).val < L i ∧
          R * (danger c x y i).card ≤ 2*m ∧ ∀ j, f i j ∈ E.val := by
  have hab (i : Fin R) : Nonempty (↥(events (N i) (k i)) ↪ Fin (L i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [slot_count, Fintype.card_fin]
    exact hc i
  refine ⟨fun i => Classical.choice (hab i),?_⟩
  intro m hm x y f
  obtain ⟨i,hi⟩ := good_batch c hR x y
  obtain ⟨E,hE⟩ := covers (hm i) (hk i) (f i)
  exact ⟨i,E,Fin.isLt _,hi,hE⟩

end RowWindows.Bands
