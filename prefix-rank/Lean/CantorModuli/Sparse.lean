module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A sliding-window inequality

For a collection of windows with distinguishable signatures, the number
of windows with few nonzero positions is bounded by a truncated binomial
sum. Every actual nonzero step pays for at most the window length.
-/

@[expose] public section
namespace CantorModuli

open Finset

def volume (m k : ℕ) : ℕ := ∑ j ∈ range k, m.choose j

def paid (z : ℕ → ℤ) (n : ℕ) : Finset ℕ :=
  (range n).filter fun i => z i ≠ 0

def window (z : ℕ → ℤ) (h i : ℕ) : Finset ℕ :=
  paid (fun t => z (i+t)) h

def record (z : ℕ → ℤ) (w : ℕ → ℕ → ℤ) (h i : ℕ) : Finset (ℕ × ℤ) :=
  (window z h i).image fun t => (t,w i t)

theorem record_le (z : ℕ → ℤ) (w : ℕ → ℕ → ℤ) (h i : ℕ) :
    #(record z w h i) ≤ #(window z h i) := card_image_le

theorem record_value {z : ℕ → ℤ} {w : ℕ → ℕ → ℤ} {h i j t : ℕ}
    (he : record z w h i = record z w h j)
    (ht : t < h) (hz : z (i+t) ≠ 0) : w i t = w j t := by
  have hv : (t,w i t) ∈ record z w h i :=
    mem_image_of_mem _ (show t ∈ window z h i from
      mem_filter.mpr ⟨mem_range.mpr ht,hz⟩)
  rw [he] at hv
  obtain ⟨a,_,e⟩ := mem_image.mp hv
  have he₁ : a = t := congrArg Prod.fst e
  subst a
  exact (congrArg Prod.snd e).symm

theorem token_match {z : ℕ → ℤ} {w : ℕ → ℕ → ℤ} {h i j : ℕ}
    (hz : ∀ i t, z (i+t) = 0 → w i t = 0)
    (he : record z w h i = record z w h j) :
    ∀ t < h, w i t = w j t := by
  intro t ht
  by_cases ha : z (i+t) = 0
  · by_cases hb : z (j+t) = 0
    · rw [hz i t ha,hz j t hb]
    exact (record_value he.symm ht hb).symm
  exact record_value he ht ha

variable {z : ℕ → ℤ} {w : ℕ → ℕ → ℤ} {h n k m : ℕ}

theorem sparse_count {tags : Finset (ℕ × ℤ)}
    (hu : #tags ≤ m)
    (hw : ∀ i < n, record z w h i ⊆ tags)
    (distinct : Set.InjOn (record z w h) ↑(range n)) :
    #((range n).filter fun i => #(window z h i) < k) ≤ volume m k := by
  let codes := (range k).biUnion fun j => powersetCard j tags
  refine (card_le_card_of_injOn (t := codes) (record z w h) ?_ ?_).trans ?_
  · intro i hi
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨_,mem_range.mpr ((record_le z w h i).trans_lt hk),
      mem_powersetCard.mpr ⟨hw i (mem_range.mp hi),rfl⟩⟩
  · exact distinct.mono (filter_subset _ _)
  · unfold codes volume
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro j _
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ hu

theorem sliding (z : ℕ → ℤ) (n h : ℕ) :
    ∑ i ∈ range n, #(window z h i) ≤ h * #(paid z (n+h)) := by
  have eq (i : ℕ) : #(window z h i) =
      ∑ t ∈ range h, if z (i+t) ≠ 0 then 1 else 0 := by
    rw [← sum_filter]
    simp [window, paid]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range h, #(paid z (n+h)) := by
      apply sum_le_sum
      intro t ht
      rw [← sum_filter, sum_const]
      simp
      apply card_le_card_of_injOn (fun i => i+t)
      · intro i hi
        obtain ⟨hi,hz⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr
          (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp ht)),hz⟩
      · intro a _ b _ e
        exact Nat.add_right_cancel e
    _ = _ := by simp

theorem many_paid {tags : Finset (ℕ × ℤ)}
    (hu : #tags ≤ m)
    (hw : ∀ i < n, record z w h i ⊆ tags)
    (distinct : Set.InjOn (record z w h) ↑(range n)) (k : ℕ) :
    (n - volume m k) * k ≤ h * #(paid z (n+h)) := by
  let bad (i : ℕ) := #(window z h i) < k
  let good := (range n).filter fun i => ¬bad i
  have hm := sparse_count (k := k) hu hw distinct
  have hp := card_filter_add_card_filter_not (s := range n) bad
  rw [card_range] at hp
  have hg : n - volume m k ≤ #good := by
    unfold good bad
    unfold bad at hp
    omega
  calc
    _ ≤ #good * k := Nat.mul_le_mul_right _ hg
    _ = ∑ _ ∈ good, k := by simp
    _ ≤ ∑ i ∈ good, #(window z h i) := by
      apply sum_le_sum
      intro i hi
      exact le_of_not_gt (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ range n, #(window z h i) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := sliding z n h

end CantorModuli
