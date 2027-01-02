module
public import TriplePrice.WeightedSlice

/-!
# Counting the rows retained on the entire slice
Split at the last coordinate and work on the smaller of the two
complementary levels. The ballot bound handles the central level.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finset
open scoped Classical

def standard (n k : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter (fun X => X.card ≤ k ∧ X.card ≤ n-k ∧ ballot X)

theorem mem_standard {n k : ℕ} {X : Finset ℕ} :
    X ∈ standard n k ↔ X ⊆ range n ∧ X.card ≤ k ∧ X.card ≤ n-k ∧ ballot X := by
  simp only [standard, mem_filter, mem_powerset]

theorem ballot_le {X : Finset ℕ} {n : ℕ} (hs : X ⊆ range n) (h : ballot X) :
    2 * X.card ≤ n := by
  have hb := h n
  rwa [inter_eq_left.mpr hs] at hb

theorem ballot_sub {X Z : Finset ℕ} (hs : X ⊆ Z) (h : ballot Z) : ballot X := by
  intro m
  exact (Nat.mul_le_mul_left 2 (card_le_card (inter_subset_inter hs (Subset.refl _)))).trans (h m)

theorem standard_zero (n : ℕ) : standard n 0 = {∅} := by
  ext X
  rw [mem_standard, mem_singleton]
  constructor
  · exact fun h => card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2.1)
  · rintro rfl
    simp [ballot]

theorem standard_swap {n k : ℕ} (h : k ≤ n) : standard n (n-k) = standard n k := by
  ext X
  rw [mem_standard, mem_standard, Nat.sub_sub_self h]
  tauto

theorem discard_last {n k : ℕ} (hk : 2*(k+1) ≤ n+1) :
    ((standard (n+1) (k+1)).filter fun X => n ∉ X) = standard n (k+1) := by
  ext X
  rw [mem_filter, mem_standard, mem_standard]
  constructor
  · rintro ⟨⟨hx,hc,_,hb⟩,hn⟩
    have hs : X ⊆ range n := by
      intro i hi
      have hh := mem_range.mp (hx hi)
      have hn' : i ≠ n := fun e => hn (e ▸ hi)
      exact mem_range.mpr (by omega)
    have ht := ballot_le hs hb
    exact ⟨hs,hc,by omega,hb⟩
  · rintro ⟨hx,hc,_,hb⟩
    exact ⟨⟨hx.trans (range_mono (by omega)),hc,by omega,hb⟩,
      fun h => (Nat.lt_irrefl n) (mem_range.mp (hx h))⟩

theorem keep_last {n k : ℕ} (hk : 2*(k+1) ≤ n+1) :
    ((standard (n+1) (k+1)).filter fun X => n ∈ X).card = (standard n k).card := by
  refine card_bij' (fun X _ => X.erase n) (fun X _ => insert n X) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hp,hn⟩ := mem_filter.mp hX
    obtain ⟨hx,hc,_,hb⟩ := mem_standard.mp hp
    rw [mem_standard]
    have he := card_erase_of_mem hn
    refine ⟨?_, by omega, by omega, ballot_sub (erase_subset _ _) hb⟩
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
    have h := mem_range.mp (hx h₂)
    exact mem_range.mpr (by omega)
  · intro X hX
    obtain ⟨hx,hc,_,hb⟩ := mem_standard.mp hX
    have hn : n ∉ X := fun h => (Nat.lt_irrefl n) (mem_range.mp (hx h))
    have he := card_insert_of_notMem hn
    rw [mem_filter, mem_standard]
    refine ⟨⟨insert_subset (mem_range.mpr (by omega)) (hx.trans (range_mono (by omega))),
      by omega, by omega, ?_⟩, mem_insert_self _ _⟩
    intro m
    by_cases hm : n ∈ range m
    · have hl := mem_range.mp hm
      have ht := card_le_card (inter_subset_left (s₁ := insert n X) (s₂ := range m))
      omega
    · rw [insert_inter_of_notMem hm]
      exact hb m
  · intro X hX
    exact insert_erase (mem_filter.mp hX).2
  · intro X hX
    have hx := (mem_standard.mp hX).1
    exact erase_insert (fun h => (Nat.lt_irrefl n) (mem_range.mp (hx h)))

theorem standard_count (n k : ℕ) (h : k ≤ n) :
    (standard n k).card = n.choose k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk, standard_zero]
  | succ n ih =>
    have step : ∀ l, 2*l ≤ n+1 → (standard (n+1) l).card = (n+1).choose l := by
      intro l hl
      cases l with
      | zero => simp [standard_zero]
      | succ l =>
        rw [← card_filter_add_card_filter_not (s := standard (n+1) (l+1)) (fun X => n ∈ X),
          keep_last hl, discard_last hl, ih l (by omega), ih (l+1) (by omega), Nat.choose_succ_succ]
    by_cases hl : 2*k ≤ n+1
    · exact step k hl
    · have hc := step (n+1-k) (by omega)
      rwa [standard_swap h, Nat.choose_symm h] at hc

end TriplePrice.Bier
