module
public import TriplePrice.RecordRows
public import TriplePrice.Pinning

/-!
# A triangular relation on a slice
The identity counts s-subsets of A avoiding W by inclusion-exclusion.
The coefficient of any selected s-subset of W is a unit. There is no
division by a binomial coefficient, also in small characteristic.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finset
variable {I : Type*} [DecidableEq I]

theorem containing {A L : Finset I} (hs : L ⊆ A) {s : ℕ} (hl : L.card ≤ s) :
    ((A.powersetCard s).filter fun T => L ⊆ T).card =
       (A.card - L.card).choose (s - L.card) := by
  rw [← card_sdiff_of_subset hs, ← card_powersetCard]
  apply card_bij (fun T _ => T \ L)
  · intro T hT
    obtain ⟨h,hL⟩ := mem_filter.mp hT
    obtain ⟨hA,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff hA (Subset.refl L), by rw [card_sdiff_of_subset hL, hc]⟩
  · intro T hT U hU he
    have h₁ := (mem_filter.mp hT).2
    have h₂ := (mem_filter.mp hU).2
    simpa only [sdiff_union_of_subset h₁, sdiff_union_of_subset h₂] using
      congrArg (fun X => X ∪ L) he
  · intro U hU
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
    have hd : Disjoint U L := disjoint_of_subset_left hu sdiff_disjoint
    refine ⟨U ∪ L, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, subset_union_right⟩,
      union_sdiff_cancel_right hd⟩
    · exact union_subset (hu.trans sdiff_subset) hs
    · rw [card_union_of_disjoint hd, hc, Nat.sub_add_cancel hl]

def small (W : Finset I) (s : ℕ) := W.powerset.filter fun L => L.card ≤ s

omit [DecidableEq I] in
theorem small_mem {L W : Finset I} {s : ℕ} :
    L ∈ small W s ↔ L ⊆ W ∧ L.card ≤ s := by
  simp only [small, mem_filter, mem_powerset]

theorem avoidance (A W : Finset I) (s : ℕ) (h : (A \ W).card < s) :
    ∑ L ∈ small W s, (if L ⊆ A then
      (-1 : ℤ) ^ L.card * ((A.card - L.card).choose (s - L.card) : ℤ) else 0) = 0 := by
  let f (L T : Finset I) := if L ⊆ T then (-1 : ℤ) ^ L.card else 0
  trans ∑ L ∈ small W s, ∑ T ∈ A.powersetCard s, f L T
  · refine sum_congr rfl ?_
    intro L hL
    by_cases hl : L ⊆ A
    · rw [ite_eq_left hl]
      unfold f
      rw [← sum_filter, sum_const, nsmul_eq_mul, containing hl (small_mem.mp hL).2, mul_comm]
    · rw [ite_eq_right hl]
      symm
      apply sum_eq_zero
      intro T hT
      exact ite_eq_right fun ht => hl (ht.trans (mem_powersetCard.mp hT).1)
  rw [sum_comm]
  apply sum_eq_zero
  intro T hT
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
  have hn : (W ∩ T).Nonempty := by
    by_contra h0
    have hi : T ⊆ A \ W := by
      intro x hx
      exact mem_sdiff.mpr ⟨ht hx, fun hw => h0 ⟨x,mem_inter.mpr ⟨hw,hx⟩⟩⟩
    exact (not_le.mpr h) (hc ▸ card_le_card hi)
  have he : (small W s).filter (fun L => L ⊆ T) = (W ∩ T).powerset := by
    ext L
    rw [mem_filter, small_mem, mem_powerset]
    exact ⟨fun ⟨⟨hw,_⟩,hu⟩ => subset_inter hw hu,
      fun hl => ⟨⟨hl.trans inter_subset_left,
        (card_le_card (hl.trans inter_subset_right)).trans_eq hc⟩, hl.trans inter_subset_right⟩⟩
  unfold f
  rw [← sum_filter, he]
  exact sum_powerset_neg_one_pow_card_of_nonempty hn

theorem slice (C W Y : Finset I) (s k : ℕ) (hy : Y.card = k) (hd : Disjoint C W)
    (h : ((Y \ C) \ W).card < s) :
    ∑ L ∈ small W s, (if C ∪ L ⊆ Y then
      (-1 : ℤ) ^ L.card * ((k - C.card - L.card).choose (s - L.card) : ℤ) else 0) = 0 := by
  by_cases hc : C ⊆ Y
  · have ha := avoidance (Y \ C) W s h
    rw [card_sdiff_of_subset hc, hy] at ha
    refine Eq.trans (sum_congr rfl ?_) ha
    intro L hL
    have he : C ∪ L ⊆ Y ↔ L ⊆ Y \ C := by
      constructor
      · intro hY x hx
        exact mem_sdiff.mpr ⟨hY (mem_union_right _ hx),
          fun hx' => disjoint_left.mp hd hx' ((small_mem.mp hL).1 hx)⟩
      · exact fun hs => union_subset hc (hs.trans sdiff_subset)
    simp only [he]
  · apply sum_eq_zero
    intro L _
    exact ite_eq_right fun hu => hc (subset_union_left.trans hu)

end TriplePrice.Bier
