module
public import TriplePrice.PivotRank
public import TriplePrice.Tensor

/-!
# Recovering a weighted inequality from noisy prefix ranks

Each class j can cover any set of source pivots whose weights are bounded
by cap j. Its rank loss b j is paid once by adding b j target entries of
weight cap j. The classes may overlap and need not be intervals.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Module Finset
open scoped Classical
variable {I J H A B k R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Discrete comparison by tails. Only thresholds attained by a source
entry are tested. Ties and a surplus of target entries are allowed. -/
theorem sum_le_of_tails (p : I → R) (q : J → R) (hq : ∀ j, 0 ≤ q j)
    (s : Finset I) (t : Finset J)
    (h : ∀ i ∈ s, (s.filter fun u => p i ≤ p u).card ≤
      (t.filter fun v => p i ≤ q v).card) :
    ∑ i ∈ s, p i ≤ ∑ j ∈ t, q j := by
  induction s using Finset.strongInductionOn generalizing t
  · rename_i s ih
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image s p hs
      have hpos := (Finset.card_pos.mpr
        (show (s.filter fun u => p i ≤ p u).Nonempty from
          ⟨i, mem_filter.mpr ⟨hi,le_rfl⟩⟩)).trans_le (h i hi)
      obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
      obtain ⟨hjt,hij⟩ := mem_filter.mp hj
      have hrest : ∑ u ∈ s.erase i, p u ≤ ∑ v ∈ t.erase j, q v := by
        apply ih _ (erase_ssubset hi)
        intro x hx
        have hle := hmax x (mem_erase.mp hx).2
        rw [filter_erase, filter_erase,
          card_erase_of_mem (mem_filter.mpr ⟨hi,hle⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hjt,hle.trans hij⟩)]
        exact Nat.sub_le_sub_right (h x (mem_erase.mp hx).2) _
      rw [← add_sum_erase s p hi, ← add_sum_erase t q hjt]
      exact add_le_add hij hrest
    · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
      exact sum_nonneg fun j _ => hq j

variable [Fintype H]

/-- Every retained threshold can use its own class. Adding one set
of auxiliary coordinates per class covers every corresponding deficit. -/
theorem sum_le_with_losses
    (p : I → R) (hp : ∀ i, 0 ≤ p i)
    (cap : H → R) (hc : ∀ j, 0 ≤ cap j) (b : H → ℕ)
    (s t : Finset I)
    (h : ∀ i ∈ s, ∃ j, p i ≤ cap j ∧
      (s.filter fun u => p i ≤ p u).card ≤ (t.filter fun u => p i ≤ p u).card + b j) :
    ∑ i ∈ s, p i ≤ (∑ i ∈ t, p i) + ∑ j, (b j : R) * cap j := by
  let E := Σ j, Fin (b j)
  let q : I ⊕ E → R := Sum.elim p (fun z => cap z.1)
  have hq : ∀ z, 0 ≤ q z := by
    rintro (i|⟨j,r⟩)
    · exact hp i
    · exact hc j
  let T := t.disjSum (univ : Finset E)
  have he : ∑ z ∈ T, q z = (∑ i ∈ t, p i) + ∑ j, (b j : R) * cap j := by
    unfold T
    rw [sum_disjSum]
    change _ + (∑ z : Σ j, Fin (b j), cap z.1) = _
    rw [Fintype.sum_sigma]
    simp [q, nsmul_eq_mul]
  rw [← he]
  apply sum_le_of_tails p q hq
  intro i hi
  obtain ⟨j,hj,hc'⟩ := h i hi
  let add : Finset E := (univ : Finset (Fin (b j))).image fun x => Sigma.mk j x
  have ha : add.card = b j := by
    have hin : Function.Injective (fun x : Fin (b j) => (Sigma.mk j x : E)) :=
      fun _ _ heq => by simpa using heq
    unfold add
    rw [card_image_of_injective _ hin, card_univ, Fintype.card_fin]
  have hsub : (t.filter fun u => p i ≤ p u).disjSum add ⊆
      T.filter (fun z => p i ≤ q z) := by
    rintro (x|z) hz
    · have hx : x ∈ t ∧ p i ≤ p x := by simpa using hz
      exact mem_filter.mpr ⟨by simp [T,hx.1],hx.2⟩
    · have hx : z ∈ add := by simpa using hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨by simp [T],hj⟩
  have hr := card_le_card hsub
  rw [card_disjSum, ha] at hr
  exact hc'.trans hr

variable [Field k] [Fintype I] [LinearOrder A] [LinearOrder B]

/-- Upper level sets of a vector of coordinate weights. -/
def heavier (p : I → R) (i : I) : Finset I :=
  univ.filter fun l => p i ≤ p l

omit [Field R] [IsStrictOrderedRing R] in
@[simp] theorem mem_heavier {p : I → R} {i l : I} :
    l ∈ heavier p i ↔ p i ≤ p l := by simp [heavier]

/-- The maximum pivot mass before the diagonal is bounded by the
minimum mass afterwards plus discarded mass and one term per class. -/
theorem mass_le_prefix
    (p : I → R) (hp : ∀ i, 0 ≤ p i)
    {a : I → A} {b : I → B} (ha : Function.Injective a) (hb : Function.Injective b)
    (hpa : ∀ x y, a x ≤ a y → p x ≤ p y)
    (hpb : ∀ x y, b x ≤ b y → p y ≤ p x)
    (U W : Submodule k (I → k)) (keep : Finset I)
    (cap : H → R) (hc : ∀ j, 0 ≤ cap j) (loss : H → ℕ)
    (h : ∀ i ∈ keep, ∃ j, p i ≤ cap j ∧
      finrank k (U.map (prefixMap k (heavier p i))) ≤
        finrank k (supported W (heavier p i)) + loss j) :
    mass p a U ≤ mass p b W + (∑ j, (loss j : R) * cap j) + ∑ i ∈ keepᶜ, p i := by
  let S := pivots a U
  let T := pivots b W
  have h1 : ∑ i ∈ S.filter (· ∈ keep), p i ≤
      (∑ i ∈ T, p i) + ∑ j, (loss j : R) * cap j := by
    apply sum_le_with_losses p hp cap hc loss
    intro i hi
    obtain ⟨j,hj,hj'⟩ := h i (mem_filter.mp hi).2
    have hi₁ : ∀ x ∈ heavier p i, ∀ y, a x ≤ a y → y ∈ heavier p i :=
      fun x hx y hxy => mem_heavier.mpr ((mem_heavier.mp hx).trans (hpa x y hxy))
    have hi₂ : ∀ x ∈ heavier p i, ∀ y, b y ≤ b x → y ∈ heavier p i :=
      fun x hx y hyx => mem_heavier.mpr ((mem_heavier.mp hx).trans (hpb y x hyx))
    rw [rank_prefix ha _ _ hi₁, rank_supported hb _ _ hi₂] at hj'
    simp only [mem_heavier] at hj'
    exact ⟨j, hj, (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hj'⟩
  have h2 : ∑ i ∈ S.filter (fun i => i ∉ keep), p i ≤ ∑ i ∈ keepᶜ, p i := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
    exact fun i hi => mem_compl.mpr (mem_filter.mp hi).2
  have h3 := add_le_add h1 h2
  rw [sum_filter_add_sum_filter_not] at h3
  exact h3

end TriplePrice
