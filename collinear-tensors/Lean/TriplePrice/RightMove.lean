module
public import TriplePrice.Bier

/-!
# Moving positions to the right
The same matching gives the required row, divisibility in an arbitrary
commutative ring, and strict descent of a natural-number measure.
All positions are zero-based.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finset

structure RightFamily (n : ℕ) (D : Set (Finset ℕ)) : Prop where
  bounded : ∀ X ∈ D, X ⊆ range n
  down : ∀ X ∈ D, ∀ S, S ⊆ X → S ∈ D
  move : ∀ (C : Finset ℕ) (i j : ℕ), i < j → j < n → insert i C ∈ D → insert j C ∈ D

variable {R : Type*} [CommRing R] {n : ℕ} {D : Set (Finset ℕ)}

def budget (n : ℕ) (X : Finset ℕ) := ∑ i ∈ X, (n-i)

theorem match_positions (F : RightFamily n D) (d : ℕ → R)
    (hd : ∀ i j, i < j → j < n → d j ∣ d i)
    (U V : Finset ℕ) (hu : U ⊆ range n) (hv : V ⊆ range n)
    (he : V.card ≤ U.card) (hl : ∀ i ∈ U, ∀ j ∈ V, i < j) :
    (∀ C : Finset ℕ, C ∪ U ∈ D → C ∪ V ∈ D) ∧
    (∏ j ∈ V, d j) ∣ (∏ i ∈ U, d i) ∧
    (U.Nonempty → budget n V < budget n U) := by
  induction V using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨fun C hc => ?_, by simp, ?_⟩
    · rw [union_empty]
      exact F.down _ hc _ subset_union_left
    · rintro ⟨i,hi⟩
      have hi' := mem_range.mp (hu hi)
      unfold budget
      rw [sum_empty, ← add_sum_erase _ _ hi]
      omega
  | @insert j V hj ih =>
    rw [card_insert_of_notMem hj] at he
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
    have hij := hl i hi j (mem_insert_self _ _)
    have hjn := mem_range.mp (hv (mem_insert_self _ _))
    have hV := (Finset.subset_insert j V).trans hv
    obtain ⟨hf,hp,hb⟩ := ih (U.erase i) ((erase_subset _ _).trans hu) hV
      (by rw [card_erase_of_mem hi]; omega)
      (fun x hx y hy => hl x (mem_of_mem_erase hx) y (mem_insert_of_mem hy))
    refine ⟨?_,?_,?_⟩
    · intro C hc
      have hm := hf (insert i C) (by rw [insert_union, ← union_insert, insert_erase hi]; exact hc)
      rw [insert_union] at hm
      rw [union_insert]
      exact F.move _ _ _ hij hjn hm
    · rw [prod_insert hj, ← mul_prod_erase U _ hi]
      exact mul_dvd_mul (hd i j hij hjn) hp
    · intro _
      have hle : budget n V ≤ budget n (U.erase i) := by
        by_cases h : (U.erase i).Nonempty
        · exact (hb h).le
        · have h0 := not_nonempty_iff_eq_empty.mp h
          have hh := card_erase_of_mem hi
          rw [h0, card_empty] at hh
          have hV0 := card_eq_zero.mp (show V.card = 0 by omega)
          rw [hV0, h0]
      unfold budget at *
      rw [sum_insert hj, ← add_sum_erase U _ hi]
      omega

theorem right_reduction (F : RightFamily n D) (d : ℕ → R)
    (hd : ∀ i j, i < j → j < n → d j ∣ d i)
    (X Z : Finset ℕ) (hx : X ∈ D) (hz : Z ⊆ range n)
    (he : Z.card ≤ X.card) (hne : Z ≠ X)
    (hl : ∀ i ∈ X \ Z, ∀ j ∈ Z \ X, i < j) :
    Z ∈ D ∧ (∏ j ∈ Z, d j) ∣ (∏ i ∈ X, d i) ∧ budget n Z < budget n X := by
  have hn : (X \ Z).Nonempty := by
    by_contra h
    exact hne (eq_of_subset_of_card_le
      (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)) he).symm
  have hc : (Z \ X).card ≤ (X \ Z).card := by
    have h₁ := card_sdiff_add_card_inter X Z
    have h₂ := card_sdiff_add_card_inter Z X
    rw [inter_comm Z] at h₂
    omega
  obtain ⟨hm,hp,hs⟩ := match_positions F d hd (X \ Z) (Z \ X)
    (sdiff_subset.trans (F.bounded X hx)) (sdiff_subset.trans hz) hc hl
  let C := X ∩ Z
  have h₁ : X \ Z ∪ C = X := sdiff_union_inter X Z
  have h₂ : Z \ X ∪ C = Z := by rw [show C = Z ∩ X from inter_comm _ _, sdiff_union_inter]
  have h₃ : Disjoint (X \ Z) C := disjoint_of_subset_right inter_subset_right sdiff_disjoint
  have h₄ : Disjoint (Z \ X) C := disjoint_of_subset_right inter_subset_left sdiff_disjoint
  refine ⟨?_,?_,?_⟩
  · have h := hm C (by rw [union_comm, h₁]; exact hx)
    rwa [union_comm, h₂] at h
  · have h := mul_dvd_mul hp (dvd_refl (∏ i ∈ C, d i))
    rwa [← prod_union h₃, ← prod_union h₄, h₁, h₂] at h
  · have h := Nat.add_lt_add_right (hs hn) (budget n C)
    unfold budget at *
    rwa [← sum_union h₃, ← sum_union h₄, h₁, h₂] at h

end TriplePrice.Bier
