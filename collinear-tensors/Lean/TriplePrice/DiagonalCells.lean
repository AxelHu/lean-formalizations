module
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Diagonal compression in a finite square

Start with rows J of {0,...,n}^2 and retain their diagonal counts.
Within each diagonal move the selected cells to the smallest possible
first coordinates. The result is decreasing in the first coordinate
and increasing in the second. This is independent of any field or prime.
-/

@[expose] public section
namespace TriplePrice.Square

open Finset
open scoped Classical

def levels (n : ℕ) (J : Finset ℕ) (d : ℕ) : Finset ℕ :=
  J.filter fun i => i ≤ d ∧ d ≤ i + n

def chosen (n : ℕ) (J : Finset ℕ) (x y : ℕ) : Prop :=
  min x (n-y) < (levels n J (x+y)).card

theorem count_step (n : ℕ) (J : Finset ℕ) (d : ℕ) :
    let a := (levels n J d).card
    let b := (levels n J (d+1)).card
    (d < n → a ≤ b) ∧ (n ≤ d → (∀ j ∈ J, j ≤ n) → b ≤ a) ∧
      a ≤ b + 1 ∧ b ≤ a + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply card_le_card
    intro i hi
    obtain ⟨hij,hl,hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hij,by omega,by omega⟩
  · intro h hj
    apply card_le_card
    intro i hi
    obtain ⟨hij,hl,hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hij,(hj i hij).trans h,by omega⟩
  · apply le_trans _ (card_insert_le (d-n) (levels n J (d+1)))
    apply card_le_card
    intro i hi
    obtain ⟨hij,hl,hr⟩ := mem_filter.mp hi
    by_cases he : i = d-n
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hij,by omega,by omega⟩))
  · apply le_trans _ (card_insert_le (d+1) (levels n J d))
    apply card_le_card
    intro i hi
    obtain ⟨hij,hl,hr⟩ := mem_filter.mp hi
    by_cases he : i = d+1
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hij,by omega,by omega⟩))

variable {n : ℕ} {J : Finset ℕ}

theorem chosen_left (hj : ∀ j ∈ J, j ≤ n) (y : ℕ) {i j : ℕ} (h : i ≤ j) :
    chosen n J j y → chosen n J i y := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j _ ih =>
    intro hx
    apply ih
    unfold chosen at *
    rw [Nat.add_right_comm j 1 y] at hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := count_step n J (j+y)
    by_cases hd : n ≤ j+y
    · have := h₂ hd hj
      omega
    · omega

theorem chosen_right (x : ℕ) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    chosen n J x i → chosen n J x j := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j _ ih =>
    intro hx
    have he := ih (by omega) hx
    unfold chosen at *
    rw [← Nat.add_assoc]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := count_step n J (x+j)
    by_cases hd : x+j < n
    · have := h₁ hd
      omega
    · omega

noncomputable def cells (n : ℕ) (J : Finset ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun z => chosen n J z.1 z.2

theorem count_bound (hj : ∀ j ∈ J, j ≤ n) (d : ℕ) :
    (levels n J d).card ≤ min d n + 1 - (d-n) := by
  rw [← Nat.card_Ico]
  apply card_le_card
  intro i hi
  obtain ⟨hi,hl,hr⟩ := mem_filter.mp hi
  have := hj i hi
  exact mem_Ico.mpr ⟨by omega,by omega⟩

theorem diagonal_card (hj : ∀ j ∈ J, j ≤ n) (d : ℕ) :
    ((cells n J).filter fun z => z.1+z.2=d).card = (levels n J d).card := by
  let c := (levels n J d).card
  change _ = c
  rw [← card_range c]
  have hb : c ≤ min d n + 1 - (d-n) := count_bound hj d
  apply Finset.card_bij (fun z _ => z.1 - (d-n))
  · rintro ⟨x,y⟩ hz
    simp only [cells, mem_filter, mem_product, mem_range] at hz
    unfold chosen at hz
    rcases hz with ⟨⟨⟨hx,hy⟩, hc⟩,hxy⟩
    rw [hxy] at hc
    change min x (n-y) < c at hc
    exact mem_range.mpr (by omega)
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    simp only [cells, mem_filter, mem_product, mem_range] at h h'
    change x - (d-n) = x' - (d-n) at he
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro j hj'
    have hjc := mem_range.mp hj'
    refine ⟨(d-n+j,d-(d-n+j)), ?_, ?_⟩
    · simp only [cells, mem_filter, mem_product, mem_range]
      unfold chosen
      have h : d-n+j+(d-(d-n+j)) = d := by omega
      rw [h]
      change ((_ ∧ _) ∧ _ < c) ∧ d = d
      omega
    · dsimp
      omega

theorem rows_card (n : ℕ) (J : Finset ℕ) (d : ℕ) :
    ((J ×ˢ range (n+1)).filter fun z => z.1+z.2=d).card =
      (levels n J d).card := by
  apply Finset.card_bij (fun z _ => z.1)
  · rintro ⟨x,y⟩ hz
    simp only [mem_filter, mem_product, mem_range] at hz
    exact mem_filter.mpr ⟨hz.1.1, by dsimp; omega, by dsimp; omega⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    simp only [mem_filter, mem_product, mem_range] at h h'
    change x = x' at he
    exact Prod.ext he (by dsimp; omega)
  · intro j hj'
    obtain ⟨h,hl,hr⟩ := mem_filter.mp hj'
    exact ⟨(j,d-j), mem_filter.mpr ⟨mem_product.mpr ⟨h,mem_range.mpr (by omega)⟩,
      by dsimp; omega⟩, rfl⟩

/-- Compression preserves the sum of any function of the total degree. -/
theorem sum_levels {M : Type*} [AddCommMonoid M] (hj : ∀ j ∈ J, j ≤ n) (f : ℕ → M) :
    (∑ z ∈ cells n J, f (z.1+z.2)) = ∑ z ∈ J ×ˢ range (n+1), f (z.1+z.2) := by
  let deg := fun z : ℕ × ℕ => z.1 + z.2
  have h1 (z) (hz : z ∈ cells n J) : deg z ∈ range (2*n+1) := by
    obtain ⟨⟨hl,hr⟩,_⟩ := (by simpa only [cells, mem_filter, mem_product, mem_range] using hz :
      (z.1 < n+1 ∧ z.2 < n+1) ∧ chosen n J z.1 z.2)
    exact mem_range.mpr (by unfold deg; omega)
  have h2 (z) (hz : z ∈ J ×ˢ range (n+1)) : deg z ∈ range (2*n+1) := by
    have hl := hj _ (mem_product.mp hz).1
    have hr := mem_range.mp (mem_product.mp hz).2
    exact mem_range.mpr (by unfold deg; omega)
  rw [← sum_fiberwise_of_maps_to' h1 f, ← sum_fiberwise_of_maps_to' h2 f]
  apply sum_congr rfl
  intro d _
  unfold deg
  rw [sum_const, sum_const, diagonal_card hj, rows_card n J]

end TriplePrice.Square
