import FlatIncidence.FiniteReading

/-! Transferring spelling likelihood estimates to the realized projected maps. -/

noncomputable section

namespace CommonInput

namespace Information

open Finset FlatIncidence.Bin

variable {A B : Type*} [Fintype A] [DecidableEq B]

theorem regroup (w : A → ℝ) (f : A → B) (s : Finset B) :
    ∑ a ∈ univ with f a ∈ s, w a = ∑ b ∈ s, mass w f b := by
  rw [← sum_fiberwise_of_maps_to (fun a
    (ha : a ∈ univ.filter fun a => f a ∈ s) => (mem_filter.mp ha).2)]
  apply sum_congr rfl
  intro b hb
  rw [as_sum, ← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨by rw [h]; exact hb, h⟩⟩

theorem fiber_tail (p q : A → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hn : ∑ x, p x = 1) (f : A → B) {L : ℝ} (s : Finset B)
    (tail : ∀ b ∈ s, L * mass q f b ≤ mass p f b) :
    L * ∑ x ∈ univ with f x ∈ s, q x ≤ 1 := by
  rw [regroup, mul_sum, ← hn]
  exact (sum_le_sum tail).trans ((regroup p f s).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hp x)))

variable [Fintype B]

/-- A coarse letter ratio cannot be much larger than the true spelling
ratio on a set of substantial conditional mass. -/
theorem coarse_high (p q : A → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hn : ∑ x, p x = 1) (f : A → B) {R : ℝ} (hR : 0 < R) :
    ∑ a ∈ univ with p a ≤ R * q a ∧ R^2 * mass q f (f a) ≤ mass p f (f a), p a
      ≤ 1 / R := by
  let s := univ.filter fun b => R^2 * mass q f b ≤ mass p f b
  have tail := fiber_tail p q hp hn f (L := R^2) s (fun _ hb => (mem_filter.mp hb).2)
  rw [le_div_iff₀ hR, mul_comm, mul_sum]
  apply le_trans _ tail
  rw [mul_sum]
  let t := univ.filter fun a => p a ≤ R * q a ∧ R^2 * mass q f (f a) ≤ mass p f (f a)
  apply le_trans (b := ∑ a ∈ t, R^2 * q a)
  · refine sum_le_sum fun a ha => ?_
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp ha).2.1 hR.le
  · apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.2⟩⟩
    · exact fun a _ _ => mul_nonneg (sq_nonneg _) (hq a)

theorem coarse_low (p q : A → ℝ) (hq : ∀ x, 0 ≤ q x) (hn : ∑ x, q x = 1)
    (f : A → B) {R : ℝ} (hR : 0 < R) :
    ∑ a ∈ univ with R * mass p f (f a) ≤ mass q f (f a), p a ≤ 1 / R := by
  let s := univ.filter fun b => R * mass p f b ≤ mass q f b
  have tail := fiber_tail q p hq hn f (L := R) s (fun _ hb => (mem_filter.mp hb).2)
  rw [le_div_iff₀ hR, mul_comm]
  simpa only [s, mem_filter, mem_univ, true_and] using tail

end Information

end CommonInput
