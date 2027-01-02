import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
namespace FiniteWhitney

/-- The list of distances is in nondecreasing order, starting at 1
and padded with ones. P i is its product after the first i deletions. -/
structure DistanceTail (d P : ℕ → ℝ) : Prop where
  sorted : Monotone d
  nonneg : ∀ i, 0 ≤ d i
  small : ∀ i, d i ≤ 1
  price_nonneg : ∀ i, 0 ≤ P i
  price_small : ∀ i, P i ≤ 1
  split : ∀ i, P i = d (i+1) * P (i+1)

namespace DistanceTail

/-- The hypotheses hold for actual finite products with zero
distances and any number of ties. -/
theorem of_sorted {d : ℕ → ℝ} (hm : Monotone d) (h₀ : ∀ i, 0 ≤ d i)
    (h₁ : ∀ i, d i ≤ 1) {s : ℕ} (hp : ∀ i, s < i → d i = 1) :
    DistanceTail d (fun i => ∏ k ∈ Ioc i s, d k) := by
  refine ⟨hm,h₀,h₁, fun i => prod_nonneg fun j _ => h₀ j,
    fun i => prod_le_one (fun j _ => h₀ j) (fun j _ => h₁ j), ?_⟩
  intro i
  by_cases hi : i < s
  · have he : Ioc i s = insert (i+1) (Ioc (i+1) s) := by
      ext j
      simp only [mem_Ioc, mem_insert]
      omega
    rw [he, prod_insert (by simp)]
  · rw [hp _ (by omega), Ioc_eq_empty_of_le (by omega : s ≤ i),
      Ioc_eq_empty_of_le (by omega : s ≤ i+1), one_mul]

variable {d P : ℕ → ℝ} (h : DistanceTail d P)

include h

theorem price_mono : Monotone P := by
  apply monotone_nat_of_le_succ
  intro i
  rw [h.split i]
  exact mul_le_of_le_one_left (h.price_nonneg _) (h.small _)

theorem upper_block (i k : ℕ) :
    P i ≤ d (i+k+1)^k * P (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rw [h.split (i+k), pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (h.nonneg _) (h.sorted (by omega)) _) (h.sorted (by omega))
        (h.nonneg _) (pow_nonneg (h.nonneg _) _)) (h.price_nonneg _)

theorem lower_block {u : ℝ} (hu : 0 ≤ u) {i k : ℕ} (hd : u ≤ d (i+1)) :
    u^k * P (i+k) ≤ P i := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ?_ ih
    rw [h.split (i+k), pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hd.trans (h.sorted (by omega))) (h.price_nonneg _))
      (pow_nonneg hu _)

/-- An index j followed by a distance at least u retains a controlled
fraction of the product with n deletions, also when j is larger than n. -/
theorem retained {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) {j : ℕ}
    (hd : u ≤ d (j+1)) : u^n * P n ≤ P j := by
  by_cases hn : j ≤ n
  · have hl := h.lower_block (k := n-j) hu hd
    rw [Nat.add_sub_of_le hn] at hl
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hu hu' (Nat.sub_le _ _)) (h.price_nonneg _)) hl
  exact (mul_le_of_le_one_left (h.price_nonneg n)
    (pow_le_one₀ hu hu')).trans (h.price_mono (by omega))

theorem terminal {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n)
    (hp : u^n ≤ P n) : u ≤ d (2*n+1) := by
  apply (pow_le_pow_iff_left₀ hu (h.nonneg _) hn.ne').mp
  rw [two_mul]
  exact hp.trans ((h.upper_block n n).trans (mul_le_of_le_one_right
    (pow_nonneg (h.nonneg _) _) (h.price_small _)))

end DistanceTail

end FiniteWhitney
