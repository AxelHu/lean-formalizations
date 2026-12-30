module
public import CommutingLifts.LieProportionsDyadic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# The weighted recurrence at the extreme weights
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Near

/-- A finite total-degree truncation of a fixed tail. -/
def total (ρ : ℝ) (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, ρ ^ i * g i

theorem total_nonneg {ρ : ℝ} {N : ℕ} {g : ℕ → ℝ}
    (hρ : 0 ≤ ρ) (hg : ∀ i, 0 ≤ g i) : 0 ≤ total ρ N g :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg hρ _) (hg i)

/-- The gap estimate after exchanging the two finite sums. -/
theorem v_bound {ρ : ℝ} {p d : ℕ} (hp : 2 ≤ p) (h₀ : 0 ≤ ρ)
    (h₁ : ρ ≤ 1) (hd : ρ ^ (2^d : ℕ) ≤ 1/2) (M N : ℕ)
    {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ a ∈ range M, ρ ^ (p^a) * (∑ j ∈ range N with j < p^a, g j) ≤
      (d+1) * total ρ N g := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, total, mul_sum]
  apply sum_le_sum
  intro j _
  calc
    _ = (∑ a ∈ range M with j < p^a, ρ^(p^a-j)) * (ρ^j * g j) := by
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split
      · next h => rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h.le]
      · rfl
    _ ≤ _ :=  mul_le_mul_of_nonneg_right (sparse_sum hp h₀ h₁ hd M j)
        (mul_nonneg (pow_nonneg h₀ _) (hg j))

theorem catalan_weight (n : ℕ) (B : ℝ) :
    (catalan (n+1) : ℝ) * B^(n+1) =
      ∑ i : Fin (n+1), B * ((catalan i : ℝ) * B^i.val) *
        ((catalan (n-i.val) : ℝ) * B^(n-i.val)) := by
  rw [catalan_succ, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, pow_succ]
  conv_lhs =>
    rhs
    lhs
    rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt), pow_add]
  ring

theorem catalan_majorant {B : ℝ} (hB : 0 ≤ B) (s : ℕ → ℝ)
    (hs : ∀ i, 0 ≤ s i) (h : s 0 ≤ 1)
    (hstep : ∀ n, s (n+1) ≤ ∑ i : Fin (n+1), B * s i * s (n-i.val)) (n : ℕ) :
    s n ≤ (4 * B)^n := by
  have hcat (k : ℕ) : s k ≤ (catalan k : ℝ) * B^k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simpa using h
      | succ k =>
        rw [catalan_weight]
        refine (hstep k).trans (sum_le_sum fun i _ => ?_)
        have hi := i.isLt
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ih _ hi) hB)
          (ih (k-i.val) (by omega)) (hs _) (by positivity)
  rw [mul_pow]
  refine (hcat n).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB _))
  have hh : catalan n ≤ 4^n := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)
  exact_mod_cast hh

end Near

end LieProportions

end
end CommutingLifts
