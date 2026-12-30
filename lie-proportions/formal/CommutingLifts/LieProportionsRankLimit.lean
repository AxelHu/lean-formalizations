module
public import CommutingLifts.LieProportionsCollisionRank
public import CommutingLifts.LieProportionsFraction

/-!
# From actual place ranks to the two normalized fractions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open Module Radius Series

variable {K : Type} [Field K] {n p : ℕ}

theorem normalized_rank (A : Type) [Fintype A] (a : Regular K n)
    (hd : 0 < Fintype.card A) (hn : n ≠ 0) :
    let d : ℝ := Fintype.card A
    n * (tensorRank A a : ℝ) / d ^ n ≤
      (labelledRank a : ℝ) / (n-1).factorial + (n : ℝ) * n.choose 2 / d := by
  let d := Fintype.card A
  have hpos : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (d : ℝ) ^ (n-1) * d = d ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  have hf : n * (n-1).factorial = n.factorial := by
    cases n with
    | zero => contradiction
    | succ k => exact (Nat.factorial_succ k).symm
  have hbound : (n : ℝ) * d.choose n * (n-1).factorial ≤ (d : ℝ) ^ n := by
    have h : n * d.choose n * (n-1).factorial ≤ d ^ n := by
      rw [mul_right_comm, hf, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast h
  have hfpos : (0:ℝ) < (n-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have ht : (tensorRank A a : ℝ) ≤
      d.choose n * (labelledRank a : ℝ) + (n.choose 2 : ℝ) * d ^ (n-1) := by
    exact_mod_cast (tensor_rank_bounds A a).2
  dsimp only
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
    (by positivity : (0:ℝ) ≤ (d:ℝ)^n)).trans ?_
  rw [mul_add, add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) hfpos]
    calc
      _ = (labelledRank a : ℝ) * (n * (d.choose n : ℝ) * (n-1).factorial) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
  · rw [div_le_div_iff₀ (by positivity) hpos]
    exact le_of_eq (by rw [mul_assoc, mul_assoc, hd1, mul_assoc])

theorem normalized_bound (a : Regular K n) (hn : n ≠ 0) (m : ℕ) :
    n * (tensorRank (Fin (m+2)) a : ℝ) / size m ^ n ≤
      (labelledRank a : ℝ) / (n-1).factorial + (n : ℝ)^3 / size m := by
  have h := normalized_rank (Fin (m+2)) a (by simp) hn
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at h
  refine h.trans (add_le_add_right ?_ _)
  have hc : n.choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h' : n * n.choose 2 ≤ n^3 := by
    rw [show n^3 = n * n^2 by ring]
    exact Nat.mul_le_mul_left n hc
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h'

theorem labelled_fraction (a : Regular K n) (hp : 2 ≤ p) (hn : n ≠ 0)
    (hl : ∀ m, kept (generator m p) n ≤ (tensorRank (Fin (m+2)) a : ℝ)) :
    1 - (labelledRank a : ℝ) / (n-1).factorial ≤ 560 * (n * ((100:ℝ)/101)^n) := by
  apply Series.multilinear hp hn
  intro m
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hl m) (Nat.cast_nonneg _))
    (by have hd := two_le m; positivity)) (normalized_bound a hn m)

end Place

end LieProportions

end
end CommutingLifts
