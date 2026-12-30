module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The normalized Hilbert series of the derived free Lie generators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Radius

/-- The same radius works for every alphabet and characteristic. -/
def R : ℝ := 101 / 100

def size (m : ℕ) : ℝ := (m : ℝ) + 2

def point (m : ℕ) : ℝ := R / size m

theorem two_le (m : ℕ) : 2 ≤ size m := by
  unfold size
  simp

theorem positive (m : ℕ) : 0 < point m := by
  unfold point size R
  positivity

theorem small (m : ℕ) : point m ≤ 101 / 200 := by
  have h := two_le m
  unfold point R
  rw [div_le_iff₀ (by linarith : 0 < size m)]
  linarith

theorem bernoulli (m : ℕ) :
    (99 / 200 : ℝ) ^ 2 ≤ (1 - point m) ^ (m + 2) := by
  have h := small m
  have h' := two_le m
  have hpos : 0 < size m := by linarith
  have hpow := one_add_mul_self_le_rpow_one_add
    (by linarith : -1 ≤ -point m) (by linarith : 1 ≤ size m / 2)
  have he : 1 + size m / 2 * -point m = 99 / 200 := by
    unfold point R
    field_simp
    ring
  rw [he, ← sub_eq_add_neg] at hpow
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 99 / 200) hpow 2
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ 1 - point m),
    show size m / 2 * ((2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) by
      unfold size
      push_cast
      ring,
    Real.rpow_natCast] at hs
  exact hs

def sym (m k : ℕ) : ℝ := ((k + (m + 1)).choose k : ℝ)

/-- Index k encodes total degree k+1. -/
def block (m k : ℕ) : ℝ :=
  (size m * sym m k - sym m (k+1)) * point m ^ (k+1)

theorem sym_zero (m : ℕ) : sym m 0 = 1 := by simp [sym]

theorem sym_next (m k : ℕ) :
    sym m (k + 1) * (k + 1 : ℝ) = (size m + k) * sym m k := by
  have h := (Nat.add_one_mul_choose_eq (k + (m+1)) k).symm
  rw [show k + (m+1) + 1 = k + 1 + (m+1) by omega] at h
  unfold sym size
  rw [show (m:ℝ) + 2 + k = ((k + 1 + (m+1) : ℕ) : ℝ) by push_cast; ring]
  exact_mod_cast h

theorem block_nn (m k : ℕ) : 0 ≤ block m k := by
  apply mul_nonneg _ (pow_nonneg (positive m).le _)
  have h := sym_next m k
  have h₀ : 0 ≤ sym m k := by unfold sym; positivity
  have h₁ : 0 ≤ (size m - 1) * k * sym m k := by
    have hm := two_le m
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) h₀
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (k:ℝ) + 1)
  nlinarith only [h, h₁]

theorem sym_series (m : ℕ) :
    HasSum (fun k => sym m k * point m ^ k) (1 / (1 - point m) ^ (m+2)) := by
  have h : ‖point m‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (positive m)]
    linarith [small m]
  simpa only [sym, Nat.choose_symm_add (a := _) (b := m+1)] using
    hasSum_choose_mul_geometric_of_norm_lt_one (m+1) h

theorem block_series (m : ℕ) :
    HasSum (block m) (1 + (R - 1) / (1 - point m) ^ (m+2)) := by
  have s := sym_series m
  have t : HasSum (fun k => sym m (k+1) * point m ^ (k+1))
      (1 / (1 - point m) ^ (m+2) - 1) := by
    apply (hasSum_nat_add_iff (f := fun k => sym m k * point m ^ k) 1).mpr
    simpa [sym_zero] using s
  have hp : size m * point m = R := mul_div_cancel₀ _ (by linarith [two_le m] : size m ≠ 0)
  convert (s.mul_left (size m * point m)).sub t using 1
  · ext k
    simp only [block, pow_succ]
    ring
  · rw [hp]
    ring

theorem block_bound (m : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, block m k ≤ 25 / 24 := by
  have h := block_series m
  refine (h.summable.sum_le_tsum s (fun i _ => block_nn m i)).trans ?_
  rw [h.tsum_eq]
  have hm := bernoulli m
  have hd : 0 < (1 - point m) ^ (m+2) := by linarith
  have : (R - 1) / (1 - point m) ^ (m+2) ≤ 1 / 24 := by
    rw [div_le_iff₀ hd]
    unfold R
    linarith
  linarith

theorem block_zero (m : ℕ) : block m 0 = 0 := by
  have h := sym_next m 0
  simp [sym_zero] at h
  simp [block, sym_zero, h]

theorem small_blocks (m : ℕ) :
    block m 1 = R ^ 2 * (size m - 1) / (2 * size m) ∧
    block m 2 = R ^ 3 * (size m ^ 2 - 1) / (3 * size m ^ 2) := by
  have hd := two_le m
  have hn : size m ≠ 0 := by linarith
  have h₁ := sym_next m 0
  simp only [Nat.cast_zero, zero_add, add_zero, mul_one, sym_zero] at h₁
  have h₂ := sym_next m 1
  have h₃ := sym_next m 2
  norm_num [h₁] at h₂ h₃
  constructor
  · unfold block point
    norm_num [h₁]
    field_simp
    linear_combination -(R ^ 2) * h₂
  · unfold block point
    norm_num
    field_simp
    linear_combination (R ^ 3 * (size m - 1)) * h₂ - (R ^ 3) * h₃

theorem distinguished (m p : ℕ) (hp : 2 ≤ p) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ ¬p ∣ k+1 ∧ 1/4 ≤ block m k ∧ block m k ≤ 3/5 := by
  have hd := two_le m
  have pos : 0 < size m := by linarith
  by_cases h : p = 2
  · subst p
    refine ⟨2, by decide, by decide, by decide, ?_, ?_⟩
    · rw [(small_blocks m).2, le_div_iff₀ (by positivity)]
      unfold R
      nlinarith
    · rw [(small_blocks m).2, div_le_iff₀ (by positivity)]
      unfold R
      nlinarith
  · have h' : 2 < p := by omega
    refine ⟨1, by decide, by decide, Nat.not_dvd_of_pos_of_lt (by decide) h', ?_, ?_⟩
    · rw [(small_blocks m).1, le_div_iff₀ (by positivity)]
      unfold R
      linarith
    · rw [(small_blocks m).1, div_le_iff₀ (by positivity)]
      unfold R
      linarith

end Radius

end LieProportions

end
end CommutingLifts
