import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
namespace ThinSums

/-- On row i the previous parameter increments enter through a Hölder
    estimate. The scale s contains the image diameter and the Taylor error. -/
def RowBound {ι : Type*} (r : ι → ℕ) (d : ι → ℝ) (β C s : ℝ) : Prop :=
  ∀ i t, 0 ≤ t → (∀ j, r j < r i → d j ≤ t) → d i ≤ C * (s + t ^ β)

def rowCost (β C : ℝ) : ℕ → ℝ
  | 0 => C
  | n + 1 => C * (1 + rowCost β C n ^ β)

variable {β C s : ℝ}

lemma rowCost_pos (hc : 0 < C) (β : ℝ) (n : ℕ) :
    0 < rowCost β C n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [rowCost]
    exact mul_pos hc (by have := Real.rpow_pos_of_pos ih β; linarith)

lemma scale_power (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hb : 0 < β) (hb' : β ≤ 1) (n : ℕ) : s ≤ s ^ (β ^ n) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    exact Real.rpow_nonneg le_rfl _
  · simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge h hs' (pow_le_one₀ hb.le hb' (n := n)))

/-- The largest row rank is q-1 for q blocks. The estimate is uniform
    over the choice of triangular order. -/
theorem RowBound.propagate {ι : Type*} {r : ι → ℕ} {d : ι → ℝ}
    (h : RowBound r d β C s) (hb : 0 < β) (hb' : β ≤ 1)
    (hc : 0 < C) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (n : ℕ) (i : ι) (hi : r i ≤ n) :
    d i ≤ rowCost β C n * s ^ (β ^ n) := by
  induction n generalizing i with
  | zero =>
    have h0 := h i 0 le_rfl (by intro j hj; omega)
    simpa [Real.zero_rpow hb.ne', rowCost] using h0
  | succ n ih =>
    have hm := rowCost_pos hc β n
    have hp := Real.rpow_nonneg hs (β ^ n)
    have hu := h i _ (mul_nonneg hm.le hp) (fun j hj => ih j (by omega))
    rw [Real.mul_rpow hm.le hp, ← Real.rpow_mul hs, ← pow_succ] at hu
    rw [rowCost]
    calc
      _ ≤ _ := hu
      _ ≤ C * (s ^ (β ^ (n+1)) + rowCost β C n ^ β * s ^ (β ^ (n+1))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (scale_power hs hs' hb hb' (n+1)) _) hc.le
      _ = _ := by ring

end ThinSums
