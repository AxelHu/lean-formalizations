import CellAverage

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Resolution
open Real

def rate (C β τ : ℝ) := (τ / (C + β)) * β

def factor (C β H : ℝ) (l₀ : ℕ) :=
  C * exp β + C * H * exp (C*l₀)

theorem positive {C β H τ : ℝ}
    (hc : 0 < C) (hb : 0 < β) (ht : 0 < τ) (hh : 0 < H) (l₀ : ℕ) :
    0 < rate C β τ ∧ 0 < factor C β H l₀ := by
  unfold rate factor
  constructor <;> positivity

theorem choose {C β H τ : ℝ}
    (hc : 0 < C) (hb : 0 < β) (ht : 0 < τ) (hh : 0 < H) (l₀ m : ℕ) :
    ∃ l : ℕ, l₀ ≤ l ∧
      C * exp (-(l*β)) + (C * exp (C*l)) * (H * exp (-(m*τ))) ≤
      factor C β H l₀ * exp (-(m*rate C β τ)) := by
  let t := τ / (C + β)
  have hp : 0 < t := by unfold t; positivity
  have hid : t * (C + β) = τ := div_mul_cancel₀ _ (by positivity)
  let k := ⌊(m:ℝ)*t⌋₊
  have hk : (k:ℝ) ≤ m*t := Nat.floor_le (by positivity)
  have hk' : m*t < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨l₀+k, Nat.le_add_right _ _, ?_⟩
  have h₁ : -(((l₀+k:ℕ):ℝ)*β) ≤ β + -(m*rate C β τ) := by
    rw [Nat.cast_add]
    change _ ≤ β + -(m*(t*β))
    linarith [mul_lt_mul_of_pos_right hk' hb, show 0 ≤ (l₀:ℝ)*β by positivity]
  have h₂ : C*((l₀+k:ℕ):ℝ) + -(m*τ) ≤ C*l₀ + -(m*rate C β τ) := by
    rw [Nat.cast_add]
    change _ ≤ C*l₀ + -(m*(t*β))
    linarith [mul_le_mul_of_nonneg_left hk hc.le, congrArg (fun x : ℝ => m*x) hid]
  unfold factor
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) hc.le
  · have hs := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) (mul_pos hc hh).le
    rw [exp_add,exp_add] at hs
    linarith

end Resolution

end FlagRecovery.Density
