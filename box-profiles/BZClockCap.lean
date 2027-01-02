import BZMean

/-! # An upper information rate bounds a single stopped interval -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

/-- v is the endpoint of a stop of length h.  The endpoint information w
lies above (1-a)v, and the upper rate r applies already at the start.
For r positive we put b=1-(1-a)/r. -/
theorem stop_length {v h w a r b : ℝ} (rate : 1-a = r*(1-b))
    (hr : 0 < r) (lo : (1-a)*v ≤ w) (hi : w ≤ r*(v-h)) : h ≤ b*v := by
  rw [rate] at lo
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem stop_price {v h w a r b : ℝ} (rate : 1-a = r*(1-b))
    (hr : 0 < r) (cap : r ≤ 1) (hb : 0 ≤ b)
    (lo : (1-a)*v ≤ w) (hi : w ≤ r*(v-h)) :
    a*h ≤ b*(v-w) := by
  have hlen := stop_length rate hr lo hi
  have step := mul_le_mul_of_nonneg_left hlen (sub_nonneg.mpr cap)
  have tip := mul_le_mul_of_nonneg_left hi hb
  have eq := congrArg (fun x : ℝ => x*h) rate
  dsimp at eq
  linarith only [step,tip,eq]

def paid (a v w : ℝ) := (v-w)/a

theorem paid_eq {a : ℝ} (ha : 0 < a) (v w : ℝ) : a * paid a v w = v-w := by
  exact mul_div_cancel₀ _ ha.ne'

theorem paid_below {a v w : ℝ} (ha : 0 < a) (lo : (1-a)*v ≤ w) :
    paid a v w ≤ v := by
  apply le_of_mul_le_mul_left _ ha
  rw [paid_eq ha]
  linarith

end BoxRank
