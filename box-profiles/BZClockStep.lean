import BZClockCap

/-! # The two time constraints and their converse -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

def limitLength (a b u v : ℝ) := min (a*(v-u)) (b*v)

def advance (r x u v h : ℝ) := min (r*(v-h)) (x+v-h-u)

/-- Moving the deadlines to spent information divided by a can only
advance them.  No iteration or maximizing partition is needed. -/
theorem reprice {v u h w x a r b : ℝ}
    (rate : 1-a = r*(1-b)) (ha : 0 < a) (hr : 0 < r) (cap : r ≤ 1)
    (hb : 0 ≤ b) (hh : 0 < h) (lo : (1-a)*v ≤ w) (hi : w ≤ r*(v-h))
    (step : w ≤ x+v-h-u) :
    paid a v w ≤ v ∧ paid a u x < paid a v w ∧
    h ≤ limitLength a b (paid a u x) (paid a v w) := by
  have ht : h ≤ a * (paid a v w - paid a u x) := by
    rw [mul_sub,paid_eq ha,paid_eq ha]
    linarith
  have hp : h ≤ b * paid a v w := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_left_comm a b,paid_eq ha]
    exact stop_price rate hr cap hb lo hi
  refine ⟨paid_below ha lo,?_,le_min ht hp⟩
  by_contra! hn
  have h' := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hn)
  linarith

theorem feasible_step {v u h x a r b : ℝ} (rate : 1-a = r*(1-b))
    (hr : 0 ≤ r) (hx : (1-a)*u ≤ x) (hh : h ≤ limitLength a b u v) :
    (1-a)*v ≤ advance r x u v h := by
  obtain ⟨l,rh⟩ := le_min_iff.mp hh
  apply le_min
  · rw [rate]
    linarith [mul_le_mul_of_nonneg_left rh hr]
  linarith

theorem interval_starts_late {a b u v h : ℝ} (ha : a ≤ 1) (hu : u ≤ v)
    (hh : h ≤ limitLength a b u v) : u ≤ v-h := by
  have ht := (le_min_iff.mp hh).1
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu)]

end BoxRank
