import FiniteJump

/-! Independent-copy proof of the moment bound. Only the second
moment, not a fourth moment, enters the resulting inequality. -/

noncomputable section
namespace FlagRecovery.Hinge

def excess (h x : ℝ) := max (sq x - h) 0

theorem mixed {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    cut h (sq x) * excess h y + excess h x * cut h (sq y)
      ≤ h * (sq x - (2*x)*id y + sq y) := by
  simp only [cut,sq,excess,id]
  have pos := mul_nonneg hh.le (sq_nonneg (x-y))
  rcases le_total h (x^2) with a | a <;> rcases le_total h (y^2) with b | b
  · rw [max_eq_right (sub_nonpos.mpr a),max_eq_right (sub_nonpos.mpr b)]
    linarith only [pos]
  · rw [max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr a),
        max_eq_left (sub_nonneg.mpr b)]
    linarith only [sq_nonneg (h-x*y)]
  · rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr a),
        max_eq_left (sub_nonneg.mpr b)]
    linarith only [sq_nonneg (h-x*y)]
  · rw [max_eq_right (sub_nonpos.mpr a),max_eq_right (sub_nonpos.mpr b)]
    linarith only [pos]

namespace Law
variable {S : Finset ℝ} {p : ℝ → ℝ} (law : Law S p) {h : ℝ}
include law

theorem difference (h : ℝ) :
    avg S p (excess h) = payoff S p (cut h) - (h - avg S p sq) := by
  have e : excess h = fun y => cut h (sq y) - (h - sq y) := by
    funext y
    unfold excess cut
    rcases le_total h (sq y) with a|a
    · rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr a)]; ring
    rw [max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr a)]; ring
  rw [e,avg_sub,avg_sub,law.const]
  rfl

theorem inner (hh : 0 < h) (x : ℝ) :
    cut h (sq x) * avg S p (excess h) + excess h x * payoff S p (cut h)
      ≤ h * (sq x - 2*(id x * avg S p id) + avg S p sq) := by
  have d := law.mono
    (f := fun y => cut h (sq x)*excess h y + excess h x*cut h (sq y))
    (g := fun y => h*(sq x-2*x*id y+sq y)) (fun y _ => mixed hh x y)
  rw [avg_add, avg_mul, avg_mul, avg_mul, avg_add, avg_sub, law.const, avg_mul] at d
  unfold payoff
  simpa only [id, mul_assoc] using d

theorem product (hh : 0 < h) :
    payoff S p (cut h) * avg S p (excess h) ≤ h * spread S p := by
  have d := law.mono
    (f := fun x => cut h (sq x)*avg S p (excess h) + excess h x*payoff S p (cut h))
    (g := fun x => h*(sq x-2*(id x*avg S p id)+avg S p sq))
    (fun x _ => law.inner hh x)
  rw [avg_add, avg_scale, avg_scale, avg_mul, avg_add, avg_sub, avg_mul, avg_scale,
    law.const] at d
  unfold spread
  unfold payoff at d ⊢
  linarith only [d]

theorem hinge (hh : 0 < h) :
    payoff S p (cut h) ≤ value h (spread S p) ((avg S p id)^2) := by
  apply upper hh law.spread_nonneg
  have e : h-(avg S p id)^2 - spread S p = h - avg S p sq := by
    unfold spread; ring
  rw [e, ← law.difference]
  exact law.product hh

end Law
end FlagRecovery.Hinge
