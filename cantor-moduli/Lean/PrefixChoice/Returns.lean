module
public import PrefixChoice.Flights

/-!
# Allocation bounds at the two ends of a time window

Both inequalities apply to arbitrary consistent integer allocations
and the same coefficients apply for every integer starting supply.
-/

@[expose] public section
namespace CantorModuli.Swing

def above (Z z : ℚ) : ℚ := max (z-Z) 0

variable {p : List Rule} {h a D Z u : ℚ} {k x : ℕ}

theorem Blocks.concentrate (plan : Blocks D h p a k) (hh : 0 < h)
    (ha : 0 < a) (hd : (k+1:ℚ)*h ≤ D) (hz : Z ≤ k*h)
    (pay : Attains (fun y => above Z (finish p a*y)) p x u) :
    a*x ≤ 8^k*u := by
  have up := plan.up hh ha le_rfl (by simpa using hd) x (t := 0)
  rw [show ramp 1 0 (a*x) = a*x by
    simp [ramp,max_eq_left (mul_nonneg ha.le (Nat.cast_nonneg x))]] at up
  apply up.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by decide : (0:ℚ) ≤ 8) _)
  have cmp : ∀ z, ramp 1 (0-k*h) z ≤ ramp 1 (-Z) z := by
    intro z
    apply max_le_max _ le_rfl
    linarith only [hz]
  refine (run_mono p a x cmp).trans ?_
  apply ramp_le
  have e : (fun y : ℕ => ramp 1 (-Z) (finish p a*y)) =
      (fun y : ℕ => above Z (finish p a*y)) := by
    funext y
    rw [ramp,above,one_mul,sub_eq_add_neg,add_comm]
  rw [e]
  exact pay

theorem Blocks.shortage (plan : Blocks D h p a (k+1)) (hh : 0 < h)
    (ha : 0 < a) (hd : (k+2:ℚ)*h ≤ D)
    (pay : Attains occupied p x u) :
    ((k:ℚ)+2)*h - a*x ≤ 8^(k+1)*h*(1-u) := by
  have d := plan.down hh ha hd x
  rw [run_mul,run_dead p ha] at d
  have hu := pay.le_best occupied_concave
  have hp := mul_nonneg (pow_nonneg (by decide : (0:ℚ) ≤ 8) (k+1)) hh.le
  have dd := (le_max_left _ (0:ℚ)).trans d
  linarith only [dd,mul_le_mul_of_nonneg_left hu hp]

theorem Blocks.return_bound (plan : Blocks D h p a (k+1)) (hh : 0 < h)
    (ha : 0 < a) (hd : (k+2:ℚ)*h ≤ D)
    (hz : 1 ≤ Z*((k:ℚ)+2)*h) (pay : Attains occupied p x u) :
    1-Z*(a*x) ≤ 8^(k+1)*(1-u) := by
  have pos : 0 < ((k:ℚ)+2)*h :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by decide)) hh
  have d := plan.shortage hh ha hd pay
  have pu := (pay.le_best occupied_concave).trans (best_le_one _ _)
  have nn := mul_nonneg (pow_nonneg (by decide : (0:ℚ) ≤ 8) (k+1))
    (sub_nonneg.mpr pu)
  apply le_of_mul_le_mul_left _ pos
  have nb := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℚ) k) hh.le) nn
  linarith only [d,mul_le_mul_of_nonneg_right hz
    (mul_nonneg ha.le (Nat.cast_nonneg x)),nb,mul_nonneg hh.le nn]

end CantorModuli.Swing
