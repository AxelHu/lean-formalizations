import JetHull

/-! At scale n after a successful directional test the main term is
(3/5)^n times the first-coordinate increment. Both the error from the
other coordinates and the derivative variation are relatively small. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

theorem shrink_sub (n : ℕ) (y x : Point) :
    shrink n y - shrink n x = shrink n (y-x) := by
  ext i
  fin_cases i <;> simp [shrink] <;> ring

theorem residual (n : ℕ) {x y : Point} (f : Forward x y) :
    ‖shrink n (y-x) - scale n x y • ex‖ ≤ (1/2:ℝ)^n * (10*(y 0-x 0)) := by
  have p := sub_pos.mpr f.1
  have small : (45/101:ℝ)^n ≤ (1/2:ℝ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply coord3 _ _ (by positivity)
  · change |scale n x y-scale n x y*1| ≤ _
    rw [mul_one,sub_self,abs_zero]
    positivity
  · change |(1/2:ℝ)^n * (y 1-x 1) - scale n x y * 0| ≤ _
    rw [mul_zero,sub_zero,abs_mul,abs_of_pos (show (0:ℝ) < (1/2)^n by positivity)]
    exact mul_le_mul_of_nonneg_left f.2.1 (by positivity)
  change |(45/101:ℝ)^n * (y 2-x 2) - scale n x y * 0| ≤ _
  rw [mul_zero,sub_zero,abs_mul,abs_of_pos (show (0:ℝ) < (45/101)^n by positivity)]
  exact mul_le_mul small f.2.2 (abs_nonneg _) (by positivity)

theorem chord (w : Path) (n : ℕ) {x y : Point} (f : Forward x y) :
    ‖word w (shrink n y) - word w (shrink n x)‖ ≤ (3/5:ℝ)^n * (10*(y 0-x 0)) := by
  have z : word w (shrink n y) - word w (shrink n x) =
      partLin w (shrink n (y-x)) := by
    rw [← shrink_sub,map_sub,partLin_apply,partLin_apply,sub_sub_sub_cancel_right]
  rw [z,partLin_apply]
  refine (shifted w _ n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← dist_eq_norm,dist_comm]
  exact cone_dist f

theorem chord_error (w : Path) (n : ℕ) {x y : Point} (f : Forward x y) :
    ‖word w (shrink n y)-word w (shrink n x)-scale n x y • partLin w ex‖ ≤
      (1/2:ℝ)^n * (10*(y 0-x 0)) := by
  have z : word w (shrink n y)-word w (shrink n x)-scale n x y • partLin w ex =
      partLin w (shrink n (y-x)-scale n x y • ex) := by
    rw [← shrink_sub,map_sub,map_sub,map_smul,partLin_apply w (shrink n y),
      partLin_apply w (shrink n x),sub_sub_sub_cancel_right]
  rw [z]
  exact ((partLin w).le_of_opNorm_le (word_unit w) _).trans
    ((one_mul _).le.trans (residual n f))

def error (L M : ℝ) (n : ℕ) : ℝ :=
  30*L*(3/5:ℝ)^n + 10*M*(5/6:ℝ)^n

theorem error_eq (L M : ℝ) (n : ℕ) (x y : Point) :
    (L*((3/5:ℝ)^n*3))*((3/5:ℝ)^n*(10*(y 0-x 0))) +
    M*((1/2:ℝ)^n*(10*(y 0-x 0))) = error L M n * scale n x y := by
  have e := congrArg (fun z : ℝ => z^n) (show (1:ℝ)/2 = 5/6*(3/5) by norm_num)
  dsimp at e
  rw [e,mul_pow,error,scale]
  ring

theorem error_zero (L M : ℝ) : Tendsto (error L M) atTop (𝓝 0) := by
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/5)
    (by norm_num)).const_mul (30*L)
  have q := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6)
    (by norm_num)).const_mul (10*M)
  simpa [error] using p.add q

end Critical.Cantor.Jets
end
