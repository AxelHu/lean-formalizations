import NearbyDetector

/-! Uniform losses in the transverse coordinates and the nonlinear
remainder. The lower rate 0.59 is used only after the main term is
kept with its actual first-coordinate coefficient. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

def lead (z : Params) (n : ℕ) (x y : Point) := (z.1 0)^n * (y 0-x 0)
def loss (L M : ℝ) (n : ℕ) := 30*L*(3721/5900:ℝ)^n + 10*M*(51/59:ℝ)^n

theorem loss_eq (L M : ℝ) (n : ℕ) (x y : Point) :
    (L*((61/100:ℝ)^n*3))*((61/100:ℝ)^n*(10*(y 0-x 0))) +
    M*((51/100:ℝ)^n*(10*(y 0-x 0))) = loss L M n * ((59/100)^n * (y 0-x 0)) := by
  have e : (3721/5900:ℝ)^n * (59/100)^n = (61/100:ℝ)^n * (61/100)^n := by
    rw [← mul_pow,← mul_pow]
    norm_num
  have f : (51/59:ℝ)^n * (59/100)^n = (51/100:ℝ)^n := by
    rw [← mul_pow]
    norm_num
  rw [loss,← f]
  linarith only [congrArg (fun t : ℝ => 30*L*(y 0-x 0)*t) e]

theorem loss_zero (L M : ℝ) : Tendsto (loss L M) atTop (𝓝 0) := by
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3721/5900)
    (by norm_num)).const_mul (30*L)
  have q := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 51/59)
    (by norm_num)).const_mul (10*M)
  simpa [loss] using p.add q

theorem Small.residual (s : Small z) (n : ℕ) {x y : Point} (f : Forward x y) :
    ‖down z n (y-x) - lead z n x y • ex‖ ≤ (51/100:ℝ)^n * (10*(y 0-x 0)) := by
  have p := sub_pos.mpr f.1
  have b (j : Fin 3) (small : z.1 j ≤ 51/100) (e : ex j = 0)
      (l : |y j-x j| ≤ 10*(y 0-x 0)) :
      |(down z n (y-x) - lead z n x y • ex) j| ≤ (51/100:ℝ)^n * (10*(y 0-x 0)) := by
    have a : 0 ≤ z.1 j := le_trans (by norm_num) (s.bounds j).1
    rw [Pi.sub_apply,drop_coordinate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,e,mul_zero,
      sub_zero,abs_mul,abs_of_nonneg (pow_nonneg a n)]
    exact mul_le_mul (pow_le_pow_left₀ a small _) l (abs_nonneg _) (by positivity)
  refine coord3 _ _ (by positivity) ?_
    (b 1 (by linarith only [s.middle]) rfl f.2.1)
    (b 2 (by linarith only [s.last]) rfl f.2.2)
  simp only [Pi.sub_apply,drop_coordinate,Pi.smul_apply,smul_eq_mul,lead,
    show ex 0 = 1 from rfl,mul_one,sub_self,abs_zero]
  positivity

theorem chord_diff (z : Params) (w : Path) (n : ℕ) (x y : Point) :
    act z w (down z n y) - act z w (down z n x) = lin z w (down z n (y-x)) := by
  rw [diff]
  simp only [down,map_sub]

theorem Small.chord (s : Small z) (w : Path) (n : ℕ) {x y : Point} (f : Forward x y) :
    ‖act z w (down z n y) - act z w (down z n x)‖ ≤ (61/100:ℝ)^n * (10*(y 0-x 0)) := by
  rw [chord_diff]
  refine (s.short w _ n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← dist_eq_norm,dist_comm]
  exact cone_dist f

theorem Small.chord_error (s : Small z) (w : Path) (n : ℕ) {x y : Point} (f : Forward x y) :
    ‖act z w (down z n y)-act z w (down z n x)-lead z n x y • lin z w ex‖ ≤
      (51/100:ℝ)^n * (10*(y 0-x 0)) := by
  rw [chord_diff,← map_smul,← map_sub]
  exact ((lin z w).le_of_opNorm_le (s.lin_unit w) _).trans
    ((one_mul _).le.trans (s.residual n f))

theorem Small.main_term (s : Small z) (n : ℕ) {x y : Point} (f : Forward x y) :
    (59/100:ℝ)^n * (y 0-x 0) ≤ Near.lead z n x y :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) s.first.1.le _) (sub_nonneg.mpr f.1.le)

end Critical.Cantor.Near
end
