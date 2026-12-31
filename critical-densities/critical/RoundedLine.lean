import SurvivalTree

/-! A lower barrier. Round off a line between R and 2R, retaining
a linear section along the absorbing boundary. -/

noncomputable section
namespace Critical.Cantor.Walk

def rounded (R x : ℝ) := 3*R^2 - (max (2*R-x) 0)^2 + (max (R-x) 0)^2

variable {R x y z p : ℝ}

theorem linear_part (r : 0 ≤ R) (h : x ≤ R) : rounded R x = 2*R*x := by
  rw [rounded,max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

theorem rounded_large (r : 0 ≤ R) (h : R ≤ x) : 2*R^2 ≤ rounded R x := by
  have a : max (2*R-x) 0 ≤ R := max_le (by linarith) r
  have b := mul_le_mul a a (le_max_right _ _) r
  unfold rounded
  linarith only [b,sq_nonneg (max (R-x) 0)]

theorem rounded_bound (r : 0 ≤ R) (x : ℝ) : rounded R x ≤ 3*R^2 := by
  have a : max (R-x) 0 ≤ max (2*R-x) 0 := max_le_max_right 0 (by linarith)
  have b := mul_le_mul a a (le_max_right _ _) (le_max_right _ _)
  unfold rounded
  linarith only [b]

theorem rounded_half (r : 0 ≤ R) (h : R ≤ 2*x) : R^2 ≤ rounded R x := by
  rcases le_total x R with s|s
  · rw [linear_part r s]
    linarith only [mul_le_mul_of_nonneg_left h r]
  · linarith only [rounded_large r s,sq_nonneg R]

theorem square_ramp (s t : ℝ) :
    2*max s 0*(t-s) ≤ (max t 0)^2 - (max s 0)^2 ∧
    (max t 0)^2 - (max s 0)^2 ≤ 2*max s 0*(t-s) + (t-s)^2 := by
  rcases le_total 0 s with hs|hs <;> rcases le_total 0 t with ht|ht
  · rw [max_eq_left hs,max_eq_left ht]
    constructor <;> linarith only [sq_nonneg (t-s)]
  · rw [max_eq_left hs,max_eq_right ht]
    constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos hs ht,sq_nonneg s,sq_nonneg t]
  · rw [max_eq_right hs,max_eq_left ht]
    constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos ht hs,sq_nonneg s,sq_nonneg t]
  · rw [max_eq_right hs,max_eq_right ht]
    constructor <;> linarith only [sq_nonneg (t-s)]

theorem rounded_step (R x y : ℝ) (h : |y-x| ≤ 14) :
    rounded R x + 2*(max (2*R-x) 0-max (R-x) 0)*(y-x)-196 ≤ rounded R y := by
  have b := mul_le_mul h h (abs_nonneg _) (by norm_num)
  rw [← sq,sq_abs] at b
  unfold rounded
  linarith only [b,(square_ramp (2*R-x) (2*R-y)).2,(square_ramp (R-x) (R-y)).1]

theorem Fork.loss (f : Fork p x y z) (R : ℝ) :
    rounded R x - 196 ≤ (1-p)*rounded R y + p*rounded R z := by
  have y₀ := mul_le_mul_of_nonneg_left (rounded_step R x y f.jump₀) f.law.left.le
  have z₀ := mul_le_mul_of_nonneg_left (rounded_step R x z f.jump₁) f.law.1.le
  have e := congrArg (fun a => 2*(max (2*R-x) 0-max (R-x) 0)*a) f.equal
  dsimp only at e
  linarith only [e,y₀,z₀]

theorem Fork.reward (f : Fork p x y z) (r : 28 ≤ R) (px : 0 ≤ x)
    {b : ℝ} (b₀ : 0 ≤ b) (b₁ : b ≤ R^2) :
    (b-196)*rounded R x ≤ b*((1-p)*rounded R y+p*rounded R z) := by
  rcases le_or_gt x (R-14) with s|s
  · have r₀ : 0 ≤ R := by linarith
    have sy : y ≤ R := by linarith only [s,(abs_le.mp f.jump₀).2]
    have sz : z ≤ R := by linarith only [s,(abs_le.mp f.jump₁).2]
    rw [linear_part r₀ (by linarith : x ≤ R),linear_part r₀ sy,linear_part r₀ sz]
    have e := congrArg (fun a => b*(2*R*a)) f.equal
    dsimp only at e
    linarith only [e,mul_nonneg r₀ px]
  · have large := rounded_half (by linarith : 0 ≤ R) (by linarith : R ≤ 2*x)
    linarith only [mul_le_mul_of_nonneg_left (f.loss R) b₀,large,b₁]

end Critical.Cantor.Walk
