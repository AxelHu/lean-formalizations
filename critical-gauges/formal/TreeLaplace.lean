import SurvivalTree

/-! An exponential bound for scores with uniformly controlled changes
of conditional expectation. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

def Tame (p : ℝ) (f : Cost) : Prop :=
  ∀ (n : ℕ) (u : Path) (i : Bool),
    |avg p f n (u++[i]) - avg p f (n+1) u| ≤ 14

def Tight (p : ℝ) (f : Cost) : Prop := ∀ n, |avg p f n []| ≤ 2

variable {p t : ℝ} {f : Cost}

theorem exp_majorant {x : ℝ} (h : x ≤ 1/2) : exp x ≤ 1+x+2*x^2 := by
  have a : 1-x ≤ exp (-x) := by linarith only [add_one_le_exp (-x)]
  have b := mul_le_mul_of_nonneg_left a (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at b
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  linarith only [b,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]

theorem single_mgf {x : ℝ} (h : |x| ≤ 14) (a : 0 ≤ t) (b : t ≤ 1/28) :
    exp (t*x) ≤ 1+t*x+392*t^2 := by
  have t₀ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 a
  have r := mul_le_mul h h (abs_nonneg _) (by norm_num)
  rw [← sq,sq_abs] at r
  refine (exp_majorant (by linarith only [t₀,b] : t*x ≤ 1/2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg t)]

theorem combine_exp {x y z V : ℝ} (h : Range p) (a : 0 ≤ t) (b : t ≤ 1/28)
    (e : x = (1-p)*y+p*z) (s : |y-x| ≤ 14) (u : |z-x| ≤ 14) :
    (1-p)*exp (t*y+V)+p*exp (t*z+V) ≤ exp (t*x+V+392*t^2) := by
  have j := mul_le_mul_of_nonneg_left (single_mgf s a b) h.left.le
  have k := mul_le_mul_of_nonneg_left (single_mgf u a b) h.1.le
  have l := congrArg (fun w => t*w) e
  dsimp only at l
  have m : (1-p)*exp (t*(y-x))+p*exp (t*(z-x)) ≤ exp (392*t^2) := by
    linarith only [j,k,l,add_one_le_exp (392*t^2)]
  rw [show t*y+V = t*(y-x)+(t*x+V) by ring,
    show t*z+V = t*(z-x)+(t*x+V) by ring,
    exp_add (t*(y-x)),exp_add (t*(z-x)),exp_add (t*x+V)]
  linarith only [mul_le_mul_of_nonneg_right m (exp_pos (t*x+V)).le]

theorem Tame.laplace (h : Tame p f) (d : Range p) (a : 0 ≤ t) (b : t ≤ 1/28)
    (n : ℕ) (u : Path) :
    avg p (fun w => exp (t*f w)) n u ≤ exp (t*avg p f n u+392*t^2*n) := by
  induction n generalizing u with
  | zero => simp [avg]
  | succ n ih =>
    have e := combine_exp (V := 392*t^2*n) d a b (x := avg p f (n+1) u)
      (y := avg p f n (u++[false])) (z := avg p f n (u++[true])) rfl
      (h n u false) (h n u true)
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    refine le_trans ?_ e
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) d.left.le)
      (mul_le_mul_of_nonneg_left (ih _) d.1.le)

theorem avg_neg (p : ℝ) (f : Cost) (n : ℕ) (u : Path) :
    avg p (fun w => -f w) n u = -avg p f n u := by
  simpa only [zero_sub] using avg_sub p 0 f n u

theorem Tame.neg (h : Tame p f) : Tame p (fun w => -f w) := by
  intro n u i
  rw [avg_neg,avg_neg,neg_sub_neg,abs_sub_comm]
  exact h n u i

theorem Tight.neg (h : Tight p f) : Tight p (fun w => -f w) := by
  intro n
  rw [avg_neg,abs_neg]
  exact h n

end Critical.Cantor.Walk
