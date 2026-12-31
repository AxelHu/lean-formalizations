import SurvivalTree

/-! A quadratic barrier. It bounds the probability of survival by time n
without invoking an infinite-time martingale theorem. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

def bill (R n x : ℝ) := n*x + 48*R*x*(R+14-x)

variable {p R H x y z : ℝ}

theorem Fork.pays (f : Fork p x y z) (r : 0 ≤ R) (n : ℝ) :
    (1-p)*bill R n y + p*bill R n z + R ≤ bill R n x := by
  have eq : (1-p)*bill R n y + p*bill R n z =
      bill R n x - 48*R*((1-p)*p*(z-y)^2) := by
    rw [f.equal]
    unfold bill
    ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left f.variance r]

theorem upper_pos (r : 0 ≤ R) (n : ℝ) (px : 0 ≤ x)
    (sx : x ≤ R+14) : n*x ≤ bill R n x :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr sx))

theorem Centered.barrier (c : Centered p) (r : 0 ≤ R) (H : ℝ) (n : ℕ) (u : Path)
    (safe : excess p u ≤ H+1) (cap : deficit p (H+3) n u ≤ R+14) :
    (n:ℝ)*R*live p H n u ≤ bill R n (deficit p (H+3) n u) := by
  induction n generalizing u with
  | zero =>
    have pos : 0 ≤ deficit p (H+3) 0 u := by
      unfold deficit
      linarith only [(c.close 0 u).2,safe]
    simpa using upper_pos r 0 pos cap
  | succ n ih =>
    let x := deficit p (H+3) (n+1) u
    have px : 0 ≤ x := by
      unfold x deficit
      linarith only [(c.close (n+1) u).2,safe]
    have b := upper_pos r (↑(n+1 : ℕ)) px cap
    have t := (c.1.unit H (n+1) u).2
    rcases lt_or_ge (excess p u) H with stay|stop
    · rcases lt_or_ge x R with below|above
      · have f := c.fork (H+3) n u
        have a := ih (u++[false]) (by linarith only [stay,c.1.bump u false])
          (by unfold x at below; linarith only [(abs_le.mp f.jump₀).2,below])
        have d := ih (u++[true]) (by linarith only [stay,c.1.bump u true])
          (by unfold x at below; linarith only [(abs_le.mp f.jump₁).2,below])
        have e := mul_le_mul_of_nonneg_left t r
        rw [live_split stay] at e
        rw [Nat.cast_succ,live_split stay]
        have cost := f.pays r n
        unfold x at px
        unfold bill at cost a d ⊢
        linarith only [cost,mul_le_mul_of_nonneg_left a c.1.left.le,
          mul_le_mul_of_nonneg_left d c.1.1.le,e,mul_nonneg (by norm_num : (0:ℝ) ≤ 1) px]
      · apply le_trans _ b
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right r t).trans above) (Nat.cast_nonneg _)
    · rw [live_dead stop,mul_zero]
      exact (mul_nonneg (Nat.cast_nonneg _) px).trans b

theorem Centered.window (c : Centered p) (h : 0 ≤ H) (r : 0 ≤ R) (n : ℕ) :
    (n:ℝ)*R*live p H n [] ≤ (n + 48*R*(R+14))*(H+3) := by
  have px : 0 ≤ deficit p (H+3) n [] := by
    unfold deficit
    linarith only [h,(c.close n []).2,excess_nil p]
  have u : deficit p (H+3) n [] ≤ H+3 := sub_le_self _ (c.2 n).1
  rcases le_or_gt (deficit p (H+3) n []) (R+14) with cap|big
  · apply (c.barrier r H n [] (by rw [excess_nil]; linarith) cap).trans
    have e := mul_le_mul_of_nonneg_left u
      (by positivity : 0 ≤ (n:ℝ) + 48*R*(R+14))
    unfold bill
    linarith only [e,mul_nonneg r (sq_nonneg (deficit p (H+3) n []))]
  have a : R ≤ H+3 := by linarith only [u,big]
  rw [mul_assoc]
  have e := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right r (c.1.unit H n []).2).trans a) (Nat.cast_nonneg n)
  exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity))

theorem Centered.survival_upper (c : Centered p) (h : 0 ≤ H) {n : ℕ} (pn : 0 < n) :
    √(n:ℝ) * live p H n [] ≤ 721*(H+3) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from pn)
  have r : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt one
  have s := sq_sqrt (Nat.cast_nonneg n)
  have t : √(n:ℝ) ≤ n := by nlinarith only [s,r]
  have y : (n:ℝ) + 48*√(n:ℝ)*(√(n:ℝ)+14) ≤ n*721 := by linarith only [t,s]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  rw [← mul_assoc,← mul_assoc]
  exact (c.window h (sqrt_nonneg _) n).trans
    (mul_le_mul_of_nonneg_right y (by positivity))

end Critical.Cantor.Walk
