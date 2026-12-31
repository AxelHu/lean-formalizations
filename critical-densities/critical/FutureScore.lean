import CriticalUnique

/-! The conditional expected terminal score has a uniform gap between
its two children, throughout the tree and for every remaining horizon. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

variable {p : ℝ}

theorem Centered.bracket (c : Centered p) : p ∈ Walk.bracket := by
  obtain ⟨q,hq,b⟩ := centered_exists
  rwa [c.rate.unique b.rate]

theorem log_three : log 3 ≤ 2 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem log_two : 1/2 ≤ log 2 := by
  have h := tangent (by norm_num : (0:ℝ) < 2) zero_lt_one
  rw [log_one] at h
  linarith

theorem Range.bump (h : Range p) (u : Path) (i : Bool) :
    excess p (u++[i]) ≤ excess p u + 1 := by
  have t : weight p i ≤ 1 := by
    cases i
    · exact sub_le_self 1 h.1.le
    · exact h.lt.le
  have l := log_le_log (h.weight_pos i) t
  rw [log_one] at l
  have r := log_le_log (mul_pos (size_pos u) (by norm_num)) (size_step u i).1
  rw [log_mul (size_pos u).ne' (by norm_num)] at r
  have v := tangent (by norm_num : (0:ℝ) < 3/5) zero_lt_one
  rw [log_one] at v
  unfold excess
  rw [mass_append,mass_one,log_mul (h.mass_pos _).ne' (h.weight_pos _).ne']
  linarith only [l,r,v]

def future (p : ℝ) (n : ℕ) (w : Path) := avg p (excess p) n w

theorem Centered.close (c : Centered p) (n : ℕ) (u : Path) :
    excess p u - 2 ≤ future p n u ∧ future p n u ≤ excess p u + 2 := by
  unfold future
  constructor <;> linarith only [(c.1.after u n).1,(c.1.after u n).2,
    (c.2 n).1,(c.2 n).2,log_three]

theorem Centered.lower (c : Centered p) (n : ℕ) (u : Path) :
    1/2 ≤ future p n (u++[false]) - future p n (u++[true]) := by
  have h := c.1
  have b := h.monotone_tail u n
  have l : log 2 + log p ≤ log (1-p) := by
    rw [← log_mul (by norm_num) h.1.ne']
    exact log_le_log (mul_pos (by norm_num) h.1) (by linarith only [h.2])
  unfold future
  rw [h.information,h.information,mass_append,mass_append,mass_one,mass_one,
    log_mul (h.mass_pos _).ne' (h.weight_pos _).ne',
    log_mul (h.mass_pos _).ne' (h.weight_pos _).ne']
  simp only [weight,Bool.false_eq_true,↓reduceIte]
  linarith only [b,l,log_two]

theorem Centered.upper (c : Centered p) (n : ℕ) (u : Path) :
    future p n (u++[false]) - future p n (u++[true]) ≤ 14 := by
  have h := c.1
  have b := c.bracket.1
  have t : log (1/8) ≤ log p := log_le_log (by norm_num) b
  have v := tangent (by norm_num : (0:ℝ) < 1/8) zero_lt_one
  rw [log_one] at v
  have z : log (size (u++[true])) ≤ log (size u) := by
    apply log_le_log (size_pos _)
    exact (size_step u true).2.trans (mul_le_of_le_one_right (size_pos u).le (by norm_num))
  have e : excess p u - 7 ≤ excess p (u++[true]) := by
    unfold excess
    rw [mass_append,mass_one,log_mul (h.mass_pos _).ne' (h.weight_pos _).ne']
    change _ ≤ log (mass p u) + log p - _
    linarith only [t,v,z]
  linarith only [(c.close n (u++[false])).2,(c.close n (u++[true])).1,
    h.bump u false,e]

theorem Centered.variance (c : Centered p) (n : ℕ) (u : Path) :
    1/48 ≤ (1-p)*p*(future p n (u++[false]) - future p n (u++[true]))^2 := by
  have t := c.lower n u
  have s := mul_le_mul (show (2:ℝ)/3 ≤ 1-p by linarith only [c.1.2])
    c.bracket.1 (by norm_num) c.1.left.le
  have d := mul_le_mul t t (by norm_num) (by linarith only [t])
  have e := mul_le_mul s d (by norm_num) (mul_nonneg c.1.left.le c.1.1.le)
  linarith only [e]

end Critical.Cantor.Walk
