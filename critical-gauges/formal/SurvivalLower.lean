import RoundedLine

/-! The rounded function supplies a lower comparison for the same
finite tree. Both constants are independent of the level and the barrier. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real

variable {p H R : ℝ}

theorem Centered.comparison (c : Centered p) (r : 28 ≤ R) (H : ℝ)
    (n : ℕ) (u : Path) (time : 196*n ≤ R^2) :
    (R^2-196*n)*rounded R (deficit p (H-2) n u) ≤ 3*R^2*R^2*live p H n u := by
  have r₀ : 0 ≤ R := by linarith
  induction n generalizing u with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,sub_zero,live]
    split
    · rw [mul_one,mul_comm (R^2)]
      exact mul_le_mul_of_nonneg_right (rounded_bound r₀ _) (sq_nonneg _)
    · rename_i h
      have nx : deficit p (H-2) 0 u ≤ 0 := by
        change H-2-excess p u ≤ 0
        linarith
      rw [linear_part r₀ (nx.trans r₀),mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) nx)
  | succ n ih =>
    rcases le_or_gt (deficit p (H-2) (n+1) u) 0 with neg|pos
    · rw [linear_part r₀ (neg.trans r₀)]
      exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr time)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg)).trans
          (mul_nonneg (by positivity) (c.1.unit H (n+1) u).1)
    have stay : excess p u < H := by
      unfold deficit at pos
      linarith only [pos,(c.close (n+1) u).1]
    rw [Nat.cast_succ] at time ⊢
    rw [live_split stay]
    have small : 196*(n:ℝ) ≤ R^2 := by linarith
    have a := mul_le_mul_of_nonneg_left (ih (u++[false]) small) c.1.left.le
    have b := mul_le_mul_of_nonneg_left (ih (u++[true]) small) c.1.1.le
    have g := (c.fork (H-2) n u).reward r pos.le (sub_nonneg.mpr small)
      (sub_le_self _ (by positivity))
    linarith only [a,b,g]

theorem Centered.lower_window (c : Centered p) (r : 28 ≤ R)
    (H : ℝ) (n : ℕ) (u : Path) (time : 392*n ≤ R^2)
    {t : ℝ} (ht : 0 ≤ t) (le : t ≤ R) (start : t ≤ deficit p (H-2) n u) :
    t ≤ 3*R*live p H n u := by
  have rp : 0 < R := by linarith
  have m : 2*R*t ≤ rounded R (deficit p (H-2) n u) := by
    rcases le_total (deficit p (H-2) n u) R with a|a
    · rw [linear_part rp.le a]
      exact mul_le_mul_of_nonneg_left start (by positivity)
    · linarith only [rounded_large rp.le a,mul_le_mul_of_nonneg_left le rp.le]
  have b : R^2/2 ≤ R^2 - 196*(n:ℝ) := by linarith
  have s := c.comparison r H n u (by linarith)
  have z := mul_le_mul b m (by positivity) ((by positivity : 0 ≤ R^2/2).trans b)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^3)
  linarith only [s,z]

theorem Range.drop (h : Range p) (u : Path) :
    excess p (u++[true]) ≤ excess p u - 4/9 := by
  have e := log_le_log (mul_pos (size_pos _) (by norm_num)) (size_step u true).1
  rw [log_mul (size_pos _).ne' (by norm_num)] at e
  have a := log_le_log h.1 h.2
  have b := tangent (by norm_num : (0:ℝ) < 3/5) (by norm_num : (0:ℝ) < 1/3)
  unfold excess
  rw [mass_append,mass_one,log_mul (h.mass_pos _).ne' (h.weight_pos _).ne']
  change log (mass p u) + log p - _ ≤ _
  linarith only [e,a,b]

theorem Range.live_step (h : Range p) (H : ℝ) (n : ℕ) (u : Path) :
    live p H (n+1) u ≤ live p H n u := by
  induction n generalizing u with
  | zero =>
    rcases lt_or_ge (excess p u) H with stay|stop
    · have s : live p H 0 u = 1 := by simp only [live,if_pos stay]
      rw [s]
      exact (h.unit H 1 u).2
    · rw [live_dead stop,live_dead stop]
  | succ n ih =>
    rcases lt_or_ge (excess p u) H with stay|stop
    · rw [live_split stay,live_split stay n]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) h.left.le)
        (mul_le_mul_of_nonneg_left (ih _) h.1.le)
    · rw [live_dead stop,live_dead stop]

theorem Range.live_true (h : Range p) {u : Path} (stay : excess p u < H) (n : ℕ) :
    p*live p H n (u++[true]) ≤ live p H n u := by
  apply le_trans _ (h.live_step H n u)
  rw [live_split stay]
  exact le_add_of_nonneg_left (mul_nonneg h.left.le (h.unit H n _).1)

end Critical.Cantor.Walk
