import SurvivalUpper
import SurvivalLower

/-! Two-sided estimates, uniform even as the barrier tends to zero. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real

variable {p H : ℝ}

theorem Range.retreat (h : Range p) (ph : 0 < H) (n k : ℕ) :
    ∃ u : Path, excess p u ≤ -(4/9)*k ∧ p^k*live p H n u ≤ live p H n [] := by
  induction k with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,a,b⟩ := ih
    have stay : excess p u < H :=
      a.trans_lt ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg k)).trans_lt ph)
    refine ⟨u++[true],?_,?_⟩
    · rw [Nat.cast_succ]
      linarith only [a,h.drop u]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.live_true stay n) (pow_nonneg h.1.le _)).trans b

theorem Centered.survival_lower (c : Centered p) (ph : 0 < H) {n : ℕ} (pn : 0 < n) :
    (1/8 : ℝ)^12 * min (H+1) (√(n:ℝ)) ≤ 84 * √(n:ℝ) * live p H n [] := by
  obtain ⟨u,a,b⟩ := c.1.retreat ph n 12
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from pn)
  have r : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt one
  have s := sq_sqrt (Nat.cast_nonneg n)
  have d : H+1 ≤ deficit p (H-2) n u := by
    unfold deficit
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a,(c.close n u).2]
  have m := min_le_right (H+1) (√(n:ℝ))
  have l : 0 ≤ min (H+1) (√(n:ℝ)) := le_min (by positivity) (sqrt_nonneg _)
  have g := c.lower_window (by linarith only [r] : 28 ≤ 28*√(n:ℝ)) H n u
     (by linarith only [s,Nat.cast_nonneg (α := ℝ) n]) l (by linarith only [m,r])
     ((min_le_left _ _).trans d)
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) c.bracket.1 12)
    g l (pow_nonneg c.1.1.le 12))
  linarith only [mul_le_mul_of_nonneg_left b (sqrt_nonneg (n:ℝ))]

def survives (p H : ℝ) (n : ℕ) := live p H n []

theorem Centered.two_sided (c : Centered p) (ph : 0 < H) {n : ℕ} (pn : 0 < n) :
    (1/8 : ℝ)^12 / 84 * min (H+1) (√(n:ℝ)) ≤ √(n:ℝ)*survives p H n ∧
    √(n:ℝ)*survives p H n ≤ 2163 * min (H+1) (√(n:ℝ)) := by
  unfold survives
  constructor
  · linarith only [c.survival_lower ph pn]
  rcases le_total (H+1) (√(n:ℝ)) with a|a
  · rw [min_eq_left a]
    linarith only [c.survival_upper ph.le pn,ph]
  · rw [min_eq_right a]
    have le := mul_le_of_le_one_right (sqrt_nonneg (n:ℝ)) (c.1.unit H n []).2
    linarith only [le,sqrt_nonneg (n:ℝ)]

theorem Centered.hit (c : Centered p) (h : 0 < H) {δ : ℝ} (d : 0 < δ) :
    ∃ n : ℕ, live p H n [] < δ := by
  obtain ⟨m,pm⟩ := exists_nat_gt ((721*(H+3))/δ)
  have pp : 0 < (m:ℝ) := lt_trans (by positivity) pm
  have mp : 0 < m := by exact_mod_cast pp
  have l := c.survival_upper h.le (pow_pos mp 2)
  rw [Nat.cast_pow,sqrt_sq pp.le] at l
  exact ⟨m^2,lt_of_mul_lt_mul_left (l.trans_lt ((div_lt_iff₀ d).mp pm)) pp.le⟩

end Critical.Cantor.Walk
