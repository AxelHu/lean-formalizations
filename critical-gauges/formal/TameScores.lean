import TreeLaplace

/-! The two centred quantities that determine information and width. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

variable {p : ℝ}

theorem Centered.score_tame (c : Centered p) : Tame p (excess p) := by
  intro n u i
  have b := c.fork 0 n u
  cases i
  · simpa only [deficit,zero_sub,neg_sub_neg,abs_sub_comm,future] using b.jump₀
  · simpa only [deficit,zero_sub,neg_sub_neg,abs_sub_comm,future] using b.jump₁

theorem Centered.score_tight (c : Centered p) : Tight p (excess p) := by
  intro n
  change |mean p n| ≤ 2
  rw [abs_of_nonneg (c.2 n).1]
  exact (c.2 n).2.trans log_three

def balance (p : ℝ) (w : Path) := log (mass p w) + (w.length : ℝ)*ent p

theorem Range.balance_step (a : Range p) (w : Path) (i : Bool) :
    balance p (w++[i]) = balance p w + log (weight p i) + ent p := by
  unfold balance
  rw [mass_append,mass_one,log_mul (a.mass_pos _).ne' (a.weight_pos _).ne',
    List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
  ring

theorem Range.balance_mean (a : Range p) (n : ℕ) (u : Path) :
    avg p (balance p) n u = balance p u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih,a.balance_step,weight,Bool.false_eq_true,↓reduceIte]
    unfold ent
    ring

theorem Range.balance_tight (a : Range p) : Tight p (balance p) := by
  intro n
  rw [a.balance_mean]
  simp [balance]

theorem Centered.log_bound (c : Centered p) (i : Bool) :
    -7 ≤ log (weight p i) ∧ log (weight p i) ≤ 0 := by
  have a : 1/8 ≤ weight p i := by
    cases i
    · change 1/8 ≤ 1-p
      linarith only [c.1.2]
    · exact c.bracket.1
  have b : weight p i ≤ 1 := by
    cases i
    · exact sub_le_self _ c.1.1.le
    · exact c.1.lt.le
  have t := tangent (by norm_num : (0:ℝ) < 1/8) zero_lt_one
  rw [log_one] at t
  exact ⟨(by linarith only [t] : -7 ≤ log (1/8)).trans (log_le_log (by norm_num) a),
    log_nonpos (c.1.weight_pos i).le b⟩

theorem Centered.ent_range (c : Centered p) : 0 ≤ ent p ∧ ent p ≤ 7 := by
  have a : -7 ≤ log (1-p) ∧ log (1-p) ≤ 0 := c.log_bound false
  have b : -7 ≤ log p ∧ log p ≤ 0 := c.log_bound true
  unfold ent
  constructor
  · linarith only [mul_nonpos_of_nonneg_of_nonpos c.1.left.le a.2,
      mul_nonpos_of_nonneg_of_nonpos c.1.1.le b.2]
  · linarith only [mul_le_mul_of_nonneg_left a.1 c.1.left.le,
      mul_le_mul_of_nonneg_left b.1 c.1.1.le]

theorem Centered.balance_tame (c : Centered p) : Tame p (balance p) := by
  intro n u i
  rw [c.1.balance_mean,c.1.balance_mean,c.1.balance_step,abs_le]
  constructor <;> linarith only [(c.log_bound i).1,(c.log_bound i).2,c.ent_range.1,c.ent_range.2]

end Critical.Cantor.Walk
