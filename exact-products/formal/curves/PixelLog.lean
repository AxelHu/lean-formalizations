import PixelBound
import LogClock

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! At mesh h = 1 / units n, the optimal order is
sqrt (h log(1/h)). In particular the ratio to sqrt h is unbounded. -/

def rate (n : ℕ) := Real.sqrt (Real.log (units n) / units n)

theorem log_scale {n : ℕ} (h : 3 ≤ n) :
    (n:ℝ) ≤ Real.log (units n) ∧ Real.log (units n) ≤ 5*n := by
  have t : (3:ℝ) ≤ n := by exact_mod_cast h
  have l : ((2:ℝ)^n)^2 ≤ units n := by
    rw [units_eq]
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg ((2:ℝ)^n)),
      sq_nonneg ((2:ℝ)^n)]
  have q : units n ≤ (2:ℝ)^(5*n) := by linarith [units_pos h,cover_power h]
  have a := Real.log_le_log (by positivity) l
  have b := Real.log_le_log (units_pos h) q
  rw [Real.log_pow,Real.log_pow] at a
  rw [Real.log_pow] at b
  push_cast at a b
  have c := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n)
  have d := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n)
  constructor <;> linarith

theorem rate_scale {n : ℕ} (h : 3 ≤ n) :
    1 ≤ 4 * ((2:ℝ)^n * rate n) ∧ (2:ℝ)^n * rate n ≤ 1 := by
  obtain ⟨a,b⟩ := log_scale h
  have p := units_pos h
  have lp : 0 ≤ Real.log (units n) := (Nat.cast_nonneg _).trans a
  have rp : 0 ≤ rate n := Real.sqrt_nonneg _
  have e : ((2:ℝ)^n * rate n)^2 * units n =
      ((2:ℝ)^n)^2 * Real.log (units n) := by
    rw [mul_pow,rate,Real.sq_sqrt (div_nonneg lp p.le),mul_assoc,div_mul_cancel₀ _ p.ne']
  have r : 1 ≤ 16 * ((2:ℝ)^n * rate n)^2 := by
    apply le_of_mul_le_mul_right _ p
    rw [one_mul,mul_assoc,e]
    conv_lhs => rw [units_eq]
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg ((2:ℝ)^n))]
  have s : ((2:ℝ)^n * rate n)^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ p
    rw [one_mul,e]
    conv_rhs => rw [units_eq]
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg ((2:ℝ)^n)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg ((2:ℝ)^n))]
  constructor
  · exact le_of_sq_le_sq (by linarith) (by positivity)
  · exact le_of_sq_le_sq (by linarith) (by norm_num)

theorem optimal_rate {n : ℕ} (h : 3 ≤ n) :
    (∀ P T : Finset Pixel, Separated T → T ⊆ P →
      duration n P T ≤ 12 * rate n * P.card) ∧
    (∃ P T : Finset Pixel, P.Nonempty ∧ Separated T ∧ T ⊆ P ∧
      rate n * P.card ≤ 18176 * duration n P T) := by
  obtain ⟨lo,hi⟩ := rate_scale h
  obtain ⟨upper,P,T,ne,g,sub,low⟩ := sharp_grid h
  constructor
  · intro U S a b
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    linarith only [upper U S a b,mul_le_mul_of_nonneg_right lo
      (Nat.cast_nonneg (α:=ℝ) U.card)]
  · refine ⟨P,T,ne,g,sub,?_⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    linarith only [low,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) P.card)]

theorem no_uniform_square (C : ℝ) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ 3 ≤ n ∧ ∃ P T : Finset Pixel,
      P.Nonempty ∧ Separated T ∧ T ⊆ P ∧
      C * (P.card:ℝ)^2 < units n * duration n P T ^ 2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C * 18176^2)
  let n := max (max k 3) m
  have h : 3 ≤ n := by unfold n; omega
  have v : (m:ℝ) ≤ n := by exact_mod_cast le_max_right _ m
  obtain ⟨P,T,ne,g,sub,b⟩ := (optimal_rate h).2
  have p : 0 < (P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  have l := (log_scale h).1
  have lp : 0 ≤ Real.log (units n) := (Nat.cast_nonneg _).trans l
  refine ⟨n,by unfold n; omega,h,P,T,ne,g,sub,?_⟩
  have e := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (show 0 ≤ rate n from Real.sqrt_nonneg _) p.le) b 2) (units_pos h).le
  rw [mul_pow,rate,Real.sq_sqrt (div_nonneg lp (units_pos h).le),
    mul_right_comm,div_mul_cancel₀ _ (units_pos h).ne'] at e
  linarith only [e,mul_lt_mul_of_pos_right ((hm.trans_le v).trans_le l) (pow_pos p 2)]

end FlagRecovery.Curve.Grid
