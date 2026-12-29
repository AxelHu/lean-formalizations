import CriticalCost

/-! Exact finite expression for the mean and rational checks on its signs. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

def scaleSum (p : ℝ) (n : ℕ) := avg p (fun w => log (size w)) n []

theorem size_bounds (w : Path) :
    (3/5 : ℝ)^w.length ≤ size w ∧ size w ≤ (61/100 : ℝ)^w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    rw [List.length_append,List.length_singleton,pow_succ,pow_succ]
    have b := size_step u i
    exact ⟨(mul_le_mul_of_nonneg_right ih.1 (by norm_num)).trans b.1,
      b.2.trans (mul_le_mul_of_nonneg_right ih.2 (by norm_num))⟩

variable {p : ℝ}

theorem Range.scale_bounds (h : Range p) (n : ℕ) (w : Path) :
    (w.length+n : ℕ)*log (3/5) ≤ avg p (fun v => log (size v)) n w ∧
    avg p (fun v => log (size v)) n w ≤ (w.length+n : ℕ)*log (61/100) := by
  induction n generalizing w with
  | zero =>
    have a := log_le_log (by positivity) (size_bounds w).1
    have b := log_le_log (size_pos _) (size_bounds w).2
    rw [log_pow] at a b
    exact ⟨a,b⟩
  | succ n ih =>
    have s (i : Bool) := ih (w++[i])
    simp only [List.length_append,List.length_singleton,add_assoc,add_comm 1 n] at s
    have l := mul_le_mul_of_nonneg_left (s false).1 h.left.le
    have r := mul_le_mul_of_nonneg_left (s true).1 h.1.le
    have u := mul_le_mul_of_nonneg_left (s false).2 h.left.le
    have v := mul_le_mul_of_nonneg_left (s true).2 h.1.le
    rw [avg]
    constructor <;> linarith only [l,r,u,v]

theorem Range.information (h : Range p) (n : ℕ) (w : Path) :
    avg p (excess p) n w =
      log (mass p w) - n*ent p - avg p (fun v => log (size v)) n w := by
  induction n generalizing w with
  | zero => simp [avg,excess]
  | succ n ih =>
    simp only [avg,ih,Nat.cast_succ,mass_append,mass_one]
    rw [
      log_mul (h.mass_pos _).ne' (h.weight_pos _).ne',
      log_mul (h.mass_pos _).ne' (h.weight_pos _).ne']
    simp only [weight,Bool.false_eq_true,↓reduceIte,ent]
    ring

theorem Range.formula (h : Range p) (n : ℕ) :
    mean p n = -(n:ℝ)*ent p - scaleSum p n := by
  rw [mean,h.information,mass_nil,log_one,zero_sub,neg_mul,scaleSum]

theorem Range.bounds (h : Range p) (n : ℕ) :
    n*(-ent p-log (61/100)) ≤ mean p n ∧ mean p n ≤ n*(-ent p-log (3/5)) := by
  have a := h.scale_bounds n []
  simp only [List.length_nil,zero_add] at a
  rw [h.formula,scaleSum]
  constructor <;> linarith only [a.1,a.2]

theorem lower_sign : 0 < -ent (1/8)-log (61/100) := by
  have z := log_lt_log (show 0 < ((61:ℝ)/100)^8 by positivity)
    (show ((61:ℝ)/100)^8 < (1-1/8)^7*(1/8) by norm_num)
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  unfold ent
  linarith

theorem upper_sign : -ent (1/3)-log (3/5) < 0 := by
  have z := log_lt_log (show 0 < (1-(1:ℝ)/3)^2*(1/3) by norm_num)
    (show (1-(1:ℝ)/3)^2*(1/3) < (3/5)^3 by norm_num)
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  unfold ent
  linarith

def bracket : Set ℝ := Set.Icc (1/8) (1/3)

theorem in_range {q : ℝ} (h : q ∈ bracket) : Range q :=
  ⟨(by norm_num : (0:ℝ) < 1/8).trans_le h.1,h.2⟩

theorem cont_mean (n : ℕ) : ContinuousOn (fun q => mean q n) bracket := by
  have a : ContinuousOn (fun q : ℝ => ent q) bracket := by
    have b : ContinuousOn (fun q : ℝ => 1-q) bracket := continuousOn_const.sub continuousOn_id
    exact ((b.mul (b.log fun _ h => (in_range h).left.ne')).add
      (continuousOn_id.mul (continuousOn_id.log fun _ h => (in_range h).1.ne'))).neg
  have c : ContinuousOn (fun q : ℝ => scaleSum q n) bracket :=
    continuous_avg (F := fun _ w => log (size w)) (fun _ => continuousOn_const) n []
  exact ((continuousOn_const.mul a).sub c).congr (fun _ h => (in_range h).formula n)

theorem finite_root (n : ℕ) : ∃ p ∈ bracket, mean p n = 0 := by
  have a := (show Range (1/8) by norm_num [Range]).bounds n
  have b := (show Range (1/3) by norm_num [Range]).bounds n
  have lo : 0 ≤ mean (1/8) n :=
    (mul_nonneg (Nat.cast_nonneg _) lower_sign.le).trans a.1
  have hi : mean (1/3) n ≤ 0 :=
    b.2.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) upper_sign.le)
  exact intermediate_value_Icc' (by norm_num : (1:ℝ)/8 ≤ 1/3) (cont_mean n) ⟨hi,lo⟩

end Critical.Cantor.Walk
