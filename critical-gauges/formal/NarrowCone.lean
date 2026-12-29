import CriticalUnique

/-! A narrow row cone bounds the one-step expansion uniformly over
all histories, enough to locate the critical bias. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Quad

def transverse (w : Path) := word w ![0,1,1] 0 - word w 0 0

theorem narrow (w : Path) : transverse w ≤ size w / 2000 := by
  induction w using List.reverseRecOn with
  | nil => norm_num [transverse,size,word,first]
  | append_singleton u i ih =>
    obtain ⟨b,c,pa,pb,pc,ba,ca,h⟩ := top_row u
    have e : transverse u = b+c := by simp [transverse,h]
    have t := (size_step u i).1
    apply le_trans _ (div_le_div_of_nonneg_right t (by norm_num))
    unfold transverse
    cases i <;> simp only [append,Function.comp_apply,h,word,branch,left,right,
      id_eq,Pi.zero_apply,drift,Matrix.cons_val_zero,Matrix.cons_val_one,third]
    all_goals linarith

def lowFactor : ℝ := 3/5+5*(3/5000005)

def highFactor : ℝ := 3/5+(5+1/2000)*(3/5000005)

theorem factors : 3/5 ≤ lowFactor ∧ lowFactor ≤ highFactor := by
  norm_num [lowFactor,highFactor]

theorem accurate (w : Path) :
    size w*lowFactor ≤ size (w++[true]) ∧ size (w++[true]) ≤ size w*highFactor := by
  obtain ⟨b,c,_,pb,pc,_,_,h⟩ := top_row w
  have t := narrow w
  have e : transverse w = b+c := by simp [transverse,h]
  have eq : size (w++[true]) = word w (right first) 0 - word w (right 0) 0 := by
    rw [size,append]
    rfl
  rw [eq,h]
  norm_num [first,right,drift,lowFactor,highFactor]
  constructor <;> linarith only [t,e,pb,pc]

def driftBound (p d : ℝ) := -ent p - ((1-p)*log (3/5)+p*log d)

variable {p q d : ℝ}

theorem step_bounds (h : Range p) (w : Path) :
    excess p w + driftBound p highFactor ≤ avg p (excess p) 1 w ∧
    avg p (excess p) 1 w ≤ excess p w + driftBound p lowFactor := by
  have a := size_pos w
  obtain ⟨l,r⟩ := accurate w
  have b : 0 < lowFactor := by norm_num [lowFactor]
  have y := log_le_log (mul_pos a b) l
  have z := log_le_log (size_pos _) r
  rw [log_mul a.ne' b.ne'] at y
  rw [log_mul a.ne' (b.trans_le factors.2).ne'] at z
  simp only [avg,excess,mass_append,mass_one,size_left,
    log_mul (h.mass_pos w).ne' (h.weight_pos _).ne',log_mul a.ne' (by norm_num : (3:ℝ)/5 ≠ 0)]
  simp only [weight,Bool.false_eq_true,↓reduceIte,driftBound,ent]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left y h.1.le,
    mul_le_mul_of_nonneg_left z h.1.le]

theorem drift_sums (h : Range p) (n : ℕ) :
    n*driftBound p highFactor ≤ mean p n ∧ mean p n ≤ n*driftBound p lowFactor := by
  induction n with
  | zero => simp
  | succ n ih =>
    have l := avg_mono h.1.le h.lt.le (f := fun v => excess p v + driftBound p highFactor)
      (g := avg p (excess p) 1) (fun v => (step_bounds h v).1) n []
    have r := avg_mono h.1.le h.lt.le (f := avg p (excess p) 1)
      (g := fun v => excess p v + driftBound p lowFactor) (fun v => (step_bounds h v).2) n []
    rw [avg_translate,← avg_add] at l r
    unfold mean at *
    rw [Nat.cast_succ]
    constructor <;> linarith only [l,r,ih.1,ih.2]

theorem Centered.test (c : Centered p) :
    driftBound p highFactor ≤ 0 ∧ 0 ≤ driftBound p lowFactor := by
  constructor
  · by_contra! pos
    obtain ⟨n,t⟩ := exists_nat_gt (log 3 / driftBound p highFactor)
    exact (not_lt.mpr (((drift_sums c.1 n).1).trans (c.2 n).2)) ((div_lt_iff₀ pos).mp t)
  · have a := (c.2 1).1.trans (drift_sums c.1 1).2
    simpa using a

theorem decreasing (a : Range p) (b : Range q) (le : p ≤ q) (s : 3/5 ≤ d) :
    driftBound q d ≤ driftBound p d := by
  rcases le.eq_or_lt with e|e
  · rw [e]
  have t := mul_nonneg (sub_nonneg.mpr e.le)
    (sub_nonneg.mpr (log_le_log (by norm_num) s))
  unfold driftBound
  linarith only [t,entropy_strict a b e]

end Critical.Cantor.Walk
