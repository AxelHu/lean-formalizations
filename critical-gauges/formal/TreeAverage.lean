import CriticalWidth

/-! Finite expectations on the tree of continuations. -/
noncomputable section
namespace Critical.Cantor.Walk

abbrev Cost := Path → ℝ

def avg (p : ℝ) (f : Cost) : ℕ → Cost
  | 0 => f
  | n+1 => fun w =>
    (1-p)*avg p f n (w++[false]) + p*avg p f n (w++[true])

variable {p : ℝ} {f g : Cost}

theorem avg_mul_add (p a b : ℝ) (f : Cost) (n : ℕ) (w : Path) :
    avg p (fun u => a*f u+b) n w = a*avg p f n w+b := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih]
    ring

theorem avg_const (p a : ℝ) (n : ℕ) (w : Path) :
    avg p (fun _ => a) n w = a := by
  simpa only [zero_mul,zero_add] using avg_mul_add p 0 a size n w

theorem avg_mono (lo : 0 ≤ p) (hi : p ≤ 1) (h : ∀ w, f w ≤ g w) (n : ℕ) (w : Path) :
    avg p f n w ≤ avg p g n w := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih =>
    rw [avg,avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (ih _) lo)

theorem avg_add (p : ℝ) (f : Cost) (n m : ℕ) (w : Path) :
    avg p f (n+m) w = avg p (avg p f m) n w := by
  induction n generalizing w with
  | zero => rw [zero_add,avg]
  | succ n ih =>
    simp only [Nat.succ_add,avg,ih]

theorem avg_snoc (p : ℝ) (f : Cost) (n : ℕ) (w : Path) :
    avg p f (n+1) w = avg p (fun u => (1-p)*f (u++[false])+p*f (u++[true])) n w :=
  avg_add p f n 1 w

theorem avg_shift (p : ℝ) (f : Cost) (n : ℕ) (u v : Path) :
    avg p f n (u++v) = avg p (fun w => f (u++w)) n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [avg,List.append_assoc,ih]

theorem avg_translate (p a : ℝ) (f : Cost) (n : ℕ) (w : Path) :
    avg p (fun u => f u+a) n w = avg p f n w+a := by
  simpa only [one_mul] using avg_mul_add p 1 a f n w

theorem avg_sub (p a : ℝ) (f : Cost) (n : ℕ) (w : Path) :
    avg p (fun u => a-f u) n w = a-avg p f n w := by
  have h := avg_mul_add p (-1) a f n w
  simp only [neg_one_mul,neg_add_eq_sub] at h
  exact h

theorem continuous_avg {d : Set ℝ} {F : ℝ → Cost}
    (h : ∀ w, ContinuousOn (fun p => F p w) d) (n : ℕ) (w : Path) :
    ContinuousOn (fun p => avg p (F p) n w) d := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih =>
    simp only [avg]
    exact ((continuousOn_const.sub continuousOn_id).mul (ih _)).add
      (continuousOn_id.mul (ih _))

theorem avg_order (lo : 0 ≤ p) (hi : p ≤ 1) (f : Cost) (n : ℕ) (w : Path)
    (h : ∀ v, f v ≤ (1-p)*f (v++[false])+p*f (v++[true])) :
    f w ≤ avg p f n w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [avg_snoc]
    exact ih.trans (avg_mono lo hi h n w)

theorem avg_reverse (lo : 0 ≤ p) (hi : p ≤ 1) (f : Cost) (n : ℕ) (w : Path)
    (h : ∀ v, (1-p)*f (v++[false])+p*f (v++[true]) ≤ f v) :
    avg p f n w ≤ f w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [avg_snoc]
    exact (avg_mono lo hi h n w).trans ih

end Critical.Cantor.Walk
