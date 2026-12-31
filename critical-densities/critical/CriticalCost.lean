import TreeAverage

/-! Log mass minus log width. Natural logarithms throughout. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

def weight (p : ℝ) (i : Bool) := if i then p else 1-p

def mass (p : ℝ) (w : Path) := (w.map (weight p)).prod

def excess (p : ℝ) (w : Path) := log (mass p w) - log (size w)

def ent (p : ℝ) := -((1-p)*log (1-p) + p*log p)

def mean (p : ℝ) (n : ℕ) := avg p (excess p) n []

def Range (p : ℝ) := 0 < p ∧ p ≤ 1/3

variable {p : ℝ}

theorem Range.lt (h : Range p) : p < 1 := by linarith only [h.2]

theorem Range.left (h : Range p) : 0 < 1-p := sub_pos.mpr h.lt

theorem Range.weight_pos (h : Range p) (i : Bool) : 0 < weight p i := by
  cases i
  · exact h.left
  · exact h.1

theorem mass_append (p : ℝ) (u v : Path) : mass p (u++v) = mass p u * mass p v := by
  simp [mass]

@[simp] theorem mass_nil (p : ℝ) : mass p [] = 1 := by simp [mass]

@[simp] theorem mass_one (p : ℝ) (i : Bool) : mass p [i] = weight p i := by simp [mass]

theorem Range.mass_pos (h : Range p) (w : Path) : 0 < mass p w := by
  induction w with
  | nil => simp
  | cons i w ih => exact mul_pos (h.weight_pos i) ih

@[simp] theorem excess_nil (p : ℝ) : excess p [] = 0 := by simp [excess]

@[simp] theorem mean_zero (p : ℝ) : mean p 0 = 0 := excess_nil p

theorem log_size (u v : Path) :
    log (size u)+log (size v) ≤ log (size (u++v)) ∧
    log (size (u++v)) ≤ log (size u)+log (size v)+log 3 := by
  have a := size_pos u
  have b := size_pos v
  have c := size_pos (u++v)
  obtain ⟨lo,hi⟩ := distortion u v
  rw [← log_mul a.ne' b.ne',← log_mul (mul_pos a b).ne' (by norm_num)]
  exact ⟨log_le_log (mul_pos a b) lo,log_le_log c (hi.trans_eq (mul_comm _ _))⟩

theorem Range.join (h : Range p) (u v : Path) :
    excess p u + excess p v - log 3 ≤ excess p (u++v) ∧
    excess p (u++v) ≤ excess p u + excess p v := by
  unfold excess
  rw [mass_append,log_mul (h.mass_pos _).ne' (h.mass_pos _).ne']
  obtain ⟨a,b⟩ := log_size u v
  constructor <;> linarith

theorem Range.after (h : Range p) (u : Path) (n : ℕ) :
    excess p u + mean p n - log 3 ≤ avg p (excess p) n u ∧
    avg p (excess p) n u ≤ excess p u + mean p n := by
  have l := avg_mono h.1.le h.lt.le (f := fun v => excess p v + (excess p u-log 3))
    (g := fun v => excess p (u++v)) (fun v => by linarith only [(h.join u v).1]) n []
  have r := avg_mono h.1.le h.lt.le (f := fun v => excess p (u++v))
    (g := fun v => excess p v + excess p u) (fun v => by linarith only [(h.join u v).2]) n []
  rw [avg_translate,← avg_shift,List.append_nil] at l r
  unfold mean
  constructor <;> linarith

theorem Range.almost (h : Range p) (n m : ℕ) :
    mean p n + mean p m - log 3 ≤ mean p (n+m) ∧ mean p (n+m) ≤ mean p n + mean p m := by
  have l := avg_mono h.1.le h.lt.le (f := fun u => excess p u + (mean p m-log 3))
    (g := avg p (excess p) m) (fun u => by linarith only [(h.after u m).1]) n []
  have r := avg_mono h.1.le h.lt.le (f := avg p (excess p) m)
    (g := fun u => excess p u + mean p m) (fun u => (h.after u m).2) n []
  rw [avg_translate,← avg_add] at l r
  unfold mean at *
  constructor <;> linarith

theorem Range.multiples (h : Range p) (n k : ℕ) :
    k * (mean p n - log 3) ≤ mean p (n*k) ∧ mean p (n*k) ≤ k * mean p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.cast_succ]
    obtain ⟨a,b⟩ := h.almost (n*k) n
    constructor <;> linarith only [a,b,ih.1,ih.2]

end Critical.Cantor.Walk
