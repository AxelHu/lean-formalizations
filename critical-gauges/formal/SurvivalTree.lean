import FutureScore

/-! The survival probability checks both endpoints of the time interval.
The finite-horizon martingale is expressed only by a recursion on words. -/

noncomputable section
namespace Critical.Cantor.Walk

def live (p H : ℝ) : ℕ → Cost
  | 0 => fun u => if excess p u < H then 1 else 0
  | n+1 => fun u => if excess p u < H then
      (1-p)*live p H n (u++[false]) + p*live p H n (u++[true]) else 0

def deficit (p H : ℝ) (n : ℕ) (u : Path) := H - future p n u

variable {p H : ℝ} {u : Path}

theorem live_dead (stop : H ≤ excess p u) (n : ℕ) : live p H n u = 0 := by
  cases n <;> simp [live,if_neg (not_lt.mpr stop)]

theorem live_split (stay : excess p u < H) (n : ℕ) : live p H (n+1) u =
    (1-p)*live p H n (u++[false]) + p*live p H n (u++[true]) := by
  simp only [live,if_pos stay]

theorem Range.unit (h : Range p) (H : ℝ) (n : ℕ) (u : Path) :
    0 ≤ live p H n u ∧ live p H n u ≤ 1 := by
  induction n generalizing u with
  | zero => simp only [live]; split <;> norm_num
  | succ n ih =>
    rcases lt_or_ge (excess p u) H with stay|stop
    · rw [live_split stay]
      obtain ⟨a,b⟩ := ih (u++[false])
      obtain ⟨d,e⟩ := ih (u++[true])
      refine ⟨add_nonneg (mul_nonneg h.left.le a) (mul_nonneg h.1.le d),?_⟩
      linarith only [mul_le_mul_of_nonneg_left b h.left.le,mul_le_mul_of_nonneg_left e h.1.le]
    · simp [live_dead stop]

theorem gap_avg (p L : ℝ) (n : ℕ) (u : Path) :
    deficit p L (n+1) u = (1-p)*deficit p L n (u++[false]) + p*deficit p L n (u++[true]) := by
  simp only [deficit,future,avg]
  ring

structure Fork (p x y z : ℝ) : Prop where
  law : Range p
  equal : x = (1-p)*y + p*z
  variance : 1/48 ≤ (1-p)*p*(z-y)^2
  jump₀ : |y-x| ≤ 14
  jump₁ : |z-x| ≤ 14

theorem Centered.fork (c : Centered p) (L : ℝ) (n : ℕ) (u : Path) :
    Fork p (deficit p L (n+1) u) (deficit p L n (u++[false])) (deficit p L n (u++[true])) := by
  have a := c.lower n u
  have b := c.upper n u
  have e : deficit p L n (u++[true]) - deficit p L n (u++[false]) =
      future p n (u++[false]) - future p n (u++[true]) := by unfold deficit; ring
  have d : 0 ≤ deficit p L n (u++[true]) - deficit p L n (u++[false]) :=
    by rw [e]; linarith only [a]
  have g : deficit p L n (u++[true]) - deficit p L n (u++[false]) ≤ 14 := by rwa [e]
  refine ⟨c.1,gap_avg p L n u,?_,?_,?_⟩
  · rw [e]
    exact c.variance n u
  · rw [abs_le,gap_avg]
    constructor <;> linarith only [mul_nonneg c.1.1.le d,mul_nonneg c.1.left.le d,g]
  · rw [abs_le,gap_avg]
    constructor <;> linarith only [mul_nonneg c.1.1.le d,mul_nonneg c.1.left.le d,g]

end Critical.Cantor.Walk
