import GapContrast

/-! The normalized variance has a certified enclosure at every depth.
All expectations are finite Bernoulli sums. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

def varLo : ℝ := 2950621223/10^10
def varHi : ℝ := 2950621232/10^10

def treeVar (p : ℝ) (f : Cost) (n : ℕ) (w : Path) :=
  avg p (fun u => f u ^ 2) n w - (avg p f n w) ^ 2

def forkVar (p : ℝ) (f : Cost) (n : ℕ) (w : Path) :=
  (1-p)*p*(avg p f n (w++[false]) - avg p f n (w++[true]))^2

theorem treeVar_step (p : ℝ) (f : Cost) (n : ℕ) (w : Path) :
    treeVar p f (n+1) w = (1-p)*treeVar p f n (w++[false]) +
      p*treeVar p f n (w++[true]) + forkVar p f n w := by
  simp only [treeVar,forkVar,avg]
  ring

variable {p : ℝ}

theorem Centered.fork_variance (h : Centered p) (n : ℕ) (w : Path) :
    varLo ≤ forkVar p (excess p) n w ∧ forkVar p (excess p) n w ≤ varHi := by
  let x := future p n (w++[false]) - future p n (w++[true])
  obtain ⟨a,b⟩ := h.conditional_gap w n
  change minGap ≤ x at a
  change x ≤ maxGap at b
  obtain ⟨l,r⟩ := digits h.rate
  have m : 0 ≤ minGap := by norm_num [minGap]
  have u := mul_le_mul (sub_le_sub_left r.le 1) l.le (by norm_num) h.1.left.le
  have v := mul_le_mul (sub_le_sub_left l.le 1) r.le h.1.1.le (by norm_num)
  have y := mul_le_mul u (pow_le_pow_left₀ m a 2) (sq_nonneg _) (mul_nonneg h.1.left.le h.1.1.le)
  have z := mul_le_mul v (pow_le_pow_left₀ (m.trans a) b 2) (sq_nonneg _) (by norm_num)
  change varLo ≤ (1-p)*p*x^2 ∧ (1-p)*p*x^2 ≤ varHi
  exact ⟨le_trans (by norm_num [varLo,minGap]) y,z.trans (by norm_num [varHi,maxGap])⟩

theorem Centered.tree_variance (h : Centered p) (n : ℕ) (w : Path) :
    n*varLo ≤ treeVar p (excess p) n w ∧ treeVar p (excess p) n w ≤ n*varHi := by
  induction n generalizing w with
  | zero => simp [treeVar,avg]
  | succ n ih =>
    rw [treeVar_step,Nat.cast_succ]
    obtain ⟨a,b⟩ := ih (w++[false])
    obtain ⟨x,y⟩ := ih (w++[true])
    obtain ⟨l,u⟩ := h.fork_variance n w
    constructor
    · linarith only [l,mul_le_mul_of_nonneg_left a h.1.left.le,
        mul_le_mul_of_nonneg_left x h.1.1.le]
    · linarith only [u,mul_le_mul_of_nonneg_left b h.1.left.le,
        mul_le_mul_of_nonneg_left y h.1.1.le]

def totalVar (p : ℝ) (n : ℕ) := treeVar p (excess p) n []

theorem Centered.level_variance (h : Centered p) (n : ℕ) :
    n*varLo ≤ totalVar p n ∧ totalVar p n ≤ n*varHi :=
  h.tree_variance n []

end Critical.Cantor.Walk
