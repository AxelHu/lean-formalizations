import ReadingScales

/-! An exponential budget used to accumulate small exceptional sets.
Step lengths may vary from node to node, up to M. -/

noncomputable section
open Real
namespace Critical.Fine.Budget

def rate (M : ℕ) := 1 / (2*((M:ℝ)+1))
def score (N n M : ℕ) (a b t : ℝ) := exp (rate M * (a-b-t*((N:ℝ)-n-M)))
def risk (t u : ℝ) := (u-t)/8
def safe (m M : ℕ) (t u : ℝ) := 1-rate M*(u-t)*m/2
def extra (m M : ℕ) := 3*rate M*m

variable {a b s t u : ℝ} {n m N M : ℕ}

theorem rate_pos (M : ℕ) : 0 < rate M := by unfold rate; positivity

theorem rate_step (h : m ≤ M) : rate M*m ≤ 1/2 := by
  have a : (m:ℝ) ≤ M := by exact_mod_cast h
  rw [rate,div_mul_eq_mul_div]
  exact (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

theorem score_pos (N n M : ℕ) (a b t : ℝ) : 0 < score N n M a b t := exp_pos _

theorem small_neg {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    exp (-x) ≤ 1 - x/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact (show 1 ≤ (1-x/2)*(x+1) by nlinarith).trans
    (mul_le_mul_of_nonneg_left (add_one_le_exp x) (by linarith))

theorem small_pos {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) :
    exp x ≤ 1 + 2*x := by
  rw [← inv_inv (exp x),← exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact (show 1 ≤ (1+2*x)*(-x+1) by nlinarith).trans
    (mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (by linarith))

theorem terminal (h : N ≤ n+M) (ht : 0 < t) (hb : b ≤ a) :
    1 ≤ score N n M a b t := by
  have c : (N:ℝ) ≤ n+(M:ℝ) := by exact_mod_cast h
  exact one_le_exp_iff.mpr (mul_nonneg (rate_pos M).le
    (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)).trans
      (sub_nonneg.mpr hb))))

theorem better (hm : m ≤ M) (ht : 0 < t) (lt : t < u) (hu : u < 1) :
    score N (n+m) M a (b+u*m) t ≤ score N n M a b t * safe m M t u := by
  have p := rate_pos M
  have c : rate M*(u-t)*m ≤ 1 := by
    have e := mul_le_mul_of_nonneg_left (show u-t ≤ 1 by linarith)
      (show 0 ≤ rate M*(m:ℝ) by positivity)
    linarith only [e,rate_step hm]
  have q := sub_pos.mpr lt
  refine le_trans (b := score N n M a b t * exp (-(rate M*(u-t)*m))) ?_
    (mul_le_mul_of_nonneg_left (small_neg (by positivity) c) (score_pos _ _ _ _ _ _).le)
  unfold score
  rw [← exp_add,Nat.cast_add]
  exact le_of_eq (congrArg exp (by ring))

theorem worse (hm : m ≤ M) (ht : 0 < t) (lt : t < u) (hu : u < 1) :
    score N (n+m) M a b t ≤ score N n M a b t * (safe m M t u + extra m M) := by
  have p := rate_pos M
  have d : 0 ≤ rate M*(m:ℝ) := by positivity
  have c : rate M*t*m ≤ 1/2 := by
    have e := mul_le_mul_of_nonneg_left (lt.trans hu).le d
    linarith only [e,rate_step hm]
  refine le_trans (b := score N n M a b t * exp (rate M*t*m)) ?_
    (mul_le_mul_of_nonneg_left ((small_pos (by positivity) c).trans ?_)
      (score_pos _ _ _ _ _ _).le)
  · unfold score
    rw [← exp_add,Nat.cast_add]
    exact le_of_eq (congrArg exp (by ring))
  unfold safe extra
  have e := mul_le_mul_of_nonneg_left (lt.trans hu).le d
  have f := mul_le_mul_of_nonneg_left hu.le d
  linarith only [e,f,d]

theorem spend (lt : t < u) : safe m M t u + extra m M * risk t u ≤ 1 := by
  have p := rate_pos M
  have q := sub_pos.mpr lt
  unfold safe extra risk
  linarith only [show 0 ≤ rate M*(u-t)*m by positivity]

theorem extra_nonneg (m M : ℕ) : 0 ≤ extra m M := by
  have p := rate_pos M
  unfold extra
  positivity

theorem initial : score N M M (s*N) 0 t =
    exp (rate M*t*(2*M)) * decay (rate M*(t-s)) N := by
  rw [score,decay,← exp_add]
  exact congrArg exp (by ring)

end Critical.Fine.Budget
end
