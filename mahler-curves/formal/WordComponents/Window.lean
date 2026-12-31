import WordComponents.Jump

/-! A fixed open interval of examples. The interval is chosen only
after computing the graph entropy rate, independent of x. -/

noncomputable section
namespace WordComponents
open Real Filter
open scoped Topology Polynomial
variable {m n : ℕ} {x : ℝ} {Z : Region}

def cap (x : ℝ) := min (log 4) (log (1/x))

def left := exp (-(g+2*eta/3))
def right := exp (-(g+eta/3))
def eps := eta / 4

theorem margin : 0 < eps ∧ eps < 1/4 := by
  unfold eps
  constructor <;> linarith [eta_pos,eta_lt]

theorem window : 1/4 < left ∧ left < right ∧ right < 1/2 := by
  refine ⟨?_,?_,?_⟩
  · rw [one_div,← exp_log (show (0:ℝ) < 4 by norm_num),← exp_neg,left,exp_lt_exp]
    linarith [eta_pos,g_ceiling]
  · rw [left,right,exp_lt_exp]
    linarith [eta_pos]
  · rw [one_div,← exp_log (show (0:ℝ) < 2 by norm_num),← exp_neg,right,exp_lt_exp]
    linarith [eta_pos,g_floor]

theorem position (hx : x ∈ Set.Ioo left right) :
    x ∈ Set.Ioo (1/4 : ℝ) (1/2) ∧ x ∈ Set.Ioo eps (1-eps) ∧
    g + eps ≤ cap x ∧ cap x + eps ≤ g + eta := by
  obtain ⟨hl,hr⟩ := hx
  obtain ⟨ha,_,hb⟩ := window
  have hp := ha.trans hl
  have ht := hr.trans hb
  have hx0 : 0 < x := by linarith
  have hh := log_lt_log (show 0 < left from exp_pos _) hl
  have hk := log_lt_log hx0 hr
  rw [left,log_exp] at hh
  rw [right,log_exp] at hk
  refine ⟨⟨hp,ht⟩,⟨margin.2.trans hp,by linarith [margin.2]⟩,?_,?_⟩
  · rw [cap,one_div,log_inv,eps]
    exact le_min (by linarith [g_ceiling,eta_pos]) (by linarith [eta_pos])
  · rw [cap,one_div,log_inv,eps]
    linarith [min_le_right (log 4) (-log x),eta_pos]

theorem graph_range (hx : x ∈ Set.Ioo left right) :
    0 < val Q x ∧ val Q x < 1 := by
  obtain ⟨h₁,h₂⟩ := (position hx).1
  have hp : 0 < x := by linarith
  simp only [val,Q,map_add,map_sub,map_pow,map_mul,map_one,map_ofNat,Polynomial.aeval_X]
  constructor
  · have hq (i : ℕ) : x^i ≤ ((1:ℝ)/2)^i := pow_le_pow_left₀ hp.le h₂.le _
    linarith [hq 2,hq 4,hq 7,pow_pos hp 3,pow_pos hp 5,pow_pos hp 6]
  · have h₃ : 2*x^3 < x^2 := by nlinarith [mul_lt_mul_of_pos_right h₂ (pow_pos hp 2)]
    have h₄ : x^5+x^6 ≤ x^4 := by
      have hh : x+x^2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh (pow_pos hp 4).le]
    linarith [pow_pos hp 7]

def Failure (x : ℝ) : Prop :=
  x ∈ Set.Ioo (1/4 : ℝ) (1/2) ∧ x ∈ Set.Ioo eps (1-eps) ∧
  val Q x ∈ Set.Ioo (0:ℝ) 1 ∧
  rate {(x,val Q x)} ≤ cap x - eps ∧
  ∀ Z : Region, Whole Z → (x,val Q x) ∈ Z → cap x + eps ≤ rate Z

theorem failure_in_window (hx : x ∈ Set.Ioo left right) (ht : Faithful x) :
    Failure x := by
  obtain ⟨ha,hb,hc,hd⟩ := position hx
  refine ⟨ha,hb,graph_range hx,?_,fun _ hz he => hd.trans (whole_gap ht hz he)⟩
  rw [point_rate ht]
  linarith

end WordComponents
