module
public import TriplePrice.DigitGap

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset

variable {p e : ℕ} {β x y t : ℝ}

def decay (β x : ℝ) := Real.exp (-β*x)
def digitSum (p : ℕ) (β x : ℝ) := series p (decay β x)
def digitLog (p : ℕ) (β x : ℝ) := Real.log (digitSum p β x)

theorem decay_pos (β x : ℝ) : 0 < decay β x := Real.exp_pos _
theorem decay_lt (hβ : 0 < β) (h : x < y) : decay β y < decay β x :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos hβ))

theorem decay_add (β x y : ℝ) : decay β (x+y) = decay β x * decay β y := by
  rw [decay,mul_add,Real.exp_add]
  rfl

theorem digitSum_pos (hp : 2 ≤ p) (β x : ℝ) : 0 < digitSum p β x :=
  series_pos hp (decay_pos ..)

theorem digitSum_eq (p : ℕ) (β x : ℝ) :
    digitSum p β x = ∑ i ∈ range p, Real.exp (-β*x*i) := by
  unfold digitSum series decay
  apply sum_congr rfl
  intro i _
  rw [← Real.exp_natCast_mul,mul_comm]

theorem transfer_bound (hp : 2 ≤ p) (hβ : 0 < β) (ht : 0 < t) (hle : x+t < y) :
    0 < (decay β x - decay β (y-t))*(1-decay β t) ∧
    (decay β x - decay β (y-t))*(1-decay β t) ≤
      digitSum p β x * digitSum p β y - digitSum p β (x+t) * digitSum p β (y-t) := by
  have h := decay_lt hβ (show x < y-t by linarith)
  have h₁ : decay β t < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) ht)
  refine ⟨mul_pos (sub_pos.mpr h) (sub_pos.mpr h₁),?_⟩
  have hl := spread_lower hp (decay_pos _ _).le h.le (decay_pos _ _).le h₁.le
  rwa [spread,← decay_add,← decay_add,sub_add_cancel] at hl

theorem log_transfer (hp : 2 ≤ p) (hβ : 0 < β) (ht : 0 < t) (hle : x+t < y) :
    digitLog p β (x+t) + digitLog p β (y-t) < digitLog p β x + digitLog p β y := by
  obtain ⟨hl,hr⟩ := transfer_bound hp hβ ht hle
  unfold digitLog
  rw [← Real.log_mul (digitSum_pos hp ..).ne' (digitSum_pos hp ..).ne',
    ← Real.log_mul (digitSum_pos hp ..).ne' (digitSum_pos hp ..).ne']
  exact Real.log_lt_log (mul_pos (digitSum_pos hp ..) (digitSum_pos hp ..))
    (sub_pos.mp (hl.trans_le hr))

/-- Gap per repeated block. At p = 2 the lower bound is an equality. -/
theorem copied_gap (hp : 2 ≤ p) (hβ : 0 < β) :
    let δ := decay β (B p) * (1-decay β (A p-B p))^2
    0 < δ ∧ δ ≤ digitSum p β (B p)*digitSum p β (2*A p-B p) - digitSum p β (A p)^2 := by
  have hg : 0 < A p-B p := by
    apply (mul_pos_iff_of_pos_right (pow_pos (p_pos hp) 2)).mp
    rw [scale_identity hp]
    exact p_pos hp
  have h := transfer_bound (y := 2*A p-B p) (x := B p) hp hβ hg (by linarith)
  rw [show 2*A p-B p-(A p-B p)=A p by ring,add_sub_cancel,← sq] at h
  have he : decay β (B p) - decay β (A p) = decay β (B p)*(1-decay β (A p-B p)) := by
    rw [mul_sub,mul_one,← decay_add,add_sub_cancel]
  rw [he,mul_assoc,← sq] at h
  exact h

end TriplePrice.Charged
