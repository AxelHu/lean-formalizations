module
public import TriplePrice.NewtonGain
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Positivity

/-!
# The two transitions in the exponent

The cost of the linear correction in the integral basis and the excess
cost of the long digit at the pivot are exactly the same real number.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

variable {p e e' : ℕ} {c c' d d' a b : ℝ}


def A (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
def B (p : ℕ) : ℝ := A p / p
def C (p : ℕ) : ℝ := B p / p

theorem p_real (hp : 2 ≤ p) : 2 ≤ (p : ℝ) := by exact_mod_cast hp
theorem p_pos (hp : 2 ≤ p) : 0 < (p : ℝ) := by linarith [p_real hp]

theorem levels_pos (hp : 2 ≤ p) : 0 < A p ∧ 0 < B p ∧ 0 < C p := by
  have h : 0 < A p := div_pos zero_lt_one (by linarith [p_real hp])
  have h' : 0 < B p := div_pos h (p_pos hp)
  exact ⟨h,h',div_pos h' (p_pos hp)⟩

theorem levels_mul (hp : 2 ≤ p) :
    A p * (p-1 : ℝ) = 1 ∧ B p * p = A p ∧ C p * p = B p :=
  ⟨div_mul_cancel₀ _ (by linarith [p_real hp]), div_mul_cancel₀ _ (p_pos hp).ne',
    div_mul_cancel₀ _ (p_pos hp).ne'⟩

theorem level_gaps (hp : 3 ≤ p) : 3*B p ≤ A p ∧ 3*C p ≤ B p := by
  have hr : 3 ≤ (p : ℝ) := by exact_mod_cast hp
  have ht : 2 ≤ p := by omega
  obtain ⟨_,hb,hc⟩ := levels_mul ht
  obtain ⟨_,hb',hc'⟩ := levels_pos ht
  constructor
  · linarith [mul_le_mul_of_nonneg_left hr hb'.le]
  · linarith [mul_le_mul_of_nonneg_left hr hc'.le]

def linearCost (p e : ℕ) := ((e : ℝ)-2)/p^2 + B p - A p
def activeTwo (p e : ℕ) (c : ℝ) := c + ((e : ℝ)-2)/p^2

theorem scale_identity (hp : 2 ≤ p) : (A p-B p)*(p:ℝ)^2 = p := by
  obtain ⟨ha,hb,_⟩ := levels_mul hp
  calc
    _ = (A p * p - B p * p) * p := by ring
    _ = _ := by rw [hb, ← mul_sub_one, ha, one_mul]

theorem scaled_cost (hp : 2 ≤ p) (e : ℕ) :
    linearCost p e * (p:ℝ)^2 = e - ((p : ℝ)+2) := by
  unfold linearCost
  rw [sub_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (p_pos hp).ne')]
  linarith only [scale_identity hp]

theorem pivot_cost (p e : ℕ) :
    activeTwo p e (B p / 2) - (A p - B p / 2) = linearCost p e := by
  unfold activeTwo linearCost
  ring

theorem sign_cost (hp : 2 ≤ p) (e : ℕ) :
    (0 ≤ linearCost p e ↔ p+2 ≤ e) ∧
    (linearCost p e = 0 ↔ e = p+2) ∧
    (linearCost p e < 0 ↔ e < p+2) := by
  have hd := pow_pos (p_pos hp) 2
  have hs : linearCost p e * (p:ℝ)^2 = (e : ℝ) - ↑(p+2) := by
    rw [scaled_cost hp, Nat.cast_add, Nat.cast_ofNat]
  have h : 0 ≤ linearCost p e ↔ p+2 ≤ e := by
    rw [← mul_le_mul_iff_left₀ hd, zero_mul, hs, sub_nonneg, Nat.cast_le]
  refine ⟨h, ?_, ?_⟩
  · rw [← mul_left_inj' hd.ne', zero_mul, hs, sub_eq_zero, Nat.cast_inj]
  · rw [← not_le, h, not_le]

/-- The active weight of the digit on the left of a kink. We only use
the upper endpoint of its interval. This includes the final digit. -/
def Active (p e : ℕ) (c d : ℝ) :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ e ∧ c * p^(j-1) ≤ A p ∧
    d = c + ((e:ℝ)-j)/p^j

theorem active_le (hp : 2 ≤ p) (hd : Active p e c d) : c ≤ d := by
  obtain ⟨j,_,hj,_,rfl⟩ := hd
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj))
    (pow_pos (p_pos hp) j).le)

end TriplePrice.Charged
