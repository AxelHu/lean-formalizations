import WindowRules
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.GCongr

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample Real

variable {Ω C : Type*} [Fintype Ω] {P : Law Ω} {letter : Ω → ℕ → C}
  {x r a : ℝ} {l n : ℕ} {ξ : Ω → ℕ → ℕ → ℂ}

/-- ξ denotes the already paired exponent. x scales linearly in the
    parameter. The first moment is the only decay assumption. -/
structure Memory (P : Law Ω) (letter : Ω → ℕ → C) (x r : ℝ)
    (ξ : Ω → ℕ → ℕ → ℂ) (l n : ℕ) : Prop where
  zero : ∀ y j, j < n → ξ y (l+j) 0 = 0
  reads : ∀ i b, i < n → i+b ≤ n →
    Reads letter (Ico i (i+b)) (fun y => ξ y (l+(n-1-i)) b)
  sup : ∀ y i b, i < n → i+b ≤ n → ‖ξ y (l+(n-1-i)) b‖ ≤ x
  change : ∀ i b, i+b < n →
    l1 P (fun y => ξ y (l+(n-1-i)) (b+1) - ξ y (l+(n-1-i)) b)
      ≤ 2*x*r^(3*(b+1))

def weights (ξ : Ω → ℕ → ℕ → ℂ) (y : Ω) (j b : ℕ) := Complex.exp (ξ y j b)

def smallRates (hx : 0 ≤ x) (hr : 0 < r) (ha : r < a) (ha' : a < 1) : Rates where
  H := 1+2*x
  u := 8*x
  r := r
  a := a
  base := by linarith
  jump := by positivity
  decay := hr
  lower := ha
  upper := ha'

theorem complexBound (h : x ≤ 1/2) {z : ℂ} (hz : ‖z‖ ≤ x) :
    ‖Complex.exp z‖ ≤ 1+2*x := by
  have he := Complex.norm_exp_sub_one_le (hz.trans (by linarith))
  have hn := norm_sub_norm_le (Complex.exp z) 1
  rw [norm_one] at hn
  linarith

theorem complexChange (h : x ≤ 1/2) {u v : ℂ} (hu : ‖u‖ ≤ x) (hv : ‖v‖ ≤ x) :
    ‖Complex.exp u - Complex.exp v‖ ≤ 4 * ‖u-v‖ := by
  have he : ‖u-v‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have eq : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u-v) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
  rw [eq, norm_mul]
  refine (mul_le_mul (show ‖Complex.exp v‖ ≤ 2 from
      (complexBound h hv).trans (by linarith)) (Complex.norm_exp_sub_one_le he)
      (norm_nonneg _) (by norm_num)).trans_eq ?_
  ring

theorem exponentiate (hx : 0 ≤ x) (h : x ≤ 1/2)
    (hr : 0 < r) (ha : r < a) (ha' : a < 1) (mem : Memory P letter x r ξ l n) :
    Rule (smallRates hx hr ha ha') P letter (weights ξ) l n := by
  constructor
  · intro y j hj
    rw [weights, mem.zero y j hj, Complex.exp_zero]
  · intro i b hi hb y z he
    exact congrArg Complex.exp (mem.reads i b hi hb y z he)
  · intro y i b hi hb
    exact complexBound h (mem.sup y i b hi hb)
  · intro y i b hb
    have h1 := mem.sup y i (b+1) (by omega) (by omega)
    have h2 := mem.sup y i b (by omega) (by omega)
    refine (complexChange h h1 h2).trans ?_
    change _ ≤ 8*x
    linarith [norm_sub_le (ξ y (l+(n-1-i)) (b+1)) (ξ y (l+(n-1-i)) b)]
  · intro i b hb
    have he := mul_le_mul_of_nonneg_left (mem.change i b hb) (by norm_num : (0:ℝ) ≤ 4)
    unfold l1 at *
    rw [← avg_mul] at he
    refine le_trans ?_ (he.trans_eq (show 4*(2*x*r^(3*(b+1)))=8*x*r^(3*(b+1)) by ring))
    exact avg_le P fun y => complexChange h
      (mem.sup y i (b+1) (by omega) (by omega)) (mem.sup y i b (by omega) (by omega))

end Scan

end FlagRecovery.Pressure
