module
public import CommutingLifts.LieVerticesBoxPin

/-!
# A signed contraction compatible with totalization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix
namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {w : X → ℤ} {u : Y → ℤ} {n m : ℤ} {d : Matrix X X K} {e : Matrix Y Y K}

/-- Diagonal sign for totalization. -/
def sign (w : X → ℤ) (K : Type) [Field K] :=
  Matrix.diagonal (fun i => (-1 : K) ^ w i)

omit [Fintype X] [DecidableEq X] in
theorem step_sign (w : X → ℤ) (K : Type) [Field K] {i j} (h : w i + 1 = w j) :
    (-1 : K) ^ w j = -((-1 : K) ^ w i) := by
  rw [← h,zpow_add₀ (neg_ne_zero.mpr one_ne_zero),zpow_one,mul_neg_one]

theorem sign_sq (w : X → ℤ) (K : Type) [Field K] :
    sign w K * sign w K = 1 := by
  unfold sign
  rw [diagonal_mul_diagonal]
  have h : (fun i => (-1 : K) ^ w i * (-1 : K) ^ w i) = fun _ : X => (1 : K) := by
    funext i
    rw [← mul_zpow,neg_mul_neg,one_mul,one_zpow]
  rw [h,diagonal_one]

theorem sign_commutes {b : Matrix X X K}
    (h : ∀ i j, w i ≠ w j → b i j = 0) :
    b * sign w K = sign w K * b := by
  ext i j
  rw [sign,mul_diagonal,diagonal_mul]
  by_cases he : w i = w j
  · rw [he,mul_comm]
  · rw [h i j he,mul_zero,zero_mul]

theorem sign_d (hd : Step w d) :
    d * sign w K + sign w K * d = 0 := by
  ext i j
  rw [Matrix.add_apply,sign,mul_diagonal,diagonal_mul,Matrix.zero_apply]
  by_cases he : w i + 1 = w j
  · rw [step_sign w K he,mul_neg,mul_comm,neg_add_cancel]
  · rw [hd i j he,mul_zero,zero_mul,add_zero]

theorem sign_h (a : Lift w d) :
    a.h * sign w K + sign w K * a.h = 0 := by
  ext i j
  rw [Matrix.add_apply,sign,mul_diagonal,diagonal_mul,Matrix.zero_apply]
  by_cases he : w i = w j + 1
  · rw [step_sign w K he.symm,neg_mul,mul_comm,add_neg_cancel]
  · rw [a.rises i j he,mul_zero,zero_mul,add_zero]

theorem normalized (hd : Step w d) (sq : d*d = 0) (hc : Concentrated w d n) :
    ∃ b h : Matrix X X K, Pin w d n b ∧
      b + (d*h + h*d) = 1 ∧ h * sign w K + sign w K * h = 0 := by
  obtain ⟨a⟩ := lifts hd sq
  refine ⟨a.r,a.h + a.h*a.q,a.pin hd sq hc,?_,?_⟩
  · exact a.homotopy sq
  · rw [add_mul,mul_add,add_add_add_comm,sign_h,zero_add,mul_assoc a.h,
      sign_commutes (a.q_same hd),← mul_assoc,← mul_assoc,← add_mul,sign_h,zero_mul]

end Box

end LieVertices

end
end CommutingLifts
