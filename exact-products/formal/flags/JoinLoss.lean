import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Logarithmic exterior norms of linear or homogeneous products. Joins
are charged against the whole remaining suffix. The only inputs to
this calculation are submultiplicativity and normalization.
-/

noncomputable section
namespace FlagRecovery.Block

structure Weight (M : Type*) [Monoid M] where
  log : M → ℝ
  unit : log 1 = 0
  subadd : ∀ x y, log (x*y) ≤ log x + log y

namespace Weight
variable {M : Type*} [Monoid M] (w : Weight M)

def loss (x y : M) := w.log x + w.log y - w.log (x*y)

theorem nonneg (x y : M) : 0 ≤ w.loss x y := sub_nonneg.mpr (w.subadd x y)

theorem one_right (x : M) : w.loss x 1 = 0 := by
  simp [loss, w.unit]

theorem cocycle (x y z : M) :
    w.loss (x*y) z + w.loss x y = w.loss x (y*z) + w.loss y z := by
  simp only [loss, mul_assoc]
  linarith

/-- The total charge with an arbitrary additional suffix. -/
def charges : List M → M → ℝ
  | [], _ => 0
  | x :: l, z => w.loss x (l.prod*z) + charges l z

theorem charges_nonneg (l : List M) (z : M) : 0 ≤ w.charges l z := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact add_nonneg (w.nonneg _ _) ih

theorem telescope (l : List M) (z : M) :
    w.charges l z = (l.map w.log).sum + w.log z - w.log (l.prod*z) := by
  induction l with
  | nil => simp [charges]
  | cons x l ih =>
    rw [charges, ih, loss, List.map_cons, List.sum_cons, List.prod_cons, mul_assoc]
    linarith

theorem append (l r : List M) (z : M) :
    w.charges (l ++ r) z = w.charges l (r.prod*z) + w.charges r z := by
  simp only [telescope, List.map_append, List.sum_append, List.prod_append, mul_assoc]
  linarith

theorem end_charges (l : List M) :
    w.charges l 1 = (l.map w.log).sum - w.log l.prod := by
  rw [telescope, w.unit, add_zero, mul_one]

/-- The connection estimate is needed only for the linear action. -/
theorem connected {x b z : M} {c : ℝ}
    (join : w.log x + w.log z - c ≤ w.log (x*b*z)) :
    w.loss x (b*z) ≤ w.log b + c := by
  rw [mul_assoc] at join
  unfold loss
  linarith only [join, w.subadd b z]

/-- Eliminate the homogeneous loss in favour of one of the two
diagonal exterior powers. The same choice is made for the whole list. -/
theorem dominate (u : Weight M) (above : ∀ x, w.log x ≤ u.log x)
    (l : List M) :
    u.charges l 1 ≤ w.charges l 1 +
      (l.map fun x => u.log x - w.log x).sum := by
  have diff : (l.map fun x => u.log x - w.log x).sum =
      (l.map u.log).sum - (l.map w.log).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      linarith
  rw [u.end_charges, w.end_charges, diff]
  linarith only [above l.prod]

end Weight

variable {G : Type*} [Group G]

/-- Even a failed connector has cost independent of the suffix. -/
theorem inverse_bound (w : Weight G) (x z : G) :
    w.loss x z ≤ w.log x + w.log x⁻¹ := by
  have h := w.subadd x⁻¹ (x*z)
  rw [inv_mul_cancel_left] at h
  unfold Weight.loss
  linarith only [h]

end FlagRecovery.Block
