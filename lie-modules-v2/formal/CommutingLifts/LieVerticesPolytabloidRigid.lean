module

public import CommutingLifts.LieVerticesPolytabloidReverse
public import Mathlib.Tactic.Ring

/-!
# Rigidity of common tabloids by a quadratic identity
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

private theorem row_sum {r : Sn n} (hr : r ∈ t.rowGroup) :
    ∑ x, (t.len x : ℤ) * t.col (r x) = ∑ x, (t.len x : ℤ) * t.col x := by
  rw [← Equiv.sum_comp r (fun x => (t.len x : ℤ) * t.col x)]
  exact sum_congr rfl fun x _ => by rw [show t.len (r x) = t.len x from congrArg t.width (hr x)]

/-- If a column permutation realizes a tabloid of the reversed filling,
the new row lengths have the same scalar product with the original ones
as the original lengths have with themselves. -/
private theorem mixed_sum (c : t.colGroup) {r : Sn n} (hr : r ∈ t.rowGroup)
    (hc : ∀ x, t.col (t.reverse (c.val x)) = t.col (r x)) :
    ∑ x, (t.len x : ℤ) * t.len (c.val x) = ∑ x, (t.len x : ℤ) ^ 2 := by
  have hl (x : Letter n) : (t.len (c.val x) : ℤ) =
      t.col x + (t.col (r x) : ℤ) + 1 := by
    rw [t.len_eq (c.val x), c.property x, hc x]
    simp
  have hx (x : Letter n) : (t.len x : ℤ) =
      t.col x + (t.col (t.reverse x) : ℤ) + 1 := by
    conv => lhs; rw [t.len_eq x]
    simp
  calc
    _ = ∑ x, (t.len x : ℤ) * (t.col x + (t.col (r x) : ℤ) + 1) :=
      sum_congr rfl fun x _ => congrArg ((t.len x : ℤ) * ·) (hl x)
    _ = ∑ x, (t.len x : ℤ) * (t.col x + (t.col (t.reverse x) : ℤ) + 1) := by
      simp only [mul_add, sum_add_distrib, t.row_sum hr, t.row_sum t.reverse_mem]
    _ = _ := sum_congr rfl fun x _ => by rw [← hx x, pow_two]

theorem common_equal (c d : t.colGroup)
    (h : t.tab (t.reverse * d.val) = t.tab c.val) : c ∈ t.equalGroup := by
  let r := (t.reverse * d.val)⁻¹ * c.val
  have hr : r ∈ t.rowGroup := (t.tab_eq _ _).mp h
  have hc (x : Letter n) : t.col (t.reverse (c.val x)) = t.col (r x) := by
    have hi : t.reverse⁻¹ = t.reverse := inv_eq_of_mul_eq_one_left t.reverse_mul
    have hd : d.val⁻¹ ∈ t.colGroup := d⁻¹.property
    unfold r
    rw [mul_inv_rev, hi, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hd]
  have hzero : ∑ x, ((t.len x : ℤ) - t.len (c.val x)) ^ 2 = 0 := by
    calc
      _ = ∑ x, ((t.len x : ℤ) ^ 2 + (t.len (c.val x) : ℤ) ^ 2 -
          2 * ((t.len x : ℤ) * t.len (c.val x))) := sum_congr rfl fun x _ => by ring
      _ = 0 := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, t.mixed_sum c hr hc,
          Equiv.sum_comp c.val (fun x => (t.len x : ℤ) ^ 2), two_mul, sub_self]
  intro x
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero x (mem_univ x)
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact Nat.cast_injective (R := ℤ) he.symm

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
