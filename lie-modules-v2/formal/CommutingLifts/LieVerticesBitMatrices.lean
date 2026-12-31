module
public import CommutingLifts.LieVerticesBitColumns

/-!
# Binary matrices with numerals for operation certificates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

def diag (d : ℕ) : ℕ := stripe (d+1) d

theorem stripe_bit {d n i j : ℕ} (hi : i < n) (hj : j < d) :
    (stripe d n).testBit (i*d+j) = decide (j = 0) := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [zero_mul, zero_add, stripe, Nat.testBit_or, Nat.testBit_shiftLeft]
      apply Bool.eq_iff_iff.mpr
      simp [Nat.not_le.mpr hj, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [stripe, Nat.succ_mul, add_right_comm, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.add_sub_cancel, ih (by omega)]
      have hp : i*d+j+d ≠ 0 := by omega
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.or_eq_true, hp,
        decide_eq_true_eq, or_false, Bool.and_eq_true]
      omega

theorem stripe_stop (d n k : ℕ) (hd : 0 < d) (hk : n*d ≤ k) :
    (stripe d n).testBit k = false := by
  induction n generalizing k with
  | zero => simp [stripe]
  | succ n ih =>
    rw [Nat.succ_mul] at hk
    have hl := ih (k-d) (by omega)
    rw [stripe, Nat.testBit_or, Nat.testBit_shiftLeft, hl]
    simp [show (1 : ℕ).testBit k = false from Bool.eq_false_iff.mpr fun e => by
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp e
      omega]

abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

def block (K : Type) [Field K] (d m : ℕ) : Mat K d :=
  Matrix.diagonal fun i => if i.val < m then 1 else 0

theorem block_bits (K : Type) [Field K] (d m : ℕ) (i j : Fin d) :
    (if (stripe (d+1) m).testBit (i.val*d+j.val) then (1 : K) else 0) =
      block K d m i j := by
  rw [block, Matrix.diagonal_apply]
  by_cases h : i.val ≤ j.val
  · rw [show i.val*d+j.val = i.val*(d+1)+(j.val-i.val) by rw [mul_add, mul_one]; omega]
    by_cases hi : i.val < m
    · rw [stripe_bit hi (by omega)]
      simp [hi, show j.val - i.val = 0 ↔ i = j by omega]
    · rw [stripe_stop _ _ _ (by omega) (le_trans
        (Nat.mul_le_mul_right (d+1) (le_of_not_gt hi)) (Nat.le_add_right _ _))]
      simp [hi]
  · rw [show i.val*d+j.val = (i.val-1)*(d+1)+(d+1+j.val-i.val) by
      rw [Nat.sub_mul, one_mul, mul_add, mul_one]
      have := Nat.le_mul_of_pos_left d (show 0 < i.val by omega)
      omega, ite_eq_right (show i ≠ j by omega)]
    by_cases hi : i.val - 1 < m
    · rw [stripe_bit hi (by omega)]
      simp [show d+1+j.val-i.val ≠ 0 by omega]
    · rw [stripe_stop _ _ _ (by omega) (le_trans
        (Nat.mul_le_mul_right (d+1) (le_of_not_gt hi)) (Nat.le_add_right _ _))]
      rfl

/-- Instruction set for square matrices of size d. -/
structure Ops (α : Type) where
  zero : α
  one : ℕ → α
  mask : ℕ → ℕ → α
  plus : α → α → α
  neg : α → α
  term : ℕ → ℕ → α → α → α

def Ops.part {α : Type} (o : Ops α) (d : ℕ) (a b : α) : ℕ → α
  | 0 => o.zero
  | k+1 => o.plus (o.part d a b k) (o.term d k a b)

def Ops.mul {α : Type} (o : Ops α) (d : ℕ) (a b : α) := o.part d a b d

structure Realizes (K : Type) [Field K] {α : Type} (o : Ops α) (d : ℕ) where
  read : α → Mat K d
  zero : read o.zero = 0
  one : read (o.one d) = 1
  mask (m : ℕ) : read (o.mask d m) = block K d m
  plus (a b : α) : read (o.plus a b) = read a + read b
  neg (a : α) : read (o.neg a) = - read a
  term (i j k : Fin d) (a b : α) : read (o.term d k.val a b) i j = read a i k * read b k j

theorem Realizes.mul {K : Type} [Field K] {α : Type} {o : Ops α} {d : ℕ}
    (r : Realizes K o d) (a b : α) : r.read (o.mul d a b) = r.read a * r.read b := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  have h (m : ℕ) : r.read (o.part d a b m) i j =
      ∑ k ∈ range m, r.read (o.term d k a b) i j := by
    induction m with
    | zero => simp [Ops.part, r.zero]
    | succ m ih => rw [Ops.part, r.plus, Matrix.add_apply, ih, sum_range_succ]
  rw [Ops.mul, h, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => r.term i j k a b

def binary : Ops ℕ where
  zero := 0
  one := diag
  mask d m := stripe (d+1) m
  plus a b := a ^^^ b
  neg a := a
  term := outer

def digit (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

variable (K : Type) [Field K] [CharP K 2]

theorem digit_sum (a b : Bool) : digit K (a ^^ b) = digit K a + digit K b := by
  have h := CharP.cast_eq_zero K 2
  norm_num at h
  cases a <;> cases b <;> simp [digit, one_add_one_eq_two, h]

def bits (d : ℕ) : Realizes K binary d where
  read a := Matrix.of fun i j => digit K (a.testBit (i.val*d+j.val))
  zero := by ext; simp [binary, digit]
  one := by
    ext i j
    have h := block_bits K d d i j
    simp only [block, Matrix.diagonal_apply, i.isLt, ite_true] at h
    rw [Matrix.one_apply]
    exact h
  mask m := by ext i j; exact block_bits K d m i j
  plus a b := by ext; simp [binary, Nat.testBit_xor, digit_sum]
  neg a := by
    ext i j
    have h := digit_sum K (a.testBit (i.val*d+j.val)) (a.testBit (i.val*d+j.val))
    simp only [Matrix.neg_apply, Matrix.of_apply]
    rw [eq_neg_iff_add_eq_zero]
    simp only [Bool.xor_self, show digit K false = 0 from rfl] at h
    exact h.symm
  term i j k a b := by
    simp only [binary, Matrix.of_apply, outer_bit]
    cases a.testBit (i.val*d+k.val) <;> cases b.testBit (k.val*d+j.val) <;> simp [digit]

end Packed

end LieVertices

end
end CommutingLifts
