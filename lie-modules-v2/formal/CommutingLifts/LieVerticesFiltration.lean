module
public import CommutingLifts.LieVerticesMatrixLift

/-!
# Triangular filtration on an endomorphism complex and both signed differentials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module

namespace Cancellation

variable {X K : Type} [Field K]

local notation "M" => Matrix X X K

def Bounded (w : X → ℤ) (k : ℤ) (x : Matrix X X K) :=
  ∀ i j, k < w i - w j → x i j = 0

def Low (w : X → ℤ) (k : ℤ) : End K M where
  toFun x := Matrix.of fun i j => if w i - w j ≤ k then x i j else 0
  map_add' x y := by
    ext i j
    rw [Matrix.of_apply,Matrix.add_apply,Matrix.add_apply,Matrix.of_apply,Matrix.of_apply]
    split <;> simp
  map_smul' r x := by
    ext i j
    rw [Matrix.of_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.of_apply,RingHom.id_apply]
    split <;> simp

variable {w : X → ℤ} {k : ℤ} {d x y : Matrix X X K}

theorem low_entry (w : X → ℤ) (k : ℤ) (x : M) (i j : X) :
    Low w k x i j = if w i - w j ≤ k then x i j else 0 := rfl

theorem low_bound (w : X → ℤ) (k : ℤ) (x : M) : Bounded w k (Low w k x) := by
  intro i j h
  rw [low_entry,ite_eq_right (not_le.mpr h)]

theorem Bounded.low_eq (hx : Bounded w k x) : Low w k x = x := by
  ext i j
  rw [low_entry]
  split
  · rfl
  · next h => exact (hx _ _ (not_le.mp h)).symm

theorem Bounded.sub (hx : Bounded w k x) (hy : Bounded w k y) : Bounded w k (x-y) := by
  intro i j h
  rw [Matrix.sub_apply,hx _ _ h,hy _ _ h,sub_zero]

def Step (w : X → ℤ) (d : M) := ∀ i j, w i + 1 ≠ w j → d i j = 0

variable [Fintype X]

def diff (d : M) (s : K) : End K M where
  toFun x := d*x + s • (x*d)
  map_add' x y := by rw [mul_add,add_mul,smul_add,add_add_add_comm]
  map_smul' r x := by
    rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply,smul_add,smul_comm s r]

theorem diff_eq (d : M) (s : K) (x : M) :
    diff d s x = d*x + s • (x*d) := rfl

theorem diff_zero (hd : d*d = 0) (s : K) (x : M) :
    diff d s (diff d (-s) x) = 0 := by
  rw [diff_eq,diff_eq,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc d d,
    mul_assoc x d d,hd,zero_mul,mul_zero,smul_zero,add_zero,zero_add,mul_assoc d x d,
    neg_smul,neg_add_cancel]

theorem diff_reverse (hd : d*d = 0) (s : K) (x : M) :
    diff d (-s) (diff d s x) = 0 := by simpa only [neg_neg] using diff_zero hd (-s) x

theorem Step.low_left (hd : Step w d) (k : ℤ) (x : M) :
    Low w k (d*x) = d * Low w (k+1) x := by
  ext i j
  rw [low_entry,Matrix.mul_apply,Matrix.mul_apply]
  split
  · next h =>
    apply sum_congr rfl
    intro b _
    rw [low_entry]
    by_cases hb : w i + 1 = w b
    · rw [ite_eq_left (by omega)]
    · rw [hd i b hb,zero_mul,zero_mul]
  · next h =>
    symm
    apply sum_eq_zero
    intro b _
    rw [low_entry]
    by_cases hb : w i + 1 = w b
    · rw [ite_eq_right (by omega),mul_zero]
    · rw [hd i b hb,zero_mul]

theorem Step.low_right (hd : Step w d) (k : ℤ) (x : M) :
    Low w k (x*d) = Low w (k+1) x * d := by
  ext i j
  rw [low_entry,Matrix.mul_apply,Matrix.mul_apply]
  split
  · next h =>
    apply sum_congr rfl
    intro b _
    rw [low_entry]
    by_cases hb : w b + 1 = w j
    · rw [ite_eq_left (by omega)]
    · rw [hd b j hb,mul_zero,mul_zero]
  · next h =>
    symm
    apply sum_eq_zero
    intro b _
    rw [low_entry]
    by_cases hb : w b + 1 = w j
    · rw [ite_eq_right (by omega),zero_mul]
    · rw [hd b j hb,mul_zero]

theorem Step.low_diff (hd : Step w d) (k : ℤ) (s : K) (x : M) :
    Low w k (diff d s x) = diff d s (Low w (k+1) x) := by
  rw [diff_eq,map_add,map_smul,hd.low_left,hd.low_right,diff_eq]

theorem Step.lower (hd : Step w d) (s : K) (hx : Bounded w k x) :
    Bounded w (k-1) (diff d s x) := by
  have hu := low_bound w (k-1) (diff d s x)
  rwa [hd.low_diff,sub_add_cancel,hx.low_eq] at hu

end Cancellation

end LieVertices

end
end CommutingLifts
