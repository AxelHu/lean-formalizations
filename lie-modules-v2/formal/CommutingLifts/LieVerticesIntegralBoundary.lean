module
public import CommutingLifts.LieVerticesSeamSigns
public import CommutingLifts.LieVerticesComplementFlags
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The integral relative boundary and its scalar extensions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral

variable {D : Type} [PartialOrder D] {l m r : D}

/-- Row x, column y means deleting one internal vertex of y. -/
def coefficient (x y : Chain l r) : ℤ :=
  if h : Adds x.val y.val then (-1) ^ position x.val h.choose else 0

theorem rat (x y : Chain l r) :
    (coefficient x y : ℚ) = incidence ℚ y.val x.val := by
  unfold coefficient incidence
  split_ifs <;> simp

theorem nonzero {x y : Chain l r} (h : coefficient x y ≠ 0) : Adds x.val y.val := by
  by_contra hn
  simp [coefficient,hn] at h

theorem unit {x y : Chain l r} (h : Adds x.val y.val) : IsUnit (coefficient x y) := by
  rw [coefficient,dite_eq_left h]
  exact (isUnit_one.neg).pow _

theorem tensor (x u : Chain l m) (y v : Chain m r) :
    coefficient (Cut.concat x y) (Cut.concat u v) =
      (if y = v then coefficient x u else 0) +
      (if x = u then (-1 : ℤ) ^ (x.val.card-1) * coefficient y v else 0) := by
  apply Int.cast_injective (α := ℚ)
  rw [rat,Cut.incidence_concat]
  simp only [Int.cast_add,apply_ite (Int.cast : ℤ → ℚ),Int.cast_zero,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,rat,Cut.parity]

variable [Fintype D]

theorem cancel (x y : Chain l r) :
    ∑ z, coefficient x z * coefficient z y = 0 := by
  apply Int.cast_injective (α := ℚ)
  have h := congrArg (fun u : Matrix (Chain l r) (Chain l r) ℚ => u y x) (square ℚ l r)
  change ∑ z : Chain l r, incidence ℚ y.val z.val * incidence ℚ z.val x.val = 0 at h
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero,rat,mul_comm] using h

variable (R : Type) [CommRing R]

def boundary (l r : D) : Matrix (Chain l r) (Chain l r) R :=
  Matrix.of fun x y => (coefficient x y : R)

def d (l r : D) : Module.End R (Chain l r → R) := (boundary R l r).mulVecLin

theorem d_apply (v : Chain l r → R) (x : Chain l r) :
    d R l r v x = ∑ y, (coefficient x y : R) * v y := rfl

theorem boundary_sq (l r : D) : boundary R l r * boundary R l r = 0 := by
  ext x y
  have h := congrArg (Int.cast : ℤ → R) (cancel x y)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at h
  exact h

theorem d_sq (v : Chain l r → R) : d R l r (d R l r v) = 0 := by
  rw [d,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
    boundary_sq,Matrix.zero_mulVec]

end Flags.Integral

end LieVertices

end
end CommutingLifts
