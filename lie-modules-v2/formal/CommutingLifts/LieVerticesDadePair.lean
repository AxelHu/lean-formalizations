module
public import CommutingLifts.LieVerticesMarksSlope

/-!
# Permutation models of the augmentation kernel and its dual
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

def weight : X ⊕ Unit → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)

def aug (X K : Type) [Field K] : Matrix (X ⊕ Unit) (X ⊕ Unit) K :=
  Matrix.of fun i j => match i,j with
    | Sum.inr _, Sum.inl _ => 1
    | _,_ => 0

omit [Fintype X] in
theorem aug_step : Step weight (aug X K) := by
  rintro (i|i) (j|j) h <;> first | rfl | exact (h rfl).elim

theorem aug_square : aug X K * aug X K = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  rintro (k|k) _ <;> cases i <;> cases j <;> simp [aug]

omit [Fintype X] in
theorem aug_rotate (g : G) (i j : X ⊕ Unit) :
    aug X K (g • i) (g • j) = aug X K i j := by
  cases i <;> cases j <;> rfl

def direct (G K X : Type) [Group G] [Field K] [Fintype X] [MulAction G X] :
    Box.System G K (X ⊕ Unit) where
  w := weight
  d := aug X K
  hw := by rintro _ (_|_) <;> rfl
  hd := aug_rotate
  step := aug_step
  square := aug_square

def reverse (G K X : Type) [Group G] [Field K] [Fintype X] [MulAction G X] :
    Box.System G K (X ⊕ Unit) where
  w i := -weight i
  d := (aug X K)ᵀ
  hw := by rintro _ (_|_) <;> rfl
  hd g i j := aug_rotate g j i
  step := Morse.Matching.transpose_step aug_step
  square := Morse.Matching.transpose_sq aug_square

def pivot (x : X) (K : Type) [Field K] : Morse.Matching weight (aug X K) 1 where
  up i := i = Sum.inl x
  low _ := Sum.inr ()
  inj := fun i j _ => Subtype.ext (i.property.trans j.property.symm)
  apart _ := Sum.inr_ne_inl
  lead i := by rw [i.property]; exact one_ne_zero
  height _ := 0
  triangular i j _ := Or.inl (Subtype.ext (i.property.trans j.property.symm))
  degree := by
    rintro (i|⟨⟩) _ h
    · rfl
    · exact (h ⟨Sum.inl x,rfl⟩ rfl).elim

def empty (X K : Type) [Field K] [IsEmpty X] : Morse.Matching weight (aug X K) 0 where
  up _ := False
  low _ := Sum.inr ()
  inj i := i.property.elim
  apart i := i.property.elim
  lead i := i.property.elim
  height _ := 0
  triangular i := i.property.elim
  degree := by rintro (i|i) _ _; exact isEmptyElim i; rfl

end Dade

end LieVertices

end
end CommutingLifts
