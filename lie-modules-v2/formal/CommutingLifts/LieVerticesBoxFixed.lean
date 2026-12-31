module
public import CommutingLifts.LieVerticesBoxBlocks

/-!
# Products and mixed sums commute with passage to fixed cells
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction
namespace Box

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y]
    [Field K] (P : Subgroup G)

def pair : fixedPoints P X × fixedPoints P Y ≃ fixedPoints P (X × Y) where
  toFun a := ⟨(a.1.val,a.2.val),fun g => Prod.ext (a.1.property g) (a.2.property g)⟩
  invFun x := (⟨x.val.1,fun g => congrArg Prod.fst (x.property g)⟩,
    ⟨x.val.2,fun g => congrArg Prod.snd (x.property g)⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def left (x : fixedPoints P X) : fixedPoints P (X ⊕ Y) :=
  ⟨Sum.inl x.val,fun g => congrArg Sum.inl (x.property g)⟩

def right (y : fixedPoints P Y) : fixedPoints P (X ⊕ Y) :=
  ⟨Sum.inr y.val,fun g => congrArg Sum.inr (y.property g)⟩

def pieces : (fixedPoints P X ⊕ fixedPoints P Y) ≃ fixedPoints P (X ⊕ Y) :=
  Equiv.ofBijective (Sum.elim (left P) (right P)) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
      · have : Sum.inl a.val = (Sum.inr b.val : X ⊕ Y) := congrArg Subtype.val h
        contradiction
      · have : Sum.inr a.val = (Sum.inl b.val : X ⊕ Y) := congrArg Subtype.val h
        contradiction
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)))
    · rintro ⟨(a|b),h⟩
      · exact ⟨Sum.inl ⟨a,fun g => Sum.inl.inj (h g)⟩,rfl⟩
      · exact ⟨Sum.inr ⟨b,fun g => Sum.inr.inj (h g)⟩,rfl⟩)

variable [DecidableEq X] [DecidableEq Y]
  (w : X → ℤ) (d : Matrix X X K) (e : Matrix Y Y K)

theorem pair_entries (i j : fixedPoints P X × fixedPoints P Y) :
    restriction P (total w d e) (pair P i) (pair P j) =
      total (fun x : fixedPoints P X => w x.val) (restriction P d) (restriction P e) i j := by
  obtain ⟨i₁,j₁⟩ := i
  obtain ⟨k,l⟩ := j
  change total w d e (i₁.val,j₁.val) (k.val,l.val) = _
  simp only [total,Matrix.add_apply,kronecker_apply,sign,diagonal_apply,Matrix.one_apply,
    ← Subtype.ext_iff]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem pieces_entries (i j : fixedPoints P X ⊕ fixedPoints P Y) :
    restriction P (blocks d e) (pieces P i) (pieces P j) =
      blocks (restriction P d) (restriction P e) i j := by
  cases i <;> cases j <;> rfl

end Box

end LieVertices

end
end CommutingLifts
