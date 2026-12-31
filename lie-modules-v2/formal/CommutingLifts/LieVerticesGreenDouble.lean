module
public import CommutingLifts.LieVerticesBundleNatural
public import CommutingLifts.LieVerticesBoxAction

/-!
# Splitting a disjoint union of two complexes in arbitrary coordinates.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {X Y Z K : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {d : Matrix X X K} {e : Matrix Y Y K} {D : Matrix Z Z K}

structure Double (D : Matrix Z Z K) (d : Matrix X X K) (e : Matrix Y Y K) where
  key : X ⊕ Y ≃ Z
  entries : ∀ i j, D (key i) (key j) = Box.blocks d e i j
  sq : D * D = 0
  first : d * d = 0
  second : e * e = 0

namespace Double

variable (a : Double D d e)

local notation "H" x => Homology (lin x)

def split : (Z → K) ≃ₗ[K] (X → K) × (Y → K) where
  toFun v := (fun x => v (a.key (.inl x)),fun y => v (a.key (.inr y)))
  invFun u z := Sum.elim u.1 u.2 (a.key.symm z)
  left_inv v := by
    funext z
    obtain ⟨x,rfl⟩ := a.key.surjective z
    dsimp only
    rw [a.key.symm_apply_apply]
    cases x <;> rfl
  right_inv u := by
    apply Prod.ext
    · funext x
      exact congrArg (Sum.elim u.1 u.2) (a.key.symm_apply_apply (.inl x))
    · funext y
      exact congrArg (Sum.elim u.1 u.2) (a.key.symm_apply_apply (.inr y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal {A : Matrix Z Z K} {b : Matrix X X K} {c : Matrix Y Y K}
    (h : ∀ i j, A (a.key i) (a.key j) = Box.blocks b c i j) (v : Z → K) :
    a.split (lin A v) = (lin b (a.split v).1,lin c (a.split v).2) := by
  apply Prod.ext
  · funext x
    change (∑ z, A (a.key (.inl x)) z * v z) = ∑ u, b x u * v (a.key (.inl u))
    rw [← a.key.sum_comp,Fintype.sum_sum_type]
    simp only [h,Box.blocks,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.zero_apply,
      zero_mul,Finset.sum_const_zero,add_zero]
  · funext y
    change (∑ z, A (a.key (.inr y)) z * v z) = ∑ u, c y u * v (a.key (.inr u))
    rw [← a.key.sum_comp,Fintype.sum_sum_type]
    simp only [h,Box.blocks,fromBlocks_apply₂₂,fromBlocks_apply₂₁,Matrix.zero_apply,
      zero_mul,Finset.sum_const_zero,zero_add]

theorem diff (v : Z → K) :
    a.split (lin D v) = (lin d (a.split v).1,lin e (a.split v).2) :=
  a.diagonal a.entries v

theorem closed {v : Z → K} : lin D v = 0 ↔
    lin d (a.split v).1 = 0 ∧ lin e (a.split v).2 = 0 := by
  rw [← a.split.injective.eq_iff,map_zero,a.diff]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

end Double
end Green

end LieVertices

end
end CommutingLifts
