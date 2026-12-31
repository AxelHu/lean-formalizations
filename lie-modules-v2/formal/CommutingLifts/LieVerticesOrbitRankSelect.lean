module
public import CommutingLifts.LieVerticesOrbitRankNullity

/-!
# Projection onto the layers of opposite parity.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction
namespace OrbitRank

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    {w : X → ℤ} {n : ℤ} {d : Matrix X X K}

variable (K w n)

omit [Fintype X] [DecidableEq X] in
def opp (i : X) : Prop := (-1 : ℚ) ^ w i ≠ (-1 : ℚ) ^ n

def select : End K (X → K) where
  toFun x i := if opp w n i then x i else 0
  map_add' x y := by ext i; by_cases h : opp w n i <;> simp [h]
  map_smul' r x := by ext i; by_cases h : opp w n i <;> simp [h]

omit [Fintype X] [DecidableEq X] in
theorem select_proj (v : X → K) : select K w n (select K w n v) = select K w n v := by
  ext i
  change (if opp w n i then (if opp w n i then v i else 0) else 0) = _
  by_cases hi : opp w n i <;> simp [select, hi]

omit [DecidableEq X] in
theorem select_rank :
    finrank K (LinearMap.range (select K w n)) = Fintype.card {i // opp w n i} := by
  let r : (X → K) →ₗ[K] ({i // opp w n i} → K) :=
    { toFun := fun v i => v i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := r.comp (LinearMap.range (select K w n)).subtype
  have bij : Function.Bijective e := by
    constructor
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
      apply Subtype.ext
      funext i
      by_cases hi : opp w n i
      · exact congrFun h ⟨i,hi⟩
      · exact (ite_eq_right hi : (if opp w n i then x i else 0) = 0).trans (ite_eq_right hi).symm
    · intro y
      let v : X → K := fun i => if h : opp w n i then y ⟨i,h⟩ else 0
      refine ⟨⟨_,v,rfl⟩,?_⟩
      funext i
      change (if opp w n i.val then v i.val else 0) = y i
      simp [v,i.property]
  rw [(LinearEquiv.ofBijective e bij).finrank_eq, finrank_pi]

theorem signs (m : ℤ) (hne : (-1 : ℚ) ^ m ≠ (-1 : ℚ) ^ n) :
    (-1 : ℚ) ^ m = -((-1 : ℚ) ^ n) := by
  have h (k : ℤ) : ((-1 : ℚ) ^ k)^2 = 1 := by
    rw [sq, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((h m).trans (h n).symm)).resolve_left hne

end OrbitRank

end LieVertices

end
end CommutingLifts
