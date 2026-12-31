module
public import CommutingLifts.LieVerticesBitMatrices

/-!
# Two-sided certificates for exact ranks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

variable {K : Type} [Field K] {d m : ℕ}

theorem block_rank (K : Type) [Field K] (h : m ≤ d) : (block K d m).rank = m := by
  let e : {i : Fin d // (if i.val < m then (1 : K) else 0) ≠ 0} ≃ Fin m :=
    { toFun := fun i => ⟨i.val.val, by simpa using i.property⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, by simp [i.isLt]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [block, Matrix.rank_diagonal, Fintype.card_congr e, Fintype.card_fin]

theorem sandwich (a b c : Mat K d) : (a * b * c).rank ≤ b.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

structure Factors (α : Type) where
  left : α
  right : α
  back : α
  forth : α

variable {α : Type} {o : Ops α}

def Factors.test [DecidableEq α] (q : Factors α) (o : Ops α) (d m : ℕ) (a : α) : Bool :=
  decide (m ≤ d) &&
    decide (o.mul d (o.mul d q.left a) q.right = o.mask d m) &&
    decide (o.mul d (o.mul d q.back (o.mask d m)) q.forth = a)

theorem Factors.correct [DecidableEq α] (q : Factors α) (r : Realizes K o d) {a : α}
    (h : q.test o d m a = true) : (r.read a).rank = m := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, u⟩, v⟩ := h
  replace u := congrArg r.read u
  replace v := congrArg r.read v
  rw [r.mul, r.mul, r.mask] at u v
  apply le_antisymm
  · have hl := sandwich (r.read q.back) (block K d m) (r.read q.forth)
    rwa [v, block_rank K hm] at hl
  · have hr := sandwich (r.read q.left) (r.read a) (r.read q.right)
    rwa [u, block_rank K hm] at hr

end Packed

end LieVertices

end
end CommutingLifts
