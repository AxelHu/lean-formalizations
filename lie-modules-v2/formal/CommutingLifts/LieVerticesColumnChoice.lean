module
public import CommutingLifts.LieVerticesLieFlags
public import CommutingLifts.LieVerticesSeparation

/-!
# Choosing columns from an operator and its complement without a splitting field
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix

namespace Packet

variable {G X I V K : Type} [Group G] [Field K]

def mask (c : I → Bool) : End K (I → K) where
  toFun x i := if c i then x i else 0
  map_add' x y := by ext i; cases he : c i <;> simp [he]
  map_smul' t x := by ext i; cases he : c i <;> simp [he]

theorem on_atom [DecidableEq I] (c : I → Bool) (j : I) :
    mask (K := K) c (Pi.single j 1) = if c j then Pi.single j 1 else 0 := by
  ext i
  by_cases h : i = j
  · subst i
    cases he : c j <;> simp [mask,he]
  · cases he : c j <;> simp [mask,h]

def switch (T : End K (I → K)) (c : I → Bool) : End K (I → K) :=
  T.comp (mask c) + (1-T).comp (1-mask c)

theorem switch_apply (T : End K (I → K)) (c : I → Bool) (v : I → K) :
    switch T c v = T (mask c v) + ((v - mask c v) - T (v - mask c v)) := rfl

theorem switched [DecidableEq I] (T : End K (I → K)) (c : I → Bool) (j : I) :
    switch T c (Pi.single j 1) = if c j then T (Pi.single j 1)
      else Pi.single j 1 - T (Pi.single j 1) := by
  rw [switch_apply,on_atom]
  cases he : c j <;> simp

variable [Fintype I]

/-- At least one column-wise choice gives an invertible matrix. -/
theorem choice (T : End K (I → K)) : ∃ c : I → Bool, Function.Injective (switch T c) := by
  let m (s : Finset I) (c : I → Bool) : Matrix I I K :=
    of fun i j => if j ∈ s then switch T c (Pi.single j 1) i else (Pi.single j 1 : I → K) i
  have good (s : Finset I) : ∃ c, (m s c).det ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      let c : I → Bool := fun _ => false
      have h : m ∅ c = 1 := by ext i j; simp [m,Pi.single_apply,Matrix.one_apply]
      exact ⟨c,by rw [h,det_one]; exact one_ne_zero⟩
    | @insert j s hj ih =>
      obtain ⟨c,hc⟩ := ih
      let u : I → K := T (Pi.single j 1)
      let v : I → K := Pi.single j 1 - u
      have eq (b : Bool) : m (insert j s) (Function.update c j b) =
          (m s c).updateCol j (if b then u else v) := by
        ext i k
        by_cases he : k = j
        · subst k
          cases b <;> simp [m,switched,u,v]
        · simp [m,switched,he]
      have sum : u + v = fun i => m s c i j := by
        rw [show u + v = Pi.single j 1 from add_sub_cancel ..]
        ext i
        simp [m,hj]
      by_contra! h
      apply hc
      rw [← updateCol_eq_self (m s c) j,← sum,det_updateCol_add,
        ← show m _ _ = (m s c).updateCol j u from eq true,
        ← show m _ _ = (m s c).updateCol j v from eq false,h,h,add_zero]
  obtain ⟨c,h⟩ := good univ
  have e : LinearMap.toMatrix' (switch T c) = m univ c := by
    ext i j
    simp [m,LinearMap.toMatrix'_apply]
  have hi := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (show IsUnit (LinearMap.toMatrix' (switch T c)).det by
      rw [e]; exact isUnit_iff_ne_zero.mpr h))
  exact ⟨c,fun x y hxy => hi (by simp [LinearMap.toMatrix'_mulVec,hxy])⟩
end Packet

end LieVertices

end
end CommutingLifts
