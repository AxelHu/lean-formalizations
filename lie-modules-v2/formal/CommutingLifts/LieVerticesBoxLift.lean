module
public import CommutingLifts.LieVerticesConcentrated
public import CommutingLifts.LieVerticesLocalAction

/-!
# Graded inner inverses and projections to a single layer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix
namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {w : X → ℤ} {u : Y → ℤ} {n m : ℤ} {d : Matrix X X K} {e : Matrix Y Y K}

/-- A degree-one inner inverse, not required to be equivariant. -/
structure Lift (w : X → ℤ) (d : Matrix X X K) where
  h : Matrix X X K
  rises : ∀ i j, w i ≠ w j + 1 → h i j = 0
  inner : d*h*d = d

theorem generalized (sq : d*d = 0) : ∃ h, d*h*d = d := by
  have sq' : lin d * lin d = 0 := by
    apply LinearMap.ext
    intro v
    exact (mulVec_mulVec v d d).trans (by rw [sq,zero_mulVec]; rfl)
  obtain ⟨a⟩ := Retraction.exists_retraction sq'
  refine ⟨toLin'.symm a.h,toLin'.injective (LinearMap.ext fun v => ?_)⟩
  change (d * toLin'.symm a.h * d) *ᵥ v = _
  rw [← mulVec_mulVec,← mulVec_mulVec]
  change d *ᵥ (toLin' (toLin'.symm a.h) (d *ᵥ v)) = _
  rw [LinearEquiv.apply_symm_apply]
  have h := congrArg (lin d) (a.homotopy v)
  rw [map_add,a.closed,zero_add,map_add,show lin d (lin d (a.h v)) = 0 from
    LinearMap.congr_fun sq' _,zero_add] at h
  exact h

theorem lifts (hd : Step w d) (sq : d*d = 0) : Nonempty (Lift w d) := by
  obtain ⟨h,hf⟩ := generalized sq
  refine ⟨Low w 1 h - Low w 0 h,?_,?_⟩
  · intro i j hi
    rw [Matrix.sub_apply,low_entry,low_entry]
    by_cases e : w i - w j ≤ 0
    · rw [ite_eq_left (by omega),ite_eq_left e,sub_self]
    · rw [ite_eq_right (by omega),ite_eq_right e,sub_self]
  · have cut (k : ℤ) : d * Low w k h * d = Low w (k-2) d := by
      have hx := hd.low_right (k-2) (d*h)
      rw [hf,hd.low_left,show k-2+1+1=k by omega] at hx
      exact hx.symm
    rw [mul_sub,sub_mul,cut,cut]
    ext i j
    rw [Matrix.sub_apply,low_entry,low_entry]
    by_cases h' : w i + 1 = w j
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),sub_zero]
    · simp only [hd i j h',ite_self,sub_zero]

namespace Lift
variable (a : Lift w d)

def q := 1 - (d*a.h + a.h*d)

theorem dq (sq : d*d = 0) : d * a.q = 0 := by
  rw [q,mul_sub,mul_one,mul_add,← mul_assoc,← mul_assoc,sq,zero_mul,zero_add,a.inner,sub_self]

theorem qd (sq : d*d = 0) : a.q * d = 0 := by
  rw [q,sub_mul,one_mul,add_mul,mul_assoc a.h,sq,mul_zero,add_zero,a.inner,sub_self]

theorem q_same (hd : Step w d) (i j) (hne : w i ≠ w j) : a.q i j = 0 := by
  have hn : i ≠ j := fun h => hne (congrArg w h)
  rw [q,Matrix.sub_apply,Matrix.one_apply,ite_eq_right hn,Matrix.add_apply,
      Matrix.mul_apply,Matrix.mul_apply]
  have l : ∀ k, d i k * a.h k j = 0 := by
    intro k
    by_cases e : w i + 1 = w k
    · rw [a.rises k j (by omega),mul_zero]
    · rw [hd i k e,zero_mul]
  have r : ∀ k, a.h i k * d k j = 0 := by
    intro k
    by_cases e : w k + 1 = w j
    · rw [a.rises i k (by omega),zero_mul]
    · rw [hd k j e,mul_zero]
  simp only [l,r,sum_const_zero,add_zero,sub_zero]

end Lift
end Box

end LieVertices

end
end CommutingLifts
