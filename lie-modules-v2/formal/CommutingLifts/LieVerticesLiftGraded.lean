module
public import CommutingLifts.LieVerticesLiftEquiv

/-!
# The lifted contraction can be taken homogeneous, with cycles read on one layer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix
namespace HomotopyLift

variable {R X : Type} [CommRing R] {w : X → ℤ} {n j k : ℤ}

local notation "M" => Matrix X X R

variable [Fintype X] {d r : Matrix X X R}

variable [DecidableEq X] (c : Contraction w d n r)

namespace Contraction

include c in
theorem graded (hd : Degree w (-1) d) :
    ∃ h, Degree w 1 h ∧ r + (d*h + h*d) = 1 := by
  obtain ⟨t,ht⟩ := c.homotopy
  let h := Matrix.of (fun i j => if w i = w j + 1 then t i j else 0)
  have hh : Degree w 1 h := fun i j e => by simp only [h,of_apply,ite_eq_right e]
  refine ⟨h,hh,?_⟩
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply]
  by_cases e : w i = w j
  · have hem : (d*h) i j = (d*t) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      by_cases f : w i = w k + -1
      · rw [show h k j = t k j by simp only [h,of_apply,ite_eq_left (show w k = w j + 1 by omega)]]
      · rw [hd i k f,zero_mul,zero_mul]
    have het : (h*d) i j = (t*d) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      by_cases f : w k = w j + -1
      · rw [show h i k = t i k by simp only [h,of_apply,ite_eq_left (show w i = w k + 1 by omega)]]
      · rw [hd k j f,mul_zero,mul_zero]
    rw [hem,het]
    exact congrArg (fun m => m i j) ht
  · have hr : r i j = 0 := by
      by_contra u
      exact e ((c.layer i j u).1.trans (c.layer i j u).2.symm)
    rw [hr,hd.mul hh i j (by omega),hh.mul hd i j (by omega),
      Degree.one (w := w) (R := R) i j (by omega),zero_add,zero_add]

theorem supported (v : H d) (i : X) (e : w i ≠ n) : c.sectionMap v i = 0 := by
  obtain ⟨x,rfl⟩ := (boundaries d).mkQ_surjective v
  change ∑ j, r i j * x.val j = 0
  apply sum_eq_zero
  intro j _
  have hz : r i j = 0 := by
    by_contra h
    exact e (c.layer i j h).1
  rw [hz,zero_mul]

include c in
theorem elsewhere (v : Z d) (hv : ∀ i, w i = n → v.val i = 0) :
    v.val ∈ d.mulVecLin.range := by
  have e : c.sectionMap (q d v) = 0 := by
    funext i
    change ∑ j, r i j * v.val j = 0
    apply sum_eq_zero
    intro j _
    by_cases h : r i j = 0
    · rw [h,zero_mul]
    rw [hv j (c.layer i j h).2,mul_zero]
  have he := c.left (q d v)
  rw [e,map_zero] at he
  have ht : v ∈ LinearMap.ker (boundaries d).mkQ := he.symm
  rwa [Submodule.ker_mkQ] at ht

end Contraction
end HomotopyLift

end LieVertices

end
end CommutingLifts
