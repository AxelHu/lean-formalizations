module
public import CommutingLifts.LieVerticesRelativeExact

/-!
# Independent coordinates for an augmentation kernel
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

variable {I A : Type} [Fintype I] [AddCommGroup A]

def fill (o : I) (g : {i : I // i ≠ o} → A) (i : I) :=
  if h : i ≠ o then g ⟨i,h⟩ else -∑ j, g j

theorem fill_at (o : I) (g : {i : I // i ≠ o} → A) (i : {i : I // i ≠ o}) :
    fill o g i.val = g i := by
  rw [fill,dite_eq_left i.property]

theorem fill_sum (o : I) (g : {i : I // i ≠ o} → A) :
    ∑ i, fill o g i = 0 := by
  have hh : (∑ i ∈ univ.erase o, fill o g i) = ∑ i, g i := by
    rw [sum_subtype (p := fun i => i ≠ o) (F := inferInstance) _ (by simp)]
    simp_rw [fill_at]
  rw [← add_sum_erase _ _ (mem_univ o),hh,fill,dite_eq_right (not_not.mpr rfl),neg_add_cancel]

theorem omit_ext (o : I) {f g : I → A} (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (he : ∀ i : {i // i ≠ o}, f i.val = g i.val) : f = g := by
  funext i
  by_cases hi : i = o
  · subst i
    rw [← add_sum_erase _ _ (mem_univ o)] at hf hg
    have ht : (∑ i ∈ univ.erase o, f i) = ∑ i ∈ univ.erase o, g i :=
      sum_congr rfl (fun i hi => he ⟨i,(mem_erase.mp hi).1⟩)
    rw [ht] at hf
    exact add_right_cancel (hf.trans hg.symm)
  · exact he ⟨i,hi⟩

end
end CommutingLifts.LieVertices.Relative
