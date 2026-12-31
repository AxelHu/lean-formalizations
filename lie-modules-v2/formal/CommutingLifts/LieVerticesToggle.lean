module
public import CommutingLifts.LieVerticesGap

/-!
# A pivot that can always be toggled on a flag avoiding all complements
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [Lattice D] {l r z : D}

namespace Gap

variable {x y : Chain l r} {a b : D} (g : Gap z x a b)

include g in
theorem keep (h : Flip (pivot z a b) x y) : Gap z y a b := by
  have eq (i : D) (hi : i ≠ pivot z a b) : i ∈ x.val ↔ i ∈ y.val := by
    rcases h with t|t
    · rw [← t.2]
      simp [hi]
    · rw [← t.2]
      simp [hi]
  refine ⟨(eq a g.left_lt.ne).mp g.left,(eq b g.lt_right.ne').mp g.right,g.joins,
    ?_,g.misses,?_⟩
  · intro i hi he
    exact g.least _ ((eq i (by rintro rfl;exact g.not_top he)).mpr hi) he
  · intro i hi he
    exact g.last _ ((eq i (by rintro rfl;exact he le_sup_right)).mpr hi) he

include g in
theorem still_empty (hx : EmptyPart l z r x) (h : Flip (pivot z a b) x y) :
    EmptyPart l z r y := by
  rintro ⟨v,hv⟩
  refine hx ⟨v,?_⟩
  rcases h with h|h
  · change v.val ∈ y.val at hv
    rw [← h.2] at hv
    have hn : v.val ≠ pivot z a b := fun he =>
      g.not_top (he ▸ v.property.1)
    exact (mem_insert.mp hv).resolve_left hn
  · exact h.sub hv

include g in
theorem can_toggle : ∃ y, Flip (pivot z a b) x y := by
  let c := pivot z a b
  have hl : l < c := lt_of_le_of_lt (x.property.within a g.left).1 g.left_lt
  have hr : c < r := lt_of_lt_of_le g.lt_right (x.property.within b g.right).2
  by_cases hc : c ∈ x.val
  · let t := x.val.erase c
    have he : Valid l r t := by
      refine ⟨mem_erase.mpr ⟨hl.ne,x.property.first⟩,
        mem_erase.mpr ⟨hr.ne',x.property.last⟩,?_,?_⟩
      · exact fun _ hi => x.property.within _ (mem_of_mem_erase hi)
      · exact fun _ hi _ hj => x.property.total _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
    exact ⟨⟨t,he⟩,Or.inr ⟨notMem_erase _ _,insert_erase hc⟩⟩
  · have ht (i) (hi : i ∈ x.val) : i ≤ c ∨ c ≤ i :=
      (g.through i hi).imp_left fun e => e.trans g.left_lt.le
    have he : Valid l r (insert c x.val) := by
      refine ⟨mem_insert_of_mem x.property.first,mem_insert_of_mem x.property.last,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with e|e
        · exact e.symm ▸ (And.intro hl.le hr.le)
        · exact x.property.within i e
      · intro i hi j hj
        rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
        · exact Or.inl le_rfl
        · exact (ht j hj).symm
        · exact ht i hi
        · exact x.property.total i hi j hj
    exact ⟨⟨_,he⟩,Or.inl ⟨hc,rfl⟩⟩

end Gap
end Flags

end LieVertices

end
end CommutingLifts
