module

public import CommutingLifts.LieVerticesYoungShuffle

/-!
# Primitivity is preserved and reflected by marking the occurrences
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A B K : Type} [Field K]

theorem lift_perm (f : A → B) {v : List B} {s : List A} (h : v.Perm (s.map f)) :
    ∃ w : List A, v = w.map f ∧ w.Perm s := by
  change Relation.Comp (· = List.map f ·) List.Perm v s
  rwa [List.eq_map_comp_perm]

theorem lift_split (f : A → B) {u v : List B} {s : List A}
    (h : (u ++ v).Perm (s.map f)) :
    ∃ a b : List A, (a ++ b).Perm s ∧ a.map f = u ∧ b.map f = v := by
  obtain ⟨w,hw,hp⟩ := lift_perm f h
  obtain ⟨a,b,rfl,ha,hb⟩ := List.map_eq_append_iff.mp hw.symm
  exact ⟨a,b,hp,ha,hb⟩

theorem endpoint (f : A → B) (u v : List A) (z : W K A) (t : W K B)
    (h : atWord (u ++ v) z = atWord ((u ++ v).map f) t) :
    entry u v (linearPart z) = entry (u.map f) (v.map f) (linearPart t) := by
  cases u <;> cases v <;>
    simp only [linearPart_apply,map_add,entry_pair,coeff_one,List.nil_append,
      List.append_nil,List.map_cons,List.map_nil,reduceCtorEq,ite_true,
      ite_false,mul_one,one_mul,mul_zero,zero_mul,add_zero,zero_add] at h ⊢ <;>
    simp only [h]

theorem prim_on_degree {s : List A} {z : W K A} (hz : z ∈ rearrangements K s) :
    z ∈ primitives K A ↔ ∀ u v, (u ++ v).Perm s →
      entry u v (delta z) = entry u v (linearPart z) := by
  rw [prim_iff,← linearPart_apply]
  constructor
  · intro h u v _
    rw [h]
  intro h
  apply tensor_ext
  intro u v
  by_cases hp : (u ++ v).Perm s
  · exact h u v hp
  rw [shuffle_support hz u v hp]
  have he := endpoint id u v z (0 : W K A) (by
    rw [map_zero]
    exact Classical.byContradiction fun hn => hp (perm_of_at hz hn))
  rw [map_zero,map_zero] at he
  exact he.symm

/-- A marking is determined coefficientwise over a multiset of letters.
No inverse to its orbit cardinality is used. -/
theorem marking_iff (f : A → B) {s : List A} {z : W K A} {t : W K B}
    (hz : z ∈ rearrangements K s) (ht : t ∈ rearrangements K (s.map f))
    (h : ∀ w, w.Perm s → atWord w z = atWord (w.map f) t) :
    z ∈ primitives K A ↔ t ∈ primitives K B := by
  rw [prim_on_degree hz,prim_on_degree ht]
  constructor
  · intro he u v huv
    obtain ⟨a,b,hp,rfl,rfl⟩ := lift_split f huv
    rw [← unshuffle f a b z t (fun w hw => h w (hw.trans hp)),
      ← endpoint f a b z t (h _ hp)]
    exact he a b hp
  intro he a b hp
  rw [unshuffle f a b z t (fun w hw => h w (hw.trans hp)),endpoint f a b z t (h _ hp)]
  apply he
  rw [← List.map_append]
  exact hp.map f

end
end CommutingLifts.LieVertices.Young
