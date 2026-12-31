module

public import CommutingLifts.LieVerticesYoungComparison

/-!
# Realizing every composition by a Young subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Dynkin Finset Module Submodule
open scoped Classical TensorProduct

variable {D : Type} {n : ℕ}

theorem content_count [DecidableEq D] (f : Letter n → D) (d : D) :
    (content f).count d = #{a : Letter n | f a = d} := by
  have he : (standard n).toFinset = (univ : Finset (Letter n)) := by
    ext a
    simp [complete a]
  rw [content,← Multiset.map_coe,Multiset.count_map,Multiset.filter_coe,
    Multiset.coe_card,← he,List.filter_toFinset,
    List.toFinset_card_of_nodup ((distinct n).filter _)]
  simp only [eq_comm]

theorem color_word (v : List D) (hv : v.length = n) :
    ∃ f : Letter n → D, (standard n).map f = v := by
  subst n
  let p : Fin v.length → Letter v.length := pos le_rfl
  let e := Equiv.ofBijective p (show Function.Bijective p from
    ⟨List.nodup_ofFn.mp (distinct v.length),fun a => List.mem_ofFn.mp (complete a)⟩)
  refine ⟨v.get ∘ e.symm,?_⟩
  change (List.ofFn p).map _ = _
  have h : (v.get ∘ e.symm) ∘ p = v.get :=
    funext fun i => congrArg v.get (e.symm_apply_apply i)
  rw [List.map_ofFn,h,List.ofFn_get]

theorem realize_content (α : Multiset D) (hα : α.card = n) :
    ∃ f : Letter n → D, content f = α := by
  have he : α.toList.length = n := by
    rw [← Multiset.coe_card,Multiset.coe_toList,hα]
  obtain ⟨f,hf⟩ := color_word α.toList he
  exact ⟨f,by rw [content,hf,Multiset.coe_toList]⟩

def ofCounts [Fintype D] (a : D → ℕ) : Multiset D :=
  ∑ d, Multiset.replicate (a d) d

theorem count_ofCounts [Fintype D] [DecidableEq D] (a : D → ℕ) (d : D) :
    (ofCounts a).count d = a d := by
  rw [ofCounts,Multiset.count_sum',sum_eq_single_of_mem d (mem_univ d)]
  · rw [Multiset.count_replicate,ite_eq_left rfl]
  intro i _ hi
  rw [Multiset.count_replicate,ite_eq_right hi]

theorem card_ofCounts [Fintype D] (a : D → ℕ) : (ofCounts a).card = ∑ d, a d := by
  rw [← Multiset.sum_count_eq_card (s := univ) (m := ofCounts a) (fun _ _ => mem_univ _)]
  exact sum_congr rfl fun d _ => count_ofCounts a d

theorem realize_composition [Fintype D] [DecidableEq D] (a : D → ℕ) (h : ∑ d, a d = n) :
    ∃ f : Letter n → D, ∀ d, #{i : Letter n | f i = d} = a d := by
  obtain ⟨f,hf⟩ := realize_content (ofCounts a) ((card_ofCounts a).trans h)
  exact ⟨f,fun d => by rw [← content_count,hf,count_ofCounts]⟩

end
end CommutingLifts.LieVertices.Young
