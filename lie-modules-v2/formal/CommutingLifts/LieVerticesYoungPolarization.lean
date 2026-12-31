module

public import CommutingLifts.LieVerticesYoungMarking

/-!
# Polarization by all markings, each with coefficient one
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B K : Type} [Field K] {s : List A}

/-- Sum over distinct words. Multiplicity in the enumeration of permutations
does not enter the coefficient. -/
def fromCoeffs (s : List A) (c : List A → K) : W K A :=
  ∑ u ∈ s.permutations.toFinset, c u • letterWord K u

theorem fromCoeffs_mem (s : List A) (c : List A → K) :
    fromCoeffs s c ∈ rearrangements K s := by
  apply sum_mem
  intro u hu
  exact smul_mem _ _ (order_mem (mono_mem u) <|
    List.mem_permutations.mp (List.mem_toFinset.mp hu))

theorem fromCoeffs_at {u : List A} (hu : u.Perm s) (c : List A → K) :
    atWord u (fromCoeffs s c) = c u := by
  rw [fromCoeffs,map_sum,sum_eq_single_of_mem u
    (List.mem_toFinset.mpr (List.mem_permutations.mpr hu))]
  · rw [map_smul,at_word,ite_eq_left rfl,smul_eq_mul,mul_one]
  intro v _ hv
  rw [map_smul,at_word,ite_eq_right hv,smul_zero]

theorem ext_degree {x y : W K A} (hx : x ∈ rearrangements K s)
    (hy : y ∈ rearrangements K s) (h : ∀ u, u.Perm s → atWord u x = atWord u y) : x = y := by
  apply ext_words
  intro u
  by_cases hu : u.Perm s
  · exact h _ hu
  have ht (t : W K A) (ht : t ∈ rearrangements K s) : atWord u t = 0 :=
    Classical.byContradiction fun hn => hu (perm_of_at ht hn)
  rw [ht x hx,ht y hy]

def polarize (f : A → B) (s : List A) : W K B →ₗ[K] W K A where
  toFun t := fromCoeffs s (fun u => atWord (u.map f) t)
  map_add' t t' := by simp only [fromCoeffs,map_add,add_smul,sum_add_distrib]
  map_smul' r t := by simp only [fromCoeffs,map_smul,smul_sum,smul_eq_mul,mul_smul,
    RingHom.id_apply]

theorem polarize_mem (f : A → B) (s : List A) (t : W K B) :
    polarize f s t ∈ rearrangements K s := fromCoeffs_mem _ _

theorem polarize_at (f : A → B) {u : List A} (hu : u.Perm s) (t : W K B) :
    atWord u (polarize f s t) = atWord (u.map f) t := fromCoeffs_at hu _

theorem polarize_prim (f : A → B) {t : W K B} (ht : t ∈ rearrangements K (s.map f)) :
    polarize f s t ∈ primitives K A ↔ t ∈ primitives K B :=
  marking_iff f (polarize_mem f s t) ht (fun _ hu => polarize_at f hu t)

theorem polarize_inj (f : A → B) {x y : W K B}
    (hx : x ∈ rearrangements K (s.map f)) (hy : y ∈ rearrangements K (s.map f))
    (he : polarize f s x = polarize f s y) : x = y := by
  apply ext_degree hx hy
  intro u hu
  obtain ⟨v,rfl,hv⟩ := lift_perm f hu
  rw [← polarize_at f hv x,← polarize_at f hv y,he]

end
end CommutingLifts.LieVertices.Young
