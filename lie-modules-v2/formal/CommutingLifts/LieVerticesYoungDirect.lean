module

public import CommutingLifts.LieVerticesYoungAxis
public import CommutingLifts.LieVerticesYoungDescent

/-!
# Direct-sum decomposition of homogeneous primitive spaces
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [Field K] {w : A → Multiset D} {α β : Multiset D} {x : A} {N : ℕ}

def axisPart (K : Type) [Field K] (w : A → Multiset D) (x : A) (α : Multiset D) :
    Submodule K (W K A) := (piece K w α).map (axis x).toLinearMap

def derivedPart (K : Type) [Field K] (w : A → Multiset D) (x : A) (α : Multiset D) :
    Submodule K (W K A) :=
  (piece K (newWeight w x) α).map (expand x).toLinearMap

theorem derived_le (x : A) : derivedPart K w x α ≤ piece K w α := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨expand_degree hv.1,expand_prim hv.2⟩

theorem axis_le (x : A) : axisPart K w x α ≤ piece K w α := by
  rintro _ ⟨u,hu,rfl⟩
  change axis x u ∈ _
  rw [eq_sub_of_add_eq' (prim_split x hu.2)]
  exact sub_mem hu (derived_le x ⟨compress x u,⟨compress_degree hu.1,compress_prim hu.2⟩,rfl⟩)

theorem decomposition (x : A) :
    piece K w α = derivedPart K w x α ⊔ axisPart K w x α := by
  refine le_antisymm ?_ (sup_le (derived_le x) (axis_le x))
  intro u hu
  exact mem_sup.mpr ⟨_,⟨compress x u,⟨compress_degree hu.1,compress_prim hu.2⟩,rfl⟩,
    _,⟨u,hu,rfl⟩,prim_split x hu.2⟩

theorem independent (x : A) : Disjoint (derivedPart K w x α) (axisPart K w x α) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨v,_,rfl⟩ ⟨u,hu,he⟩
  change axis x u = expand x v at he
  have hc := compress_axis x hu.2
  rw [he,compress_expand] at hc
  change expand x v = 0
  rw [hc,map_zero]

def Contributes (K : Type) [Field K] (w : A → Multiset D) (x : A) (α : Multiset D) :=
  ∃ m : ℕ, 0 < m ∧ m • w x = α ∧ X K x ^ m ∈ primitives K A

theorem axis_rank (hw : Positive w) (x : A) :
    finrank K (axisPart K w x α) = if Contributes K w x α then 1 else 0 := by
  split
  · rename_i hc
    obtain ⟨m,_,he,hp⟩ := hc
    have heq : axisPart K w x α = K ∙ (X K x ^ m) := by
      apply le_antisymm
      · rintro _ ⟨u,hu,rfl⟩
        change axis x u ∈ _
        by_cases h : axis x u = 0
        · rw [h]; exact zero_mem _
        obtain ⟨i,hi,r,hr⟩ := axis_of_grade hw hu.1 h
        have e : i = m := copies_injective (hw x) (hi.trans he.symm)
        subst i
        exact mem_span_singleton.mpr ⟨r,hr.symm⟩
      rw [span_singleton_le_iff_mem]
      refine ⟨X K x ^ m,⟨?_,hp⟩,axis_power _ _⟩
      rw [power_word,← he,← degree_replicate]
      exact word_degree _ _
    rw [heq,finrank_span_singleton (power_ne_zero x m)]
  · rename_i h
    have he : axisPart K w x α = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro _ ⟨u,hu,rfl⟩
      rw [mem_bot]
      change axis x u = 0
      by_contra hn
      obtain ⟨m,hm,he,hp,_⟩ := axis_witness hw hu hn
      exact h ⟨m,hm,he,hp⟩
    rw [he,finrank_bot]

theorem rank_step (K : Type) [Field K] (hw : Positive w) (hf : (bounded w N).Finite)
    (hα : α.card ≤ N) (x : A) : finrank K (piece K w α) =
    finrank K (piece K (newWeight w x) α) + if Contributes K w x α then 1 else 0 := by
  have := piece_finite K hf hα
  have : FiniteDimensional K (derivedPart K w x α) := finiteDimensional_of_le (derived_le x)
  have : FiniteDimensional K (axisPart K w x α) := finiteDimensional_of_le (axis_le x)
  have e := finrank_sup_add_finrank_inf_eq (derivedPart K w x α) (axisPart K w x α)
  have hr : finrank K (piece K (newWeight w x) α) = finrank K (derivedPart K w x α) :=
    (Submodule.equivMapOfInjective (expand x).toLinearMap expand_injective _).finrank_eq
  rwa [← decomposition,(independent x).eq_bot,finrank_bot,add_zero,← hr,axis_rank hw] at e

end
end CommutingLifts.LieVertices.Young
