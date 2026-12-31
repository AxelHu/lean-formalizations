module

public import CommutingLifts.LieVerticesYoungWitt

/-!
# In characteristic p the homogeneous primitives are spanned by Lie powers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [Field K] {w : A → Multiset D} {α β : Multiset D} {x : A} {N p : ℕ}

def restrictedPiece (K : Type) [Field K] (p : ℕ) (w : A → Multiset D) (α : Multiset D) :=
  span K {z | ∃ (j : ℕ) (β : Multiset D) (u : W K A),
    (p^j) • β = α ∧ u ∈ ordinary K w β ∧ z = u ^ (p^j)}

theorem degree_power {u : W K A} (h : u ∈ homogeneous K w α) (m : ℕ) :
    u ^ m ∈ homogeneous K w (m • α) := by
  induction m with
  | zero =>
    rw [pow_zero,zero_smul,← nil_eq_one]
    exact word_degree _ []
  | succ m ih =>
    rw [pow_succ,succ_nsmul]
    exact degree_mul ih h

theorem restricted_le [Fact p.Prime] [CharP K p] :
    restrictedPiece K p w α ≤ piece K w α := by
  refine span_le.mpr ?_
  rintro _ ⟨j,β,u,he,hu,rfl⟩
  subst α
  have hp := ordinary_le _ _ _ hu
  exact ⟨degree_power hp.1 _,prim_p_power hp.2 j⟩

theorem expand_restricted {u : W K (Rest x)}
    (hu : u ∈ restrictedPiece K p (newWeight w x) α) : expand x u ∈ restrictedPiece K p w α := by
  induction hu using span_induction with
  | mem a ha =>
    obtain ⟨j,β,v,he,hv,rfl⟩ := ha
    exact subset_span ⟨j,β,_,he,expand_ordinary hv,map_pow _ _ _⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ ih => rw [map_smul]; exact smul_mem _ _ ih

/-- An alternative to invoking a PBW theorem for the primitive subspace.
Ordinary Lie polynomials and all their p-power iterates suffice. -/
theorem primitive_powers (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hw : Positive w) (hf : (bounded w N).Finite) (hα : α.card ≤ N) :
    piece K w α = restrictedPiece K p w α := by
  refine elimination N (fun {_} f => piece K f α = restrictedPiece K p f α) ?_ ?_ w hw hf
  · intro T f _ _ ht
    exact le_antisymm ((piece_empty K ht hα).le.trans bot_le) restricted_le
  intro T f hpos _ y _ ih
  refine le_antisymm ?_ restricted_le
  intro u hu
  rw [← prim_split y hu.2]
  apply add_mem
  · apply expand_restricted
    rw [← ih]
    exact ⟨compress_degree hu.1,compress_prim hu.2⟩
  by_cases h : axis y u = 0
  · rw [h]; exact zero_mem _
  obtain ⟨m,hm,he,hp,r,hr⟩ := axis_witness hpos hu h
  obtain ⟨j,rfl⟩ := (X_modular (p := p) y hm).mp hp
  rw [hr]
  exact smul_mem _ r (subset_span ⟨j,_,_,he,X_ordinary f y,rfl⟩)

end
end CommutingLifts.LieVertices.Young
