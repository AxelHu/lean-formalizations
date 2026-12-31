module

public import CommutingLifts.LieVerticesLocalSplitTail

/-!
# Restoring a retained summand to a diagonal presentation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R G T I : Type} [CommRing R] [Group G] [AddCommGroup T] [Module R T]
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {τ : Representation R G T} {σ : ∀ i, Representation R G (M i)}
    {E : T →ₗ[R] T} {s : Finset I}

namespace Expansion

variable (d : Expansion τ σ E s)
variable {i : I} (h : Function.Bijective (d.corner i))
variable {J : Finset I} (a : Diagonal τ σ (d.rest h) J)

def restore (hi : i ∉ J) : Expansion τ σ E (insert i J) where
  col := Function.update a.col i (d.kept h)
  row := Function.update a.row i (d.row i)
  col_move j := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact d.kept_move h
    rw [Function.update_of_ne hj]
    exact a.col_move j
  row_move j := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact d.row_move i
    rw [Function.update_of_ne hj]
    exact a.row_move j
  col_fix j x := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact d.kept_fix h x
    rw [Function.update_of_ne hj]
    exact d.old_col h a j x
  row_fix j x := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact d.row_fix i x
    rw [Function.update_of_ne hj]
    exact d.old_row h a j x
  total x := by
    rw [sum_insert hi,Function.update_self,Function.update_self]
    refine Eq.trans (congrArg (d.kept h (d.row i x) + ·)
      (show ∑ j ∈ J, Function.update a.col i (d.kept h) j
        (Function.update a.row i (d.row i) j x) = d.rest h x from ?_)) ?_
    · rw [← a.total x]
      apply sum_congr rfl
      intro j hj
      have hn : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hn,Function.update_of_ne hn]
    rw [rest_apply,add_sub_cancel]

end Expansion

end
end CommutingLifts.LieVertices.LocalSplit
