module

public import CommutingLifts.LieVerticesLocalSplitRestore

/-!
# The selected indices remain pairwise orthogonal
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

def merge (hi : i ∉ J) : Diagonal τ σ E (insert i J) where
  toExpansion := d.restore h a hi
  same j hj x := by
    dsimp only [restore]
    by_cases hn : j = i
    · subst j
      rw [Function.update_self,Function.update_self,d.row_kept]
    rw [Function.update_of_ne hn,Function.update_of_ne hn]
    exact a.same j ((mem_insert.mp hj).resolve_left hn) x
  cross j hj k hk hne x := by
    dsimp only [restore]
    by_cases hj' : j = i
    · subst j
      rw [Function.update_self,Function.update_of_ne hne.symm]
      exact d.new_old h a k x
    rw [Function.update_of_ne hj']
    by_cases hk' : k = i
    · subst k
      rw [Function.update_self]
      exact d.old_new h a j x
    rw [Function.update_of_ne hk']
    exact a.cross j ((mem_insert.mp hj).resolve_left hj')
      k ((mem_insert.mp hk).resolve_left hk') hne x

end Expansion

end
end CommutingLifts.LieVertices.LocalSplit
