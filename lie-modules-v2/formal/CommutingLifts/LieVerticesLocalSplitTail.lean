module

public import CommutingLifts.LieVerticesLocalSplitKeep

/-!
# Compression and orthogonality of the new and old blocks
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

def tail (hi : i ∈ s) : Expansion τ σ (d.rest h) (s.erase i) where
  col j := (d.rest h).comp (d.col j)
  row j := (d.row j).comp (d.rest h)
  col_move j g x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,d.col_move j g,d.rest_move h g]
  row_move j g x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,d.rest_move h g,d.row_move j g]
  col_fix j x := d.rest_idem h _
  row_fix j x := congrArg (d.row j) (d.rest_idem h x)
  total x := by
    simp only [LinearMap.comp_apply,← map_sum]
    rw [d.remainder hi,d.row_rest,map_zero,sub_zero,d.rest_fix,d.rest_idem]

variable {J : Finset I} (a : Diagonal τ σ (d.rest h) J)

theorem old_col (j : I) (x : M j) : E (a.col j x) = a.col j x := by
  rw [← a.col_fix j x,d.rest_fix]

theorem old_row (j : I) (x : T) : a.row j (E x) = a.row j x := by
  rw [← a.row_fix j (E x),d.rest_pre,a.row_fix]

theorem new_old (j : I) (x : M j) : d.row i (a.col j x) = 0 := by
  rw [← a.col_fix j x,d.row_rest]

theorem old_new (j : I) (x : M i) : a.row j (d.kept h x) = 0 := by
  rw [← a.row_fix j (d.kept h x),d.rest_kept,map_zero]

end Expansion

end
end CommutingLifts.LieVertices.LocalSplit
