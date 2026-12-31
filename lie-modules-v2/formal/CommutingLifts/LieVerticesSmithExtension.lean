module

public import CommutingLifts.LieVerticesSmithSaturation
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Counting surviving Smith factors by scalar extension

An integral map into a vector space realizes scalar extension if
the image spans and the ambient ranks agree. This formulation
works for reduction and rationalization with the same proof.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Submodule

variable {M V K ι : Type} [AddCommGroup M] [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] {r : ℕ}

structure Extension (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (f : M →ₗ[ℤ] V) : Prop where
  spans : ⊤ ≤ span K (Set.range f)
  size : finrank ℤ M = finrank K V

variable {f : M →ₗ[ℤ] V} (h : Extension K f)

include h in
theorem independent (b : Basis ι ℤ M) :
    LinearIndependent K (fun i => f (b i)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · refine h.spans.trans (span_le.mpr ?_)
    rintro _ ⟨x,rfl⟩
    let T := span K (Set.range fun i => f (b i))
    rw [← b.sum_repr x,map_sum]
    apply T.sum_mem
    intro i _
    rw [map_zsmul,← Int.cast_smul_eq_zsmul K]
    exact T.smul_mem _ (subset_span ⟨i,rfl⟩)
  · exact (finrank_eq_card_basis b).symm.trans h.size

variable {F : End ℤ M} {T : End K V} (s : Basis.SmithNormalForm F.range ι r)

abbrev live (K : Type) [Field K] (s : Basis.SmithNormalForm F.range ι r) :=
  {i : Fin r // (s.a i : K) ≠ 0}

omit [Fintype ι] in
include h in
theorem reduced_image (ht : ∀ x, T (f x) = f (F x)) :
    T.range = span K (Set.range fun i : live K s => f (s.bM (s.f i.val))) := by
  let N := span K (Set.range fun i : live K s => f (s.bM (s.f i.val)))
  apply le_antisymm
  · rw [LinearMap.range_le_iff_comap,eq_top_iff]
    refine h.spans.trans (span_le.mpr ?_)
    rintro _ ⟨x,rfl⟩
    change T (f x) ∈ N
    rw [ht]
    let z : F.range := ⟨F x,x,rfl⟩
    change f (F.range.subtype z) ∈ N
    rw [← s.bN.sum_repr z,map_sum,map_sum]
    apply N.sum_mem
    intro i _
    rw [map_smul,map_zsmul,← Int.cast_smul_eq_zsmul K]
    apply N.smul_mem
    change f (s.bN i).val ∈ N
    rw [s.snf,map_zsmul,← Int.cast_smul_eq_zsmul K]
    by_cases ha : (s.a i : K) = 0
    · rw [ha,zero_smul]
      exact N.zero_mem
    · exact N.smul_mem _ (subset_span ⟨⟨i,ha⟩,rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (T.range.smul_mem_iff i.property).mp
    rw [Int.cast_smul_eq_zsmul,← map_zsmul,← s.snf]
    obtain ⟨x,hx⟩ := (s.bN i.val).property
    exact ⟨f x,(ht x).trans (congrArg f hx)⟩

include h in
theorem rank_reduced (ht : ∀ x, T (f x) = f (F x)) :
    finrank K T.range = Fintype.card (live K s) := by
  rw [reduced_image h s ht]
  exact finrank_span_eq_card ((independent h s.bM).comp
    (fun i : live K s => s.f i.val) (fun _ _ he => Subtype.ext (s.f.injective he)))

end
end CommutingLifts.LieVertices.Smith
