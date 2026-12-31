module
public import CommutingLifts.LieVerticesIntegralDecomposition
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Recognizing integral scalar extension by a spanning family and its rank.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Submodule Smith Norms Dynkin
namespace Spread

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [Module R B]
    {ι : Type} {f : A →ₗ[ℤ] B}

theorem span_basis (b : Basis ι ℤ A) (h : ⊤ ≤ span R (Set.range f)) :
    ⊤ ≤ span R (Set.range (f ∘ b)) := by
  apply h.trans
  apply span_le.mpr
  let L := (span R (Set.range (f ∘ b))).restrictScalars ℤ
  have ht : ⊤ ≤ L.comap f := by
    rw [← b.span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span (R := R) (s := Set.range (f ∘ b)) ⟨i,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact ht (mem_top (x := x))

theorem base_rank [Nontrivial R] [Module.Free ℤ A] [Module.Finite ℤ A]
    (h : ⊤ ≤ span R (Set.range f)) (hr : finrank ℤ A = finrank R B) : IsBaseChange R f := by
  let b := Free.chooseBasis ℤ A
  have hs := span_basis b h
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hs
    ((finrank_eq_card_basis b).symm.trans hr)
  exact MapInduce.base_of_basis b (Basis.mk hi hs) (fun i => (Basis.mk_apply hi hs i).symm)

theorem independent (h : IsBaseChange R f) (b : Basis ι ℤ A) :
    LinearIndependent R (f ∘ b) := by
  have he : ⇑((b.baseChange R).map h.equiv) = f ∘ b := by
    funext i
    rw [Basis.map_apply, Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]
    rfl
  rw [← he]
  exact Basis.linearIndependent _

end Spread

end LieVertices

end
end CommutingLifts
