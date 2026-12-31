module
public import CommutingLifts.LieVerticesLocalDefectChange
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The torsion sequence and its split base change over a PID
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

variable {B : Type} [AddCommGroup B] [Module R B]

/-- A binary direct sum remains split after changing scalars. -/
def changeProd (K : Type) [Field K] [Algebra R K] :
    K ⊗[R] (A × B) ≃ₗ[K] (K ⊗[R] A) × (K ⊗[R] B) := by
  let i := (LinearMap.inl R A B).baseChange K
  let j := (LinearMap.inr R A B).baseChange K
  let l := (LinearMap.fst R A B).baseChange K
  let r := (LinearMap.snd R A B).baseChange K
  refine LinearEquiv.ofLinearMap (l.prod r) (i.coprod j) ?_ ?_
  · apply LinearMap.ext
    intro x
    change (l (i x.1 + j x.2),r (i x.1 + j x.2)) = x
    simp only [l,r,i,j,map_add,← LinearMap.comp_apply,← LinearMap.baseChange_comp]
    simp
  · apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul u v =>
      change i (l (u ⊗ₜ[R] v)) + j (r (u ⊗ₜ[R] v)) = u ⊗ₜ[R] v
      simp only [i,j,l,r,LinearMap.baseChange_tmul,← TensorProduct.tmul_add]
      simp

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A]

def splitTorsion (R A : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] :
    A ≃ₗ[R] Submodule.torsion R A × (A ⧸ Submodule.torsion R A) := by
  let T := Submodule.torsion R A
  have h := T.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.mkQ_surjective)
  exact ((LinearMap.exact_subtype_mkQ T).splitSurjectiveEquiv T.subtype_injective
    ⟨h.choose,h.choose_spec⟩).val

theorem split_rank (K : Type) [Field K] [Algebra R K] :
    finrank K (K ⊗[R] A) =
      finrank K (K ⊗[R] Submodule.torsion R A) + finrank R (A ⧸ Submodule.torsion R A) := by
  let e := (LinearEquiv.baseChange R K _ _ (splitTorsion R A)).trans (changeProd K)
  rw [e.finrank_eq,Module.finrank_prod,
    Module.finrank_baseChange (M' := A ⧸ Submodule.torsion R A)]

end
end CommutingLifts.LieVertices.LocalDefect
