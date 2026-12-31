module
public import CommutingLifts.LieVerticesLocalDefectDiagonal
public import CommutingLifts.LieVerticesLocalDefectTransport
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Cokernels of dual endomorphisms via a common diagonal presentation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A]
    (F : Module.End R A)

theorem dual_pair :
    ∃ l r : A ≃ₗ[R] Dual R A, ∀ x, l (F x) = F.dualMap (r x) := by
  obtain ⟨ι,fi,u,v,a,ha⟩ := diagonal F
  let l := v.equiv u.dualBasis (Equiv.refl ι)
  let r := u.equiv v.dualBasis (Equiv.refl ι)
  refine ⟨l,r,?_⟩
  suffices l.toLinearMap.comp F = F.dualMap.comp r.toLinearMap from
    LinearMap.congr_fun this
  apply u.ext
  intro i
  change l (F (u i)) = F.dualMap (r (u i))
  rw [ha,map_smul]
  simp only [l,r,Basis.equiv_apply,Equiv.refl_apply]
  apply u.ext
  intro j
  rw [LinearMap.smul_apply,LinearMap.dualMap_apply,ha,map_smul,
    Basis.dualBasis_apply_self,Basis.dualBasis_apply_self]
  by_cases he : j = i
  · subst j
    rfl
  · simp [he]

/-- This comparison uses a Smith basis and is not claimed canonical. -/
def dualCokernel : (A ⧸ F.range) ≃ₗ[R] (Dual R A ⧸ F.dualMap.range) :=
  let h := dual_pair F
  cokernelCongr F F.dualMap h.choose h.choose_spec.choose h.choose_spec.choose_spec

def dualTorsion :
    Submodule.torsion R (A ⧸ F.range) ≃ₗ[R] Submodule.torsion R (Dual R A ⧸ F.dualMap.range) :=
  torsionCongr (dualCokernel F)

variable {B : Type} [AddCommGroup B] [Module R B]
    (T : Module.End R B) (e : B ≃ₗ[R] Dual R A)

/-- An operator on any perfect dual model, specified by the pairing identity. -/
def adjointCokernel (he : ∀ y x, e (T y) x = e y (F x)) :
    (A ⧸ F.range) ≃ₗ[R] (B ⧸ T.range) :=
  (dualCokernel F).trans
    (cokernelCongr T F.dualMap e e (fun y => LinearMap.ext (he y))).symm

def adjointTorsion (he : ∀ y x, e (T y) x = e y (F x)) :
    Submodule.torsion R (A ⧸ F.range) ≃ₗ[R] Submodule.torsion R (B ⧸ T.range) :=
  torsionCongr (adjointCokernel F T e he)

end
end CommutingLifts.LieVertices.LocalDefect
