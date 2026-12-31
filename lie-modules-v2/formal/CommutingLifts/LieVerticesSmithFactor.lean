module

public import CommutingLifts.LieVerticesSmithAverage

/-!
# Explicit factorization through a finite free group module

A trace u lifts through the quotient from copies of the regular
lattice indexed by a basis of the target. Averaging the lift gives
the first equivariant map in the factorization.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Norms

variable {R G M U : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] (ρ : Representation R G M) (σ : Representation R G U)

/-- Every group-algebra map factors through a finite free group module. -/
def Factors : Prop :=
  ∀ f : ρ.asModule →ₗ[A R G] σ.asModule, ∃ (I : Type) (_ : Fintype I)
      (i : ρ.asModule →ₗ[A R G] (I → A R G)) (q : (I → A R G) →ₗ[A R G] σ.asModule),
    q.comp i = f

variable [Fintype G]

theorem middle_projective (I : Type) [Fintype I] :
    Module.Projective (A R G) (I → A R G) ∧ Module.Finite (A R G) (I → A R G) ∧
    Module.Free R (I → A R G) ∧ Module.Finite R (I → A R G) :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem factors_of_trace {I : Type} [Fintype I] (b : Basis I R U)
    (h : fixed (ρ.linHom σ) ≤ (ρ.linHom σ).norm.range) :
    Factors ρ σ := by
  intro f
  let e := Pi.basisFun (A R G) I
  let q : (I → A R G) →ₗ[A R G] σ.asModule :=
    e.constr R (fun i => σ.asModuleEquiv.symm (b i))
  let a : U →ₗ[R] (I → A R G) := b.constr R (fun i => e i)
  have ha (u : U) : q (a u) = σ.asModuleEquiv.symm u := by
    have ht : (q.restrictScalars R).comp a = σ.asModuleEquiv.symm.toLinearMap := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,a,
        Basis.constr_basis,q,LinearEquiv.coe_toLinearMap]
    exact LinearMap.congr_fun ht u
  obtain ⟨v,hv⟩ := h (underlying_fixed ρ σ f)
  refine ⟨I,inferInstance,average ρ (a.comp v),q,?_⟩
  apply LinearMap.ext
  intro x
  apply σ.asModuleEquiv.injective
  rw [LinearMap.comp_apply,average_apply,map_sum,map_sum]
  have h' := LinearMap.congr_fun hv (ρ.asModuleEquiv x)
  rw [norm_apply,LinearMap.sum_apply] at h'
  refine Eq.trans (sum_congr rfl fun g _ => ?_) h'
  rw [map_smul,LinearMap.comp_apply,ha,σ.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_of,σ.asModuleEquiv.apply_symm_apply]
  rfl

end
end CommutingLifts.LieVertices.Smith
