module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finiteness of torsion over rings finite over the integers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TorsionBase
noncomputable section

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite ℤ R]

/-- The principal ideal of a regular annihilator contains the image of
some nonzero integer. The image may vanish in positive characteristic. -/
theorem integer_torsion : Module.IsTorsion ℤ ↥(Submodule.torsion R M) := by
  intro x
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp x.property
  have hi : IsIntegral ℤ a.val := Algebra.IsIntegral.isIntegral _
  obtain ⟨z,hz,t,ht⟩ := hi.isAlgebraic.exists_ne_zero_dvd a.property
  refine ⟨⟨z,mem_nonZeroDivisors_of_ne_zero hz⟩,?_⟩
  change z • x = 0
  have hx : a.val • x = 0 := Subtype.ext ha
  rw [← IsScalarTower.algebraMap_smul R z x,ht,mul_comm,mul_smul,hx,smul_zero]

/-- Finiteness as a set, for an arbitrary finitely generated module. -/
theorem finite_torsion [Module.Finite R M] :
    Finite ↥(Submodule.torsion R M) := by
  let _ : Module.Finite ℤ M := Module.Finite.trans R M
  let _ : Module.Finite ℤ ↥(Submodule.torsion R M) :=
    Module.Finite.of_injective ((Submodule.torsion R M).subtype.restrictScalars ℤ)
      Subtype.val_injective
  exact Module.finite_of_fg_torsion _ (integer_torsion R M)

variable {R M} {N : Type*} [AddCommGroup N] [Module R N]

theorem finite_cokernel [Module.Finite R N] (F : M →ₗ[R] N) :
    Finite ↥(Submodule.torsion R (N ⧸ LinearMap.range F)) :=
  finite_torsion R _

end
end CommutingLifts.LieVertices.TorsionBase
