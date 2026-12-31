module

public import CommutingLifts.LieVerticesHigherSourceFirst

/-!
# Integral reductions and the residue-field scalar structure
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Residue

variable (p : ℕ)

/-- The same quotient used in the integral recurrence is the additive
residue field when p is prime. -/
def integer : Reduction (p : ℤ) ℤ ≃ₗ[ℤ] ZMod p := by
  let f := (Int.castRingHom (ZMod p)).toAddMonoidHom.toIntLinearMap
  have h : (Adjacent.multiples (p : ℤ) (box ℤ ℤ)) = LinearMap.ker f := by
    ext x
    change (∃ y : ℤ, (p : ℤ) * y = x) ↔ (x : ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y,hy⟩ => ⟨y,hy.symm⟩,fun ⟨y,hy⟩ => ⟨y,hy.symm⟩⟩
  exact (Submodule.quotEquivOfEq _ _ h).trans
    (LinearMap.quotKerEquivOfSurjective f (ZMod.intCast_surjective (n := p)))

variable {A M : Type} [AddCommGroup A] [AddCommGroup M]

def scalar [Module (ZMod p) A] [Module (ZMod p) M] (e : A ≃ₗ[ℤ] M) :
    A ≃ₗ[ZMod p] M :=
  LinearEquiv.ofBijective (e.toLinearMap.toAddMonoidHom.toZModLinearMap p) e.bijective

def free [Module.Free ℤ A] [Module.Finite ℤ A] :
    Reduction (p : ℤ) A ≃ₗ[ℤ] (Fin (finrank ℤ A) → ZMod p) :=
  (reduceEquiv _ (Module.finBasis ℤ A).equivFun).trans
    ((splitQuotient _ _).trans (LinearEquiv.piCongrRight fun _ => integer p))

end Residue

end
end CommutingLifts.LieVertices.Higher
