module
public import CommutingLifts.LieVerticesLocalDefectFields
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Local rank difference over an embedding field and the residue field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

open IsLocalRing

variable [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]
    [Module.Finite R A] [Module.Free R A]
    (K : Type) [Field K] [Algebra R K] (hK : Function.Injective (algebraMap R K))
    (F : Module.End R A) {π : R} {d : ℕ}

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem nonunit_zero (hπ : ¬ IsUnit π) : algebraMap R (ResidueField R) π = 0 :=
  (residue_eq_zero_iff π).mpr ((mem_maximalIdeal π).mpr hπ)

include hK in
theorem rank_residue (hπ : ¬ IsUnit π)
    (e : Submodule.torsion R (A ⧸ LinearMap.range F) ≃ₗ[R] (Fin d → R ⧸ Ideal.span {π})) :
    finrank K (LinearMap.range (F.baseChange K)) =
      finrank (ResidueField R) (LinearMap.range (F.baseChange (ResidueField R))) + d :=
  rank_fields K (ResidueField R) hK F (nonunit_zero hπ) e

include hK in
theorem rank_residue_zero (ht : Submodule.torsion R (A ⧸ LinearMap.range F) = ⊥) :
    finrank K (LinearMap.range (F.baseChange K)) =
      finrank (ResidueField R) (LinearMap.range (F.baseChange (ResidueField R))) :=
  rank_zero K (ResidueField R) hK F ht

include hK in
theorem compare_residue (hπ : ¬ IsUnit π)
    (e : Submodule.torsion R (A ⧸ LinearMap.range F) ≃ₗ[R] (Fin d → R ⧸ Ideal.span {π}))
    (F' : Module.End R A)
    (he : F.baseChange (ResidueField R) = F'.baseChange (ResidueField R))
    (ht : Submodule.torsion R (A ⧸ LinearMap.range F') = ⊥) :
    finrank K (LinearMap.range (F.baseChange K)) =
      finrank K (LinearMap.range (F'.baseChange K)) + d :=
  compare_fields K (ResidueField R) hK F (nonunit_zero hπ) e F' he ht

include hK in
theorem difference (hπ : ¬ IsUnit π)
    (e : Submodule.torsion R (A ⧸ LinearMap.range F) ≃ₗ[R] (Fin d → R ⧸ Ideal.span {π}))
    (F' : Module.End R A)
    (he : F.baseChange (ResidueField R) = F'.baseChange (ResidueField R))
    (ht : Submodule.torsion R (A ⧸ LinearMap.range F') = ⊥) :
    finrank K (LinearMap.range (F.baseChange K)) -
      finrank K (LinearMap.range (F'.baseChange K)) = d := by
  rw [compare_residue K hK F hπ e F' he ht,Nat.add_sub_cancel_left]

end
end CommutingLifts.LieVertices.LocalDefect
