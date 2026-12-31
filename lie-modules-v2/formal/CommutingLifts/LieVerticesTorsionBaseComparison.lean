module

public import CommutingLifts.LieVerticesTorsionBaseCokernel
public import CommutingLifts.LieVerticesTorsionBaseRestrict

/-!
# Torsion commutes with localization of a presented module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TorsionBase
noncomputable section

open TensorProduct

variable {R M N : Type*} [CommRing R] [IsDomain R] (D : Submonoid R)
    (S : Type*) [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization D S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (F : M →ₗ[R] N)

/-- An actual linear equivalence on torsion in the cokernel of F. No
injectivity, freeness or finiteness of the original presentation is needed. -/
def cokernelTorsion : S ⊗[R] ↥(Submodule.torsion R (N ⧸ LinearMap.range F)) ≃ₗ[S]
    ↥(Submodule.torsion S ((S ⊗[R] N) ⧸ LinearMap.range (F.baseChange S))) := by
  let _ := extend_localized S F D
  exact torsionEquiv D S (extend S F)

theorem cokernelTorsion_tmul (s : S) (x : Submodule.torsion R (N ⧸ LinearMap.range F)) :
    (cokernelTorsion D S F (s ⊗ₜ[R] x)).val = s • extend S F x.val := by
  let _ := extend_localized S F D
  exact torsionEquiv_tmul D S (extend S F) s x

@[simp] theorem cokernelTorsion_mk (s : S) (x : N)
    (hx : Submodule.Quotient.mk x ∈ Submodule.torsion R (N ⧸ LinearMap.range F)) :
    (cokernelTorsion D S F (s ⊗ₜ[R] ⟨Submodule.Quotient.mk x,hx⟩)).val =
      Submodule.Quotient.mk (s ⊗ₜ[R] x) := by
  rw [cokernelTorsion_tmul]
  change Submodule.Quotient.mk (s • ((1 : S) ⊗ₜ[R] x)) = _
  rw [smul_tmul',smul_eq_mul,mul_one]

end
end CommutingLifts.LieVertices.TorsionBase
