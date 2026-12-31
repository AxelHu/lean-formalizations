module
public import CommutingLifts.LieVerticesStableHomSaturation

/-!
# Stable equivariant maps into a saturated principal ideal compute the actual cokernel torsion.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MonoidAlgebra Smith Norms
namespace StableHom

variable {R G M V : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (ρ : Representation R G M)
variable (w : A R G)

open scoped nonZeroDivisors

def reduce : maps ρ (action w) →ₗ[R] Dual R M ⧸ (ρ.asAlgebraHom w).dualMap.range :=
  (ρ.asAlgebraHom w).dualMap.range.mkQ.comp (access ρ w)

variable [Fintype G] [Projective R M]

theorem kernel : (reduce ρ w).ker = Norms.image (M := M →ₗ[R] ↥(ideal w)) (R := R) (G := G) (ρ.linHom (action w)) := by
  ext f
  rw [trace_iff,LinearMap.mem_ker]
  exact Submodule.Quotient.mk_eq_zero _

variable [IsDomain R] [CharZero R]

theorem torsion_range (hw : Saturates w) :
    (reduce ρ w).range = Submodule.torsion R (Dual R M ⧸ (ρ.asAlgebraHom w).dualMap.range) := by
  ext y
  constructor
  · rintro ⟨f,rfl⟩
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨(Fintype.card G : R),
      mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩,?_⟩
    change (Fintype.card G : R) • ((ρ.asAlgebraHom w).dualMap.range.mkQ (access ρ w f)) = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (order_in_range ρ w f)
  · obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    intro h
    obtain ⟨r,hr⟩ := (Submodule.mem_torsion_iff _).mp h
    change (ρ.asAlgebraHom w).dualMap.range.mkQ (r.val • f) = 0 at hr
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hr
    obtain ⟨a,rfl⟩ := into_maps ρ w hw (mem_nonZeroDivisors_iff_ne_zero.mp r.property) hu
    exact ⟨a,rfl⟩

def quotient_range {Y : Type} [AddCommGroup Y] [Module R Y]
    (σ : Representation R G V) (f : maps ρ σ →ₗ[R] Y) (N : Submodule R Y)
    (hk : f.ker = Norms.image (ρ.linHom σ)) (hi : f.range = N) :
    Tate (M := M →ₗ[R] V) (R := R) (G := G) (ρ.linHom σ) ≃ₗ[R] N :=
  (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hi))

def torsionEquiv (hw : Saturates w) :
    Tate (M := M →ₗ[R] ↥(ideal w)) (R := R) (G := G) (ρ.linHom (action w)) ≃ₗ[R]
      Submodule.torsion R (Dual R M ⧸ (ρ.asAlgebraHom w).dualMap.range) :=
  quotient_range (V := ↥(ideal w)) (Y := Dual R M ⧸ (ρ.asAlgebraHom w).dualMap.range)
    ρ (action w) (reduce ρ w) _ (kernel ρ w) (torsion_range ρ w hw)

end StableHom

end LieVertices

end
end CommutingLifts
