module
public import CommutingLifts.LieVerticesStableHomSplit
public import CommutingLifts.LieVerticesStableHomTorsion

/-!
# Stable morphisms into the Lie lattice, over an arbitrary domain of characteristic zero.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms Dynkin
namespace StableHom

variable {R M : Type} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
    [Projective R M] {n : ℕ} (ρ : Representation R (Sn n) M)

def lieEquiv (hn : 1 ≤ n) :
    Tate (M := M →ₗ[R] ↥(ideal (element R n))) (R := R) (G := Sn n) (ρ.linHom (lieRep R n))
      ≃ₗ[R] Submodule.torsion R (Dual R M ⧸ (ρ.asAlgebraHom (element R n)).dualMap.range) :=
  torsionEquiv ρ _ (saturated R hn)

end StableHom

end LieVertices

end
end CommutingLifts
