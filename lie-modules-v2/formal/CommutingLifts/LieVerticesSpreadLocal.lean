module
public import CommutingLifts.LieVerticesSpreadCopies

/-!
# Prime-local scalars inside a local ring of residue characteristic p.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms
namespace Spread

variable {n p : ℕ} [Fact p.Prime] (R : Type) [CommRing R] [IsLocalRing R]

abbrev atPrime (hp : ¬ IsUnit (p : R)) : Algebra (Zp p) R :=
  RingHom.toAlgebra (IsLocalization.lift (M := (primeIdeal p).primeCompl) (g := algebraMap ℤ R)
    fun y => MapInduce.unit_away hp y.val
      (fun h => (Ideal.mem_primeCompl_iff.mp y.property) (Ideal.mem_span_singleton.mpr h)))

variable (K : Type) [Field K] [CharP K p]

abbrev overField (p : ℕ) [Fact p.Prime] [CharP K p] : Algebra (Zp p) K :=
  atPrime K (p := p) (by rw [CharP.cast_eq_zero K p]; exact not_isUnit_zero)

end Spread

end LieVertices

end
end CommutingLifts
