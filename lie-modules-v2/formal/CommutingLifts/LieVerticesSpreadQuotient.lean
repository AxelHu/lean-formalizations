module
public import CommutingLifts.LieVerticesSpreadResidue
public import CommutingLifts.LieVerticesSpreadBetween
public import CommutingLifts.LieVerticesSpreadMultiplicity

/-!
# The modular quotient proposition for the canonical quotient map.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Norms NormChange IndFixed Deflation
namespace Spread

variable {n p : ℕ} [Fact p.Prime] {T : Type} [Group T] {H : Subgroup (Sn n)}
    (φ : H →* T) (hφ : Function.Surjective φ)

set_option maxHeartbeats 480000 in
theorem quotient (K : Type) [Field K] [CharP K p] (N : Subgroup H) [N.Normal]
    (V : Subgroup (H ⧸ N)) (hn : 1 ≤ n) (hv : IsPGroup p V) :
    SupportedCopies (R := K) (A := ↥(imageSpace K (QuotientGroup.mk' N))) (J := V) p
      ((imageRep K (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).comp V.subtype) :=
  modular (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    V.subtype V.subtype_injective K hn hv

end Spread

end LieVertices

end
end CommutingLifts
