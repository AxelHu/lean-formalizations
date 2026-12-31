module
public import CommutingLifts.LieVerticesSpreadSection
public import CommutingLifts.LieVerticesSpreadLocal

/-!
# Modular deflation uses the actual norm image, and characteristic-zero deflation uses all invariants.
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
variable {J : Type} [Group J] [Fintype J] (i : J →* T) (hi : Function.Injective i)

include hi in
set_option maxHeartbeats 480000 in
theorem modular (K : Type) [Field K] [CharP K p] (hn : 1 ≤ n) (hj : IsPGroup p J) :
    SupportedCopies (R := K) (A := ↥(imageSpace K φ)) (J := J) p
      ((imageRep K φ hφ).comp i) := by
  let := overField K p
  exact image_section φ hφ i hi K hn hj

include hi in
theorem local_section (S : Type) [CommRing S] [IsDomain S] [IsLocalRing S] [CharZero S]
    (hp : ¬IsUnit (p : S)) (hn : 1 ≤ n) (hj : IsPGroup p J) :
    SupportedCopies (R := S) (A := ↥(fixedSpace S φ)) (J := J) p
      ((quotientLie S φ hφ).comp i) := by
  let := atPrime S hp
  exact fixed_section φ hφ i hi S hn hj
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

include hi in
theorem for_chart (S : Type) [CommRing S] [IsDomain S] [IsLocalRing S] [CharZero S]
    (hp : ¬IsUnit (p : S)) (hn : 1 ≤ n) (hj : IsPGroup p J) :
    Higher.ByRestriction (A := ↥(fixedSpace S φ)) (R := S) (G := J) (Higher.PrimeLine.B p)
      ((quotientLie S φ hφ).comp i) :=
  by_restriction (local_section φ hφ i hi S hp hn hj)

end Spread

end LieVertices

end
end CommutingLifts
