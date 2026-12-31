module
public import CommutingLifts.LieVerticesTateSupported
public import CommutingLifts.LieVerticesTateIdentity
public import CommutingLifts.LieVerticesChartTransferIndex

/-!
# Uniform twisted Tate factors on the restriction of the Lie lattice to an arbitrary subgroup.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Higher
namespace TransferZero

variable {R G : Type} [CommRing R] [IsDomain R] [CharZero R] [Group G] [Fintype G]
    {p m : ℕ} [Fact p.Prime] {q : R}

variable {V : Type} [AddCommGroup V] [Module R V] [IsLocalRing R]

theorem sylow (hp : ¬IsUnit (p : R)) (hq : Factor p m q) (ρ : Rep R G V)
    (χ : G →* Rˣ) (hc : ∀ g, (χ g)^m = 1) (P : Sylow p G)
    (hs : Deflation.SupportedCopies (R := R) p (sub ρ P.toSubgroup)) :
    HasFactors q q (Tate (twist ρ χ)) := by
  apply summand P.toSubgroup (ChartTransfer.index_unit hp P)
  have he : sub (twist ρ χ) P.toSubgroup =
      twist (sub ρ P.toSubgroup) (χ.comp P.toSubgroup.subtype) := by
    ext g x
    rfl
  rw [he]
  exact supported (ρ := sub ρ P.toSubgroup) (χ.comp P.toSubgroup.subtype) (fun x => hc x.val) hq hs

open Dynkin Smith

theorem restriction {n : ℕ} (hp : ¬IsUnit (p : R)) (hq : Factor p m q) (hn : 1 ≤ n)
    (H : Subgroup (Sn n)) (χ : H →* Rˣ) (hc : ∀ g, (χ g)^m = 1) :
    HasFactors q q (Tate (R := R) (G := ↥H) (M := ↥(ideal (element R n)))
      (twist (sub (lieRep R n) H) χ)) := by
  let P : Sylow p H := Classical.arbitrary _
  have h := restrictions R hp hn P.toSubgroup.subtype P.toSubgroup.subtype_injective P.isPGroup
  exact sylow (V := ↥(ideal (element R n))) hp hq (Spread.model R H) χ hc P h

end TransferZero

end LieVertices

end
end CommutingLifts
