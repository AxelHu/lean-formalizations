module
public import CommutingLifts.LieVerticesTateAffine
public import CommutingLifts.LieVerticesDeflationTable

/-!
# Transfer the one-factor result through actual induced affine presentations.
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

variable {M : Type} [AddCommGroup M] [Module R M] {ρ : Rep R G M}
    (χ : G →* Rˣ) (hc : ∀ g, (χ g)^m = 1) (hq : Factor p m q)

include hc hq in
theorem induced_affine {V : Subgroup G} (h : Source.Elementary V p) :
    HasFactors q q (Tate (R := R) (G := G) (M := ↥(induced (h.translation R))) (globalTwist (h.translation R) χ)) := by
  have hv := affine hq h (χ.comp V.subtype) (fun g => hc g.val)
  exact hv.ofEquiv (shapiro (h.translation R) χ)

include hc hq in
theorem supported (d : Deflation.SupportedCopies (R := R) p ρ) :
    HasFactors q q (Tate (twist ρ χ)) := by
  obtain ⟨I,fi,Q,h,l,⟨D⟩⟩ := d
  unfold LieLattice.copies InducedCopies at D
  apply family (weighted D χ)
  intro j
  exact induced_affine χ hc hq (h j.1)

end TransferZero

end LieVertices

end
end CommutingLifts
