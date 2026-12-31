module

public import CommutingLifts.LieVerticesSmithAtPrime

/-!
# Propagating the local lattice input

Constrain the norm only for p-subgroups of the ambient group.
This is exactly the input needed on stabilizers after restriction
to a Sylow subgroup of any subgroup.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Norms Dynkin

variable {G M R : Type} [Group G] [Fintype G] [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ) (ρ : Representation R G M)

def PowersAt : Prop :=
  ∀ P : Subgroup G, IsPGroup p P →
    fixed (sub ρ P) ≤ LinearMap.range (sub ρ P).norm

theorem powers_at_sub (h : PowersAt p ρ) (H : Subgroup G) : PowersAt p (sub ρ H) := by
  intro P hP v hv
  obtain ⟨y,hy⟩ := h (P.map H.subtype) (hP.map H.subtype) ((nested_fixed ρ H P).mpr hv)
  exact ⟨y,(nested_norm ρ H P y).symm.trans hy⟩

theorem covered_p_sub (h : PowersAt p ρ) (P : Subgroup G) (hP : IsPGroup p P) :
    Covered (sub ρ P) :=
  fun Q => powers_at_sub p ρ h P Q (hP.to_subgroup Q)

/-- Input for one specified prime, on the actual p-local Lie lattice. -/
abbrev NormsAt [Fact p.Prime] (n : ℕ) : Prop := PowersAt p (lieRep (Zp p) n)

end
end CommutingLifts.LieVertices.Smith
