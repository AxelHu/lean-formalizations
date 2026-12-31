module
public import CommutingLifts.LieVerticesAffCharAffine
public import CommutingLifts.LieVerticesIntegralAffine

/-!
# The exact norm ideal for the elementary affine source
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Relative Norms Module
open scoped Pointwise Source.Elementary Relative.Affine Flags.Flat.Shift

variable {G R : Type} [Group G] [Fintype G] [CommRing R] [IsDomain R] [CharZero R]
    {p : ℕ} [Fact p.Prime] (h : Source.Elementary G p)
    (χ : G →* Rˣ) (g : G) (hg : χ g ≠ 1)

omit [Fintype G] [Fact p.Prime] in
theorem elementary_regular :
    letI := h.abelian
    Function.Bijective h.action.move :=
  letI := h.abelian
  ⟨fun _ _ he => congrArg Additive.toMul he,fun v => ⟨v.toMul,rfl⟩⟩

include hg in
/-- Fourier norm on the integral affine lattice, with the inverse-character twist. -/
theorem norm_range :
    LinearMap.range (twist (h.translation R) χ).norm =
      (1 - (χ g : R)) • fixed (twist (h.translation R) χ) := by
  let := h.abelian
  let := h.vector
  exact shift_norm_range h.action (elementary_regular h) χ h g hg

end
end CommutingLifts.LieVertices.AffChar
