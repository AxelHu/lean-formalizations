module
public import CommutingLifts.LieVerticesAffCharHyperplane
public import CommutingLifts.LieVerticesFlatSizes

/-!
# Freeness and rank of the nontrivial eigenlattice, including ambient rank one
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

include hg in
theorem eigen_free : Module.Free R (fixed (twist (h.translation R) χ)) :=
  Module.Free.of_equiv (eigen h χ g hg).symm

include hg in
theorem eigen_finite : Module.Finite R (fixed (twist (h.translation R) χ)) :=
  Module.Finite.equiv (eigen h χ g hg).symm

omit [CharZero R] in
include hg h in
theorem kernel_height :
    Flags.Flat.Shift.height p χ.ker = Flags.Flat.Shift.height p G - 1 := by
  let := h.abelian
  let := h.vector
  let s := h.action
  have hs := elementary_regular h
  have he := (hyperplane s χ p).finrank_quotient_add_finrank
  rw [line_rank s hs χ h g hg,(restricted (p := p) s χ).shift_rank
    (restricted_regular s hs χ),s.shift_rank hs] at he
  omega

include hg in
theorem eigen_rank :
    finrank R (fixed (twist (h.translation R) χ)) =
      Flags.Flat.size p (Flags.Flat.Shift.height p G - 1) := by
  rw [(eigen h χ g hg).finrank_eq,← kernel_height h χ g hg]
  let a := kernelElementary h χ
  let := a.abelian
  let := a.vector
  change finrank R (Affine.M p R (Additive χ.ker)) = _
  rw [Affine.rank,ZMod.card,a.action.shift_rank (elementary_regular a)]

end
end CommutingLifts.LieVertices.AffChar
