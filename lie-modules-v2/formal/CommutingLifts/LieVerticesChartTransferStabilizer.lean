module

public import CommutingLifts.LieVerticesHigherChart
public import CommutingLifts.LieVerticesHigherIndexBound
public import Mathlib.GroupTheory.Sylow

/-!
# Ordinary restriction to the stabilizers inside a Sylow subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open MulAction

section
variable {S G M X : Type} [CommRing S] [Group G] [AddCommGroup M] [Module S M]
    [MulAction G X] {τ : Rep S G M} (b : Monomial τ X) (P : Subgroup G)

/-- A monomial basis restricts unchanged along a subgroup inclusion. -/
def restrict : Monomial (Norms.sub τ P) X where
  basis := b.basis
  c g := b.c g.val
  move g := b.move g.val

theorem restrict_power {m : ℕ} (hc : ∀ g x, (b.c g x)^m = 1) (g : P) (x : X) :
    ((restrict b P).c g x)^m = 1 := hc g.val x
end

variable {S G U : Type} [CommRing S] [Group G] [Fintype G] [AddCommGroup U] [Module S U]
    {p : ℕ} [Fact p.Prime] (σ : Rep S G U)
    (h : ∀ {J : Type} [Group J] [Fintype J] (i : J →* G),
      Function.Injective i → IsPGroup p J → ByRestriction (PrimeLine.B p) (σ.comp i))

include h in
/-- The only ordinary decompositions used below are on subgroups of a Sylow subgroup. -/
theorem sylow_subgroup (P : Sylow p G) (J : Subgroup P) :
    ByRestriction (PrimeLine.B p) (Norms.sub (Norms.sub σ P.toSubgroup) J) :=
  h (P.toSubgroup.subtype.comp J.subtype)
    (P.toSubgroup.subtype_injective.comp J.subtype_injective) (P.isPGroup.to_subgroup J)

include h in
theorem stabilizer_restriction {X : Type} [MulAction G X] (P : Sylow p G) (x : X) :
    ByRestriction (PrimeLine.B p)
      (Norms.sub (Norms.sub σ P.toSubgroup) (stabilizer P x)) :=
  sylow_subgroup σ h P (stabilizer P x)

end
end CommutingLifts.LieVertices.ChartTransfer
