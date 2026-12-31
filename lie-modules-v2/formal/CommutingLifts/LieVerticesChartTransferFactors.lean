module

public import CommutingLifts.LieVerticesChartTransferIndex

/-!
# Local torsion from the ordinary p-subgroup restrictions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

variable {S G U V X : Type} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S]
    [Group G] [Fintype G] [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
    [Fintype X] [MulAction G X] {p m : ℕ} [Fact p.Prime]
    (hp : ¬ IsUnit (p : S)) (hne : (p : S) ≠ 0)
    (σ : Rep S G U) {τ : Rep S G V} (b : Monomial τ X)
    (hc : ∀ g x, (b.c g x)^m = 1)
    (h : ∀ {J : Type} [Group J] [Fintype J] (i : J →* G),
      Function.Injective i → IsPGroup p J → ByRestriction (PrimeLine.B p) (σ.comp i))

include hp hne hc h in
/-- The only decomposition hypotheses concern ordinary restrictions of σ.
The tensor factor may have coefficients of any exponent dividing m. -/
theorem factors (n : ℕ) :
    HasFactors (p : S) (Character.extra S (PrimeLine.s p) m) (GroupH (σ.tprod τ) (n+1)) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hne' : (Fintype.card (PrimeLine.B p) : S) ≠ 0 := by rwa [PrimeLine.card]
  have hp' : (Fintype.card (PrimeLine.B p)).Prime := by
    rw [PrimeLine.card]
    exact Fact.out
  have he := Higher.local_torsion σ τ P.toSubgroup (index_unit hp P)
    (restrict b P.toSubgroup) (PrimeLine.s p) (PrimeLine.generates p) hne' hp' m
    (restrict_power b P.toSubgroup hc) (stabilizer_restriction σ h P) n
  rwa [PrimeLine.card] at he

include hp hne hc h in
theorem killed (n : ℕ) (x : GroupH (σ.tprod τ) (n+1)) : (p : S) • x = 0 := by
  apply (factors hp hne σ b hc h n).killed _ x
  have he := Character.extra_dvd (PrimeLine.s p) m (PrimeLine.generates p) (R := S)
  rwa [PrimeLine.card] at he

end
end CommutingLifts.LieVertices.ChartTransfer
