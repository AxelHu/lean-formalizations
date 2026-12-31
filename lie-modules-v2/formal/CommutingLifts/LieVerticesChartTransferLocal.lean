module

public import CommutingLifts.LieVerticesChartTransferEquivariance
public import CommutingLifts.LieVerticesChartTransferFactors

/-!
# Local charts for tensoring by a monomial representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

variable {R S G A M U X : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Fintype G] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [Module S U] [IsScalarTower R S U]
    [Fintype X] [MulAction G X] {p m : ℕ} [Fact p.Prime]
    [IsDomain S] [IsPrincipalIdealRing S] [IsLocalRing S]
    (D : Submonoid R) (hp : ¬ IsUnit (p : S)) (hne : (p : S) ≠ 0)
    (ρ : Rep R G A) {τ : Rep R G M} (b : Monomial τ X) (hc : ∀ g x, (b.c g x)^m = 1)
    (σ : Rep S G U) (f : A →ₗ[R] U) [IsLocalizedModule D f]
    (move : ∀ g x, f (ρ g x) = σ g (f x))
    (h : ∀ {J : Type} [Group J] [Fintype J] (i : J →* G),
      Function.Injective i → IsPGroup p J → ByRestriction (PrimeLine.B p) (σ.comp i))

include hp hne hc move h in
/-- A model of the first factor over the local PID suffices to construct
the entire chart. Neither factor has to be given by a matrix model. -/
theorem chart_local : Chart D (ρ.tprod τ) p m := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  exact Chart.tensor (PrimeLine.s p) (PrimeLine.generates p) (PrimeLine.card p) hne
    σ (CycleCount.baseRep S τ) (tensor S M f) (tensor_localized S M f D)
    (tensor_move τ f move) P.toSubgroup (index_unit hp P)
    (restrict (CycleCount.base b S) P.toSubgroup)
    (restrict_power _ _ (base_power b S hc)) (stabilizer_restriction σ h P)

end
end CommutingLifts.LieVertices.ChartTransfer
