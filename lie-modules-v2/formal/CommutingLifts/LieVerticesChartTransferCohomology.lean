module

public import CommutingLifts.LieVerticesChartTransferTensor
public import CommutingLifts.LieVerticesChartTransferPush

/-!
# Comparison of localized cohomology and cohomology of localized coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open Cohomology Standard

variable {R S G A M : Type} [CommRing R] [CommRing S] [Group G]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module S M] [Module R M]
    [Algebra R S] [IsScalarTower R S M]
    [Finite G] (D : Submonoid R) (ρ : Rep R G A) (σ : Rep S G M) (f : A →ₗ[R] M) [IsLocalizedModule D f]
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) (n : ℕ)

open TensorProduct
variable [IsLocalization D S]

/-- The natural localization comparison, before any choice of elementary divisors. -/
def cohomology : S ⊗[R] GroupH ρ n ≃ₗ[S] GroupH σ n := by
  let _ := Module.restrictScalars R S (GroupH σ n)
  let _ := IsScalarTower.restrictScalars R S (GroupH σ n)
  exact ((isLocalizedModule_iff_isBaseChange D S _).mp (push_localized D ρ σ f hf n)).equiv

theorem cohomology_proj (s : S) (x : ((model R G).window ρ n).cycles) :
    cohomology D ρ σ f hf n (s ⊗ₜ[R] ((model R G).window ρ n).proj x) =
      s • ((model S G).window σ n).proj (cycle ρ σ f hf n x) := by
  let _ := Module.restrictScalars R S (GroupH σ n)
  let _ := IsScalarTower.restrictScalars R S (GroupH σ n)
  let H := (isLocalizedModule_iff_isBaseChange D S _).mp (push_localized D ρ σ f hf n)
  exact H.equiv_tmul s (((model R G).window ρ n).proj x)

include D hf in
theorem transfer_factors {r t : S} (h : HasFactors r t (GroupH σ n)) :
    HasFactors r t (S ⊗[R] GroupH ρ n) :=
  h.ofEquiv (cohomology D ρ σ f hf n)

end
end CommutingLifts.LieVertices.ChartTransfer
