module

public import CommutingLifts.LieVerticesChartTransferDenominators

/-!
# The actual cohomology map realizes localization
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
variable [Module R (GroupH σ n)] [IsScalarTower R S (GroupH σ n)]

include D in
theorem vanishing_class (x : GroupH ρ n) (hx : push ρ σ f hf n x = 0) :
    ∃ s : D, s.val • x = 0 := by
  obtain ⟨z,rfl⟩ := ((model R G).window ρ n).rep x
  rw [push_proj] at hx
  obtain ⟨y,hy⟩ := (((model S G).window σ n).exact_iff _).mp hx
  obtain ⟨s,u,hu⟩ := Localize.clear D ρ σ f hf n z.val y hy
  refine ⟨s,?_⟩
  rw [← map_smul]
  exact (((model R G).window ρ n).exact_iff _).mpr ⟨u,hu⟩

variable [IsLocalization D S]

/-- The map on group cohomology is a genuine localization in every degree,
including degree zero, with no finite generation condition on the module. -/
theorem push_localized : IsLocalizedModule D (push ρ σ f hf n) where
  map_units s := by
    rw [← (Algebra.lsmul R (A := S) R (GroupH σ n)).commutes]
    exact (IsLocalization.map_units S s).map _
  surj y := by
    obtain ⟨s,x,hx⟩ := multiple_class D ρ σ f hf n y
    exact ⟨⟨x,s⟩,hx.symm⟩
  exists_of_eq := by
    intro x y e
    have he : push ρ σ f hf n (x-y) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨s,hs⟩ := vanishing_class D ρ σ f hf n (x-y) he
    rw [smul_sub,sub_eq_zero] at hs
    exact ⟨s,hs⟩

end
end CommutingLifts.LieVertices.ChartTransfer
