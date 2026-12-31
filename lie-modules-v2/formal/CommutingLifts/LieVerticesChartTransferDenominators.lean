module

public import CommutingLifts.LieVerticesChartTransferCochains

/-!
# Clearing denominators for cocycles as well as cohomology classes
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

/-- First clear the entries, then clear their differential. The second
denominator may be necessary when the original coefficients have torsion. -/
theorem multiple_cycle (y : ((model S G).window σ n).cycles) :
    ∃ (s : D) (x : ((model R G).window ρ n).cycles),
      cycle ρ σ f hf n x = (algebraMap R S s.val) • y := by
  obtain ⟨s,x,hx⟩ := Localize.multiple D f (show ix G (n+1) → M from y.val)
  have hy : diff S G (n+1) σ y.val = 0 := y.property
  have hd : post f (diff R G (n+1) ρ x) = 0 := by
    rw [← change_ring ρ σ f hf,hx,LinearMap.map_smul_of_tower,hy,smul_zero]
  obtain ⟨t,ht⟩ := Localize.vanishing D f _ hd
  have hz : diff R G (n+1) ρ (t.val • x) = 0 := by rw [map_smul,ht]
  refine ⟨t*s,⟨t.val • x,hz⟩,?_⟩
  apply Subtype.ext
  funext i
  change f (t.val • x i) = algebraMap R S (t*s).val • y.val i
  have e : f (x i) = s.val • y.val i := congrFun hx i
  rw [map_smul,e,IsScalarTower.algebraMap_smul,Submonoid.coe_mul,mul_smul]

variable [Module R (GroupH σ n)] [IsScalarTower R S (GroupH σ n)]

theorem multiple_class (y : GroupH σ n) :
    ∃ (s : D) (x : GroupH ρ n), push ρ σ f hf n x = s.val • y := by
  obtain ⟨y,rfl⟩ := ((model S G).window σ n).rep y
  obtain ⟨s,x,hx⟩ := multiple_cycle D ρ σ f hf n y
  refine ⟨s,((model R G).window ρ n).proj x,?_⟩
  rw [push_proj,hx,map_smul,IsScalarTower.algebraMap_smul]

end
end CommutingLifts.LieVertices.ChartTransfer
