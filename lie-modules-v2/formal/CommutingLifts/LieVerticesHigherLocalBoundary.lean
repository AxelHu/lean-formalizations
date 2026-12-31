module

public import CommutingLifts.LieVerticesHigherDenominator

/-!
# Detecting annihilation on localized cohomology classes
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R S G A M : Type} [CommRing R] [CommRing S] [Group G]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module S M] [Module R M]
    [Finite G] [Algebra R S] [IsScalarTower R S M]

namespace Localize

open Standard

variable (D : Submonoid R) (ρ : Rep R G A) (σ : Rep S G M)
    (f : A →ₗ[R] M) [IsLocalizedModule D f] (hf : ∀ g x, f (ρ g x) = σ g (f x))

include hf in
theorem clear (n : ℕ) (x : ix G (n+1) → A) (y : ix G n → M)
    (h : diff S G n σ y = post f x) :
    ∃ (d : D) (z : ix G n → A), diff R G n ρ z = d.val • x := by
  obtain ⟨s,v,hv⟩ := multiple D f y
  have he : post f (diff R G n ρ v - s.val • x) = 0 := by
    rw [map_sub,map_smul,← change_ring ρ σ f hf,hv,LinearMap.map_smul_of_tower,h,sub_self]
  obtain ⟨t,ht⟩ := vanishing D f _ he
  refine ⟨t*s,t.val • v,?_⟩
  rw [smul_sub,sub_eq_zero] at ht
  rw [map_smul,ht,Submonoid.coe_mul,mul_smul]

include hf in
theorem local_kill (n k : ℕ) (h : ∀ v : GroupH σ n, k • v = 0) (x : GroupH ρ n) :
    ∃ s : D, s.val • k • x = 0 := by
  let W := (model R G).window ρ n
  let V := (model S G).window σ n
  obtain ⟨z,rfl⟩ := W.rep x
  have hc : diff R G (n+1) ρ z.val = 0 := z.property
  have hd : diff S G (n+1) σ (post f z.val) = 0 :=
    (change_ring ρ σ f hf _ z.val).trans ((congrArg (post f) hc).trans (map_zero _))
  let b : V.cycles := ⟨post f z.val,hd⟩
  obtain ⟨y,hy⟩ := (V.exact_iff (k • b)).mp
    ((map_nsmul V.proj k b).trans (h _))
  have he : diff S G n σ y = post f (k • (show ix G (n+1) → A from z.val)) :=
    hy.trans (map_nsmul (post f) k _).symm
  obtain ⟨t,u,hu⟩ := clear D ρ σ f hf n _ y he
  refine ⟨t,?_⟩
  rw [← map_nsmul,← map_smul]
  exact (W.exact_iff _).mpr ⟨u,hu⟩

end Localize

end
end CommutingLifts.LieVertices.Higher
