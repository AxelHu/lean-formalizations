module
public import MultiOrbit.MultiOrbitAugmentDesign
public import MultiOrbit.MultiOrbitInfiniteSharper

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open DotExplore.Packing DotExplore.SingleOrbit
variable {K V X G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- No-design improves the bound by one for arbitrary ambient dimension;
in the infinite-dimensional irreducible case the stronger k,k bound
holds without any design hypothesis. -/
theorem irreducible_group_multi_orbit_no_design
    (ρ : G→* (V≃ₗ[K]V)) (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (hI : ∀ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H)→H=⊥ ∨ H=⊤)
    (k : ℕ) (hk : 2≤k) (hf : ∀ x y,relFinite (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k) (hno : ¬HasIncidenceDesign (k+1) 1) :
    ∃ H : Submodule K V,(H=⊥ ∨ H=⊤) ∧ (∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k^2-1 := by
  classical
  by_cases hfin : FiniteDimensional K V
  · have hI' : irreducible (fun g=>(ρ g).toLinearMap) := by
      intro H hH
      apply hI H
      intro g
      have he := (Submodule.equivMapOfInjective _ (ρ g).injective H).finrank_eq
      exact Submodule.eq_of_le_of_finrank_eq (hH g) he.symm
    have hd' : ∀ x y,dist (B x) (B y)≤k := by
      intro x y
      rw [←relDist_eq_dist]
      exact hd x y
    obtain ⟨H,h0,hInv,hbound⟩:=irreducible_multi_orbit_no_design B ρ π hm hI' k hk hd' hno
    refine ⟨H,h0,hInv,fun x=>?_⟩
    have hh:=hbound x
    rw [←relDist_eq_dist,←relDist_eq_dist] at hh
    exact ⟨by unfold relFinite; infer_instance,by unfold relFinite; infer_instance,hh⟩
  · obtain ⟨H,h0,hInv,hbound⟩:=infinite_irreducible_multi_orbit_linear ρ B π hm hI hfin k hf hd
    refine ⟨H,h0,hInv,fun x=>?_⟩
    obtain ⟨h1,h2,h3,h4⟩:=hbound x
    have hle : k≤k^2-1 := by
      have hmul : 2*k≤k*k := Nat.mul_le_mul_right k hk
      rw [pow_two]
      omega
    exact ⟨h1,h2,h3,h4.trans hle⟩
end DotExplore.MultiOrbit

end
