module
public import SingleOrbit.SingleOrbitNearActual

@[expose] public section

open Module
namespace DotExplore.SingleOrbit
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- Direct reader for a genuine linear representation of a group.
The hypothesis is only the one anchor displacement in each direction
along the group (all inverse elements are included). -/
theorem group_orbit_quadratic (ρ : G→* (V≃ₗ[K]V)) (A : Submodule K V) (k : ℕ)
    (hf : ∀ g,relFinite A (A.map (ρ g).toLinearMap))
    (hd : ∀ g,relDist A (A.map (ρ g).toLinearMap)≤k) :
    ∃ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H) ∧
      relFinite H A ∧ relFinite A H ∧ relDist H A≤k ∧ relDist A H≤k^2 := by
  let B (g : G):=A.map (ρ g).toLinearMap
  let π (g : G):=Equiv.mulLeft g
  have hm (g x : G) : (B x).map (ρ g).toLinearMap=B (π g x) := by
    unfold B π
    change (A.map (ρ x).toLinearMap).map (ρ g).toLinearMap=A.map (ρ (g*x)).toLinearMap
    rw [←Submodule.map_comp,map_mul]
    rfl
  have htrans (x y : G) : ∃ g,π g x=y := by
    refine ⟨y*x⁻¹,?_⟩
    change (y*x⁻¹)*x=y
    simp [mul_assoc]
  have hB1 : B 1=A := by unfold B; rw [map_one]; simp
  have hmap (x y : G) : (B x).map (ρ x⁻¹).toLinearMap=A ∧
      (B y).map (ρ x⁻¹).toLinearMap=B (x⁻¹*y) := by
    rw [hm,hm]
    change B (x⁻¹*x)=A ∧ B (x⁻¹*y)=B (x⁻¹*y)
    rw [inv_mul_cancel,hB1]
    exact ⟨rfl,rfl⟩
  have hf' (x y : G) : relFinite (B x) (B y) := by
    apply (relFinite_map (ρ x⁻¹).toLinearMap _ _
      (by rw [LinearMap.ker_eq_bot.mpr (ρ x⁻¹).injective]; exact bot_le)).mp
    rw [(hmap x y).1,(hmap x y).2]
    exact hf _
  have hd' (x y : G) : relDist (B x) (B y)≤k := by
    rw [←relDist_equiv_map (ρ x⁻¹) (B x) (B y),(hmap x y).1,(hmap x y).2]
    exact hd _
  obtain ⟨H,hInv,hbounds⟩ := arbitrary_single_orbit_bounds B ρ π hm htrans k hf' hd'
  have hh:=hbounds 1
  rw [hB1] at hh
  exact ⟨H,hInv,hh⟩
end DotExplore.SingleOrbit

end
