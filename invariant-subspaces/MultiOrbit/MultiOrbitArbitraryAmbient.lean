module
public import MultiOrbit.MultiOrbitIrreducible

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V X G : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Actual finiteness of distance to zero is precisely finite rank. -/
theorem relative_finite_zero (A : Submodule K V) :
    relFinite A ⊥↔FiniteDimensional K A := by
  let f: V→ₗ[K](V⧸(⊥ : Submodule K V)) := (⊥ : Submodule K V).mkQ
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp (by change LinearMap.ker (⊥ : Submodule K V).mkQ=⊥; rw [Submodule.ker_mkQ])
  let e := Submodule.equivMapOfInjective f hi A
  change FiniteDimensional K (A.map f)↔FiniteDimensional K A
  exact ⟨fun h=>e.symm.finiteDimensional,fun h=>e.finiteDimensional⟩

theorem relative_finite_top_zero :
    relFinite (⊤ : Submodule K V) ⊥↔FiniteDimensional K V := by
  rw [relative_finite_zero]
  exact ⟨fun h=>(Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).finiteDimensional,
    fun h=>(Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).symm.finiteDimensional⟩

/-- Actual mixed-rank multiple-orbit result in arbitrary ambient dimension.
In infinite dimension all individual-orbit witnesses have the same
endpoint (zero or top), by pairwise commensurability. In finite dimension
the new cross-product argument gives the needed simultaneous bounds. -/
theorem irreducible_group_multi_orbit_quadratic [Group G]
    (ρ : G→* (V≃ₗ[K]V)) (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (hI : ∀ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H)→H=⊥ ∨ H=⊤)
    (k : ℕ) (hf : ∀ x y,relFinite (B x) (B y)) (hd : ∀ x y,relDist (B x) (B y)≤k) :
    ∃ H : Submodule K V,(H=⊥ ∨ H=⊤) ∧ (∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k^2 := by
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
    obtain ⟨H,h0,hInv,hbound⟩:=irreducible_multi_orbit_quadratic B ρ π hm hI' k hd'
    refine ⟨H,h0,hInv,fun x=>?_⟩
    have hh:=hbound x
    rw [←relDist_eq_dist,←relDist_eq_dist] at hh
    exact ⟨by unfold relFinite; infer_instance,by unfold relFinite; infer_instance,hh⟩
  · have hs (x : X) :
        (relFinite (⊥ : Submodule K V) (B x) ∧ relFinite (B x) ⊥ ∧
          relDist ⊥ (B x)≤k ∧ relDist (B x) ⊥≤k^2) ∨
        (relFinite (⊤ : Submodule K V) (B x) ∧ relFinite (B x) ⊤ ∧
          relDist ⊤ (B x)≤k ∧ relDist (B x) ⊤≤k^2) := by
      have hf' (g : G) : relFinite (B x) ((B x).map (ρ g).toLinearMap) := by
        rw [hm]; exact hf x _
      have hd' (g : G) : relDist (B x) ((B x).map (ρ g).toLinearMap)≤k := by
        rw [hm]; exact hd x _
      obtain ⟨H,hInv,hh⟩:=group_orbit_quadratic ρ (B x) k hf' hd'
      rcases hI H hInv with h|h
      · exact Or.inl (h ▸ hh)
      · exact Or.inr (h ▸ hh)
    have hnot (x y : X) (hx : relFinite (B x) ⊥) (hy : relFinite ⊤ (B y)) : False := by
      have h1 := (relFinite_triangle hy (hf y x)).1
      have h2 := (relFinite_triangle h1 hx).1
      exact hfin (relative_finite_top_zero.mp h2)
    by_cases hex : ∃ x,relFinite (B x) ⊥
    · obtain ⟨x,hx⟩:=hex
      refine ⟨⊥,Or.inl rfl,fun g=>by simp,fun y=>?_⟩
      rcases hs y with hh|hh
      · exact hh
      · exact (hnot x y hx hh.1).elim
    · refine ⟨⊤,Or.inr rfl,fun g=>by rw [Submodule.map_top,LinearMap.range_eq_top.mpr (ρ g).surjective],fun y=>?_⟩
      rcases hs y with hh|hh
      · exact (hex ⟨y,hh.2.1⟩).elim
      · exact hh

end DotExplore.MultiOrbit

end
