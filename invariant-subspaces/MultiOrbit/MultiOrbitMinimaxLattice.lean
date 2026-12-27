module
public import MultiOrbit.MultiOrbitMinimaxUncross

@[expose] public section

namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The abstract uncrossing lemma applies to the actual commensurability
lattice, not a lattice of numerical profiles. -/
theorem actual_optimal_supports_comparable
    (A : Submodule K V) (B : T→Submodule K V)
    (hc : ∀ t,commensurable (B t) A) (l α β : ℝ)
    (p q : (commensLattice A)→₀ℝ)
    (hp : IsPrimal (fun t (U : commensLattice A)=>relCost (B t) U (1-l)) α p)
    (hq : IsPrimal (fun t (U : commensLattice A)=>relCost (B t) U (1-l)) α q)
    (hvp : lawExpect (fun U : commensLattice A=>(relativeHeight A U:ℝ)^2) p=β)
    (hvq : lawExpect (fun U : commensLattice A=>(relativeHeight A U:ℝ)^2) q=β)
    (hmax : ∀ (r : (commensLattice A)→₀ℝ),
      IsPrimal (fun t (U : commensLattice A)=>relCost (B t) U (1-l)) α r →
      lawExpect (fun U : commensLattice A=>(relativeHeight A U:ℝ)^2) r≤β)
    (a b : commensLattice A) (ha : 0<p a) (hb : 0<q b) : a≤b ∨ b≤a := by
  apply optimal_supports_comparable _ _ α β _ _ hmax p q hp hq hvp hvq a b ha hb
  · intro t U W
    have hu : commensurable (U : Submodule K V) A := U.property
    have hw : commensurable (W : Submodule K V) A := W.property
    have huw:=commens_trans hu ⟨hw.2,hw.1⟩
    exact relative_cost_sub (B t) U W (1-l) (commens_trans (hc t) ⟨hu.2,hu.1⟩)
      (commens_trans (hc t) ⟨hw.2,hw.1⟩) huw
  · intro U W huW hwU
    have hu : commensurable (U : Submodule K V) A := U.property
    have hw : commensurable (W : Submodule K V) A := W.property
    have huw:=commens_trans hu ⟨hw.2,hw.1⟩
    have hh:=height_square_gain A U W ⟨hu.2,hu.1⟩ ⟨hw.2,hw.1⟩ huw huW hwU
    change (relativeHeight A U:ℝ)^2+(relativeHeight A W:ℝ)^2<
      (relativeHeight A ((U : Submodule K V)⊓W):ℝ)^2+
      (relativeHeight A ((U : Submodule K V)⊔W):ℝ)^2
    exact_mod_cast hh

end DotExplore.MultiOrbit

end
