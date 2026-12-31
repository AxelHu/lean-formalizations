module
public import CommutingLifts.LieVerticesReflectSlice
public import CommutingLifts.LieVerticesRealize

/-!
# A zero Weyl norm rules out the vertex even before primitive decomposition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Cap
variable {G K M Y : Type} [Group G] [Fintype G] [Field K]
  [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
  [IsScalarTower K (MonoidAlgebra K G) M]
  {p : ℕ} [Fact p.Prime] [CharP K p] (grp : IsPGroup p G)

include grp in
theorem traced_zero (h : ∀ x, ∑ g : G, act K G M g x = 0)
    (e : invariantRing G (End K M)) (he : IsIdempotentElem e) (ht : Traced ⊥ e) :
    e = 0 := by
  apply Regular.Slice.test_invariant grp (MonoidHom.id G) e he
  intro y hy
  obtain ⟨u,hu⟩ := (from_trivial e).mp ht
  rw [← hu,LinearMap.sum_apply]
  refine Eq.trans ?_ (h (u y))
  apply sum_congr rfl
  intro g _
  change act K G M g (u (act K G M g⁻¹ y)) = _
  rw [show act K G M g⁻¹ y = y from hy g⁻¹]

variable {P : Subgroup G} [AddCommGroup Y] [Module K Y]

include grp in
theorem excludes (ρ : Representation K (Weyl P) Y)
    (c : Model K P M ρ.asModule) [Fintype (Weyl P)]
    (h : (∑ g : Weyl P, ρ g) = 0) {e : invariantRing G (End K M)}
    (he : IsIdempotentElem e) (hv : AtVertex P e) : False := by
  have hp : IsPGroup p (Weyl P) :=
    (grp.to_subgroup (NormGroup P)).to_quotient _
  apply hv.nonzero he
  apply c.realize.injective
  rw [map_zero]
  refine traced_zero hp ?_ _ ((he.map _).map _) ((c.trace_iff _).mp hv.in_norm)
  intro x
  apply ρ.asModuleEquiv.injective
  rw [map_sum,map_zero]
  have hz := LinearMap.congr_fun h (ρ.asModuleEquiv x)
  rw [LinearMap.sum_apply,LinearMap.zero_apply] at hz
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro g _
  apply ρ.asModuleEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply,Representation.asModuleEquiv_symm_map_rho,
    LinearEquiv.symm_apply_apply]
  rfl

end Cap

end LieVertices

end
end CommutingLifts
