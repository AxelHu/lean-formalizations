module
public import CommutingLifts.LieVerticesOrbitTest
public import CommutingLifts.LieVerticesNorms
public import CommutingLifts.LieVerticesTraceTest

/-!
# Detecting the regular representation by a subgroup norm
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Steinberg
variable {K G M : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    {p : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G}

/-- A nonzero projective has nonzero norm even on restriction to a p-subgroup. -/
theorem projective_norm (grp : IsPGroup p P) [Nontrivial M]
    (h : Projective (MonoidAlgebra K G) M) :
    ∃ v : M, (∑ g : P, act K G M g.val v) ≠ 0 := by
  obtain ⟨u,hu⟩ := projective_trace (K := K) h
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  obtain ⟨w,hw,_,hfix⟩ := Packet.kernel_fixed grp ((act K G M).comp P.subtype)
    0 (fun g a => (map_zero _).symm) x hx rfl
  have eq := LinearMap.congr_fun hu w
  rw [LinearMap.sum_apply,← Equiv.sum_comp (Equiv.inv G),Norms.sum_cosets P] at eq
  by_contra! bad
  apply hw
  change _ = w at eq
  rw [← eq]
  apply sum_eq_zero
  intro q _
  let z := (rep q)⁻¹
  have hzero := bad (act K G M z (u (act K G M z⁻¹ w)))
  rw [← hzero,← Equiv.sum_comp (Equiv.inv P)
    (fun g => act K G M g.val (act K G M z (u (act K G M z⁻¹ w))))]
  apply sum_congr rfl
  intro g _
  have hh : act K G M g.val w = w := hfix g
  change act K G M (rep q * g.val)⁻¹ (u (act K G M ((rep q * g.val)⁻¹)⁻¹ w)) =
    act K G M (g.val⁻¹) (act K G M z (u (act K G M z⁻¹ w)))
  rw [inv_inv,mul_inv_rev,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hh]
  simp only [z,inv_inv]

theorem norm_in_ambient (grp : IsPGroup p P)
    (U : Submodule (MonoidAlgebra K G) M) [Nontrivial U]
    (h : Projective (MonoidAlgebra K G) U) :
    ∃ x : M, (∑ g : P, act K G M g.val x) ≠ 0 := by
  obtain ⟨x,hx⟩ := projective_norm (K := K) grp h
  refine ⟨x.val,fun he => hx (Subtype.ext ?_)⟩
  change U.subtype (∑ g : P, act K G U g.val x) = 0
  rw [map_sum]
  exact he

end Steinberg

end LieVertices

end
end CommutingLifts
