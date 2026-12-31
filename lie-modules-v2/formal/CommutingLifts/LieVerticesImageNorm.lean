module
public import CommutingLifts.LieVerticesSuccessiveNorm
public import CommutingLifts.LieVerticesRealize

/-!
# A relative projectivity test inside a local model
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Beyond
variable {K G M Y : Type} [Group G] [Fintype G] [Field K] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    [Fintype (Weyl P)]

theorem identity (c : Model K P M Y) (U : Subgroup (Weyl P))
    (h : ∀ V ≤ U, V ≠ ⊥ → Subsingleton (Brauer (pre V) (End K M))) :
    NormImage U (1 : End K Y) := by
  have e := by_stabilizers U c.iso.toRingHom c.natural h 1 (fun g => smul_one _)
  rwa [map_one,map_one] at e

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem active [Nontrivial Y] (c : Model K P M Y) (U : Subgroup (Weyl P))
    (grp : IsPGroup p U)
    (h : ∀ V ≤ U, V ≠ ⊥ → Subsingleton (Brauer (pre V) (End K M))) :
    ∃ y, (∑ g : U, act K (Weyl P) Y g.val y) ≠ 0 := by
  obtain ⟨u,hu⟩ := identity c U h
  obtain ⟨x,hx⟩ := exists_ne (0 : Y)
  obtain ⟨w,hw,_,hfix⟩ := Packet.kernel_fixed grp ((act K (Weyl P) Y).comp U.subtype)
    0 (fun g a => (map_zero _).symm) x hx rfl
  refine ⟨u w,?_⟩
  have eq := LinearMap.congr_fun hu w
  rw [LinearMap.sum_apply] at eq
  refine ne_of_eq_of_ne (Eq.trans ?_ eq) hw
  apply sum_congr rfl
  intro g _
  change _ = act K (Weyl P) Y g.val (u (act K (Weyl P) Y g.val⁻¹ w))
  rw [show act K (Weyl P) Y g.val⁻¹ w = w from hfix g⁻¹]

end Beyond

end LieVertices

end
end CommutingLifts
