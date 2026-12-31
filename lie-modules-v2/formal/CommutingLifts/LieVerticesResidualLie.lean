module
public import CommutingLifts.LieVerticesResidualModel
public import CommutingLifts.LieVerticesAllRanks

/-!
# Split residue for every indecomposable direct summand of a Lie ideal in positive characteristic.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin Flags.Partition
open scoped Flags.Partition Flags.Symmetry
namespace Residual
open _root_.CommutingLifts.LieVertices.Small
open _root_.CommutingLifts.LieVertices.Regular

variable {K : Type} [Field K] {n : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p]
    {U : Type} [AddCommGroup U] [Module K U] [Module (GroupRing K n) U]
    [IsScalarTower K (GroupRing K n) U]

include p in
theorem from_lie (hn : 1 ≤ n) (r : Retract (GroupRing K n) (lie K n) U)
    (hi : Indecomposable (GroupRing K n) U) :
    Scalar K (Sn n) U := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  obtain ⟨P,hv⟩ := exists_vertex (r.projector_primitive.mpr hi)
  have grp := vertex_p_group p r.projector_idem hv
  have v := (r.vertex hi P).mpr hv
  have s := necessary K grp hn r hi v
  let t := Nat.card (Index P (Letter n))
  have h : Nat.card (Index P (Letter n)) = t := rfl
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : Nonempty (Letter n) := ⟨x⟩
  let : Nonempty (Index P (Letter n)) := ⟨Flags.Partition.label P x⟩
  have ht : 1 ≤ t := h ▸ Nat.card_pos (α := Index P (Letter n))
  let : Nonempty (Letter t) := ⟨⟨1,mem_Icc.mpr ⟨le_rfl,ht⟩⟩⟩
  let e : Index P (Letter n) ≃ Letter t := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,h]
    simp [Letter,Nat.card_Icc])
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let S : Sylow p (MulAut P) := Classical.arbitrary _
  obtain ⟨B⟩ := Normal.Grid.exists_grid s
  obtain ⟨D,a,_⟩ := Normal.local_slice grp s K e S B hn ht
  let : FiniteDimensional K (localRep K grp).asModule :=
    Module.Finite.of_injective (localRep K grp).asModuleEquiv.toLinearMap
      (localRep K grp).asModuleEquiv.injective
  let : StablePowers (End K (localRep K grp).asModule) := StablePowers.finite_dimension K _
  obtain ⟨c,hc⟩ := lie_tracked K grp hn
  exact from_model r hi v c (hc.scalar _ _ _ _ _) a

end Residual

end LieVertices

end
end CommutingLifts
