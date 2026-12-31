module

public import CommutingLifts.LieVerticesInducedSupportCut

/-!
# Restriction of induced functions to an intermediate subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

variable {K G : Type} [Field K] [Group G] {H N : Subgroup G}
    {W : Type} [AddCommGroup W] [Module K W]
    (h : H ≤ N) (ρ : Representation K H W)

/-- Regard a representation of H as one of the corresponding subgroup of N. -/
abbrev pullRep : Representation K (H.subgroupOf N) W :=
  ρ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom

abbrev inside := indSpace K (H.subgroupOf N) (pullRep h ρ).asModule

def pullEquiv : ρ.asModule ≃ₗ[K] (pullRep h ρ).asModule :=
  ρ.asModuleEquiv.trans (pullRep h ρ).asModuleEquiv.symm

theorem pullEquiv_act (u : H.subgroupOf N) (x : ρ.asModule) :
    pullEquiv h ρ (MonoidAlgebra.of K H (Subgroup.subgroupOfEquivOfLe h u) • x) =
      MonoidAlgebra.of K (H.subgroupOf N) u • pullEquiv h ρ x := by
  obtain ⟨w, rfl⟩ := ρ.asModuleEquiv.symm.surjective x
  rw [← Representation.asModuleEquiv_symm_map_rho]
  simp only [pullEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact Representation.asModuleEquiv_symm_map_rho (pullRep h ρ) u w

theorem pullEquiv_symm_act (p : H) (x : (pullRep h ρ).asModule) :
    (pullEquiv h ρ).symm
        (MonoidAlgebra.of K (H.subgroupOf N) ((Subgroup.subgroupOfEquivOfLe h).symm p) • x) =
      MonoidAlgebra.of K H p • (pullEquiv h ρ).symm x := by
  apply (pullEquiv h ρ).injective
  have he := pullEquiv_act h ρ ((Subgroup.subgroupOfEquivOfLe h).symm p)
    ((pullEquiv h ρ).symm x)
  rw [MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
  rw [LinearEquiv.apply_symm_apply, he]

/-- Restrict the domain of an induced function from G to N. -/
def restrictN : indSpace K H ρ.asModule →ₗ[K] inside h ρ where
  toFun F := ⟨fun x => pullEquiv h ρ (F.val x.val), by
    intro x u
    let p := Subgroup.subgroupOfEquivOfLe h u
    change pullEquiv h ρ (F.val (x.val * p.val)) =
      MonoidAlgebra.of K (H.subgroupOf N) u⁻¹ • pullEquiv h ρ (F.val x.val)
    rw [F.property]
    exact pullEquiv_act h ρ u⁻¹ (F.val x.val)⟩
  map_add' F F' := Subtype.ext (funext fun x => map_add (pullEquiv h ρ) (F.val x.val) (F'.val x.val))
  map_smul' c F := Subtype.ext (funext fun x => map_smul (pullEquiv h ρ) c (F.val x.val))

theorem restrictN_apply (F : indSpace K H ρ.asModule) (x : N) :
    (restrictN h ρ F).val x = pullEquiv h ρ (F.val x.val) := rfl

theorem restrictN_shift (z : N) (F : indSpace K H ρ.asModule) :
    restrictN h ρ (shift z.val F) = shift z (restrictN h ρ F) := rfl

end
end CommutingLifts.LieVertices.InducedCorner
