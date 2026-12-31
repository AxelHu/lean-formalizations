module
public import CommutingLifts.LieVerticesNormalFlags

/-!
# The upper interval uses conjugation, independently of the section
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction FlagAction
namespace Flags.Partition
open scoped Symmetry TensorProduct
namespace Normal
variable {G X : Type} [Group G] [MulAction G X] {P : Subgroup G}

def onSubgroups {U : Type} [Group U] (σ : MulAut U) : Subgroup U ≃o Subgroup U where
  toFun R := R.map σ.toMonoidHom
  invFun R := R.map σ.symm.toMonoidHom
  left_inv R := by
    ext x
    rw [Subgroup.mem_map_equiv,Subgroup.mem_map_equiv,MulEquiv.symm_symm,
      MulEquiv.symm_apply_apply]
  right_inv R := by
    ext x
    rw [Subgroup.mem_map_equiv,Subgroup.mem_map_equiv,MulEquiv.symm_symm,
      MulEquiv.apply_symm_apply]
  map_rel_iff' := by
    intro R T
    exact Subgroup.map_le_map_iff_of_injective σ.injective

theorem subgroup (g : NormGroup P) (s : Inv P X) (a : X) :
    block (g.val • a) (stable X g s) = onSubgroups (P.normalizerMonoidHom g) (block a s) := by
  let σ := P.normalizerMonoidHom g
  ext u
  obtain ⟨h,rfl⟩ := σ.surjective u
  change s.val (g.val⁻¹ • g.val • a) (g.val⁻¹ • σ h • g.val • a) ↔
    σ h ∈ (block a s).map σ.toMonoidHom
  rw [Subgroup.mem_map_equiv,MulEquiv.symm_apply_apply,show σ h • g.val • a =
    g.val • h • a from conjugation g h a,inv_smul_smul,inv_smul_smul]
  rfl

theorem onLower (g : NormGroup P) (y : Sections P X) (v : Setoid (Index P X)) :
    stable X g (lower y v) = lower (permute P X g y) (translate (slots P X g) v) := by
  apply Subtype.ext
  apply Setoid.ext
  intro i j
  change (y.val.val (g.val⁻¹ • i) (g.val⁻¹ • j) ∧
      v (label P (g.val⁻¹ • i)) (label P (g.val⁻¹ • j))) ↔
    (y.val.val (g.val⁻¹ • i) (g.val⁻¹ • j) ∧
      v ((slots P X g)⁻¹ (label P i)) ((slots P X g)⁻¹ (label P j)))
  rw [← map_inv, on_label, on_label]
  rfl

theorem onUpper {p : ℕ} (g : NormGroup P) (y : Sections P X) (a : X)
    (s : Supported P X p) (V : Subgroup P) :
    stable X g (upper a s y V) =
      upper a s (permute P X g y) (onSubgroups (P.normalizerMonoidHom g) V) := by
  let t := permute P X g y
  have h : t.val ≤ stable X g (upper a s y V) :=
    (stable X g).monotone ((chart a y).under (free_block a s y) V)
  symm
  apply (chart a t).unique (free_block a s t) h
  change block a _ = _
  rw [independent a t _ h s.1 (g.val • a),subgroup]
  exact congrArg (onSubgroups (P.normalizerMonoidHom g))
    ((chart a y).sub_upper (free_block a s y) V)

end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
