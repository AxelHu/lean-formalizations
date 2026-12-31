module
public import CommutingLifts.LieVerticesNormalSides
public import CommutingLifts.LieVerticesIntervalAction

/-!
# Separate formulas on homology for the two factor actions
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

variable [Fintype X] [Fintype G] (K : Type) [Field K] {p : ℕ}

def lowerAction (P : Subgroup G) (X : Type) [MulAction G X] [Fintype X] :
    Representation K (Equiv.Perm (Index P X)) (OrbitCoh K P X) :=
  outer (d := Symmetry.mat (Setoid (Index P X)) K)
    (Symmetry.matrix K) (square K _ _)

scoped instance subgroupSymmetry {U : Type} [Group U] :
    Symmetry (MulAut U) (Subgroup U) where
  relabel := onSubgroups
  identity V := by
    ext u
    exact Subgroup.mem_map_equiv
  product g h V := by
    ext u
    change u ∈ V.map (g*h).toMonoidHom ↔
      u ∈ (V.map h.toMonoidHom).map g.toMonoidHom
    simp only [Subgroup.mem_map_equiv]
    rfl

def upperAction (U : Type) [Group U] [Fintype U] :
    Representation K (MulAut U) (Building K U) :=
  outer (d := Symmetry.mat (Subgroup U) K) (Symmetry.matrix K) (square K _ _)

omit [Fintype G] in
theorem left_action (g : NormGroup P) (y : Sections P X) (x : OrbitCoh K P X) :
    Send.byIso K (stable X g) (stable X g).map_bot
      (show stable X g y.val = (permute P X g y).val from rfl) (leftSide K y x) =
      leftSide K (permute P X g y) (lowerAction K P X (slots P X g) x) := by
  let z := permute P X g y
  let u : Setoid (Index P X) ≃o Setoid (Index P X) := translate (slots P X g)
  have h : lowerAction K P X (slots P X g) x =
      Send.byIso K u u.map_bot u.map_top x :=
    Symmetry.outer_eq K (slots P X g) x
  rw [h]
  exact Send.diagram (lower y) (minimum y) (maximum y) (full y)
    (lower z) (minimum z) (maximum z) (full z) u u.map_bot u.map_top
    (stable X g) (stable X g).map_bot rfl (onLower g y) x

theorem right_action (g : NormGroup P) (y : Sections P X) (a : X) (s : Supported P X p)
    (x : Building K P) :
    Send.byIso K (stable X g)
      (show stable X g y.val = (permute P X g y).val from rfl) (stable X g).map_top
      (rightSide K a s y x) =
      rightSide K a s (permute P X g y) (upperAction K P (P.normalizerMonoidHom g) x) := by
  let z := permute P X g y
  let u := onSubgroups (P.normalizerMonoidHom g)
  have h : upperAction K P (P.normalizerMonoidHom g) x =
      Send.byIso K u u.map_bot u.map_top x :=
    Symmetry.outer_eq K (P.normalizerMonoidHom g) x
  rw [h]
  let h₁ := free_block a s y
  let h₂ := free_block a s z
  exact Send.diagram (upper a s y) ((chart a y).minimum h₁) ((chart a y).maximum h₁)
    ((chart a y).full h₁)
    (upper a s z) ((chart a z).minimum h₂) ((chart a z).maximum h₂) ((chart a z).full h₂)
    u u.map_bot u.map_top (stable X g) rfl (stable X g).map_top (onUpper g y a s) x

end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
