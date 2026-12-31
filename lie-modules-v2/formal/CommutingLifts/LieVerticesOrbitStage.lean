module
public import CommutingLifts.LieVerticesOrbitLabel
public import CommutingLifts.LieVerticesKernelLayer

/-!
# Splitting the subgroup above an automorphism Sylow and checking its index
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
variable {n p : ℕ} {P : Subgroup (Sn n)}
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K]

open _root_.CommutingLifts.LieVertices.Regular
local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)
variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
variable (S : Sylow p (MulAut P)) (B : Grid P (Letter n))

def layer : _root_.CommutingLifts.LieVertices.Regular.Layer (Weyl P) (Sn t) where
  pr := e.permCongrHom.toMonoidHom.comp (onSlots P)
  inc := (Grid.right B).comp e.permCongrHom.symm.toMonoidHom
  split h := by
    change e.permCongrHom (onSlots P (Grid.right B (e.permCongrHom.symm h))) = h
    rw [Grid.right_inv,MulEquiv.apply_symm_apply]
  stage := S.toSubgroup.comap (linear s)
  includes h := by
    change linear s (Grid.right B (e.permCongrHom.symm h)) ∈ S.toSubgroup
    rw [Grid.right_linear]
    exact S.toSubgroup.one_mem

theorem layer_U : (layer s e S B).U = unipotent s S := by
  apply SetLike.ext
  intro g
  change (e.permCongrHom (onSlots P g) = 1 ∧ _) ↔ (onSlots P g = 1 ∧ _)
  rw [map_eq_one_iff e.permCongrHom e.permCongrHom.injective]
  rfl

theorem layer_index (hn : 1 ≤ n) :
    (layer s e S B).stage.index = S.toSubgroup.index := by
  let L := layer s e S B
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥L.stage))
  rw [Subgroup.index_mul_card,sylow_count s S hn,L.stage_card]
  rw [show L.U = unipotent s S from layer_U s e S B,
      Nat.card_congr e.permCongrHom.toEquiv,mul_comm (Nat.card (unipotent s S))]

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
