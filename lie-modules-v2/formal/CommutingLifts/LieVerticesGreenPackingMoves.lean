module
public import CommutingLifts.LieVerticesGreenPacking

/-!
# The tensor label is a retract with the signed action in section coordinates.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
open Flags.Partition Flags.Partition.Normal
namespace Green
open scoped Flags.Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
open _root_.CommutingLifts.LieVertices.Regular

variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    {T : Type} [AddCommGroup T] [Module K T] [Module (MonoidAlgebra K (Sn t)) T]
    [IsScalarTower K (MonoidAlgebra K (Sn t)) T]
local notation "F" => Sections P (Letter n)
local notation "D₀" => Grid.D P

variable (B : Grid P (Letter n)) (a : Letter n)

variable [Nonempty (Letter t)] (ht : 1 ≤ t)
    (r : Retract (MonoidAlgebra K (Sn t)) (lie K t) T)

variable [Finite (Sections P (Letter n))]

theorem get_put (x : F → W ⊗[K] T) :
    get grp s K e a ht r (put grp s K e a ht r x) = x := by
  apply pin_induction (LinearEquiv.refl K _)
    (P := fun x => get grp s K e a ht r (put grp s K e a ht r x) = x)
    (by rw [map_zero,map_zero]) _ _ x
  · intro u v hu hv
    rw [map_add,map_add,hu,hv]
  intro i v w
  change get grp s K e a ht r (put grp s K e a ht r (Pi.single i (w ⊗ₜ[K] v))) =
    Pi.single i (w ⊗ₜ[K] v)
  rw [put_single,get_single,LinearEquiv.apply_symm_apply,r.left]

theorem put_move (g : Weyl P) (x : F → W ⊗[K] T) :
    act K (Weyl P) Y g (put grp s K e a ht r x) =
      put grp s K e a ht r ((chart s B a).move (orientation K P) (labelRep K e T) g x) := by
  apply pin_induction (LinearEquiv.refl K _)
    (P := fun x => act K (Weyl P) Y g (put grp s K e a ht r x) =
      put grp s K e a ht r ((chart s B a).move (orientation K P) (labelRep K e T) g x))
    (by simp only [map_zero]) _ _ x
  · intro u v hu hv
    rw [map_add,map_add,map_add,map_add,hu,hv]
  intro i v w
  rw [pin_apply,LinearEquiv.refl_apply,put_single,pin_action,from_lie,move_pure,
    Pi.single_smul',map_smul,map_smul,put_single,act_apply,act_apply,map_smul r.i]

theorem get_move (g : Weyl P) (y : Y) :
    get grp s K e a ht r (act K (Weyl P) Y g y) =
      (chart s B a).move (orientation K P) (labelRep K e T) g (get grp s K e a ht r y) := by
  apply pin_induction (coordinates grp s K a)
    (P := fun y => get grp s K e a ht r (act K (Weyl P) Y g y) =
      (chart s B a).move (orientation K P) (labelRep K e T) g (get grp s K e a ht r y))
    (by simp only [map_zero]) _ _ y
  · intro u v hu hv
    rw [map_add,map_add,map_add,map_add,hu,hv]
  intro i w z
  have hr (u : K) (x : lie K t) : r.r (u • x) = u • r.r x :=
    map_smul (r.r.restrictScalars K) u x
  rw [pin_action,get_single,get_single,to_lie,move_pure,hr,TensorProduct.tmul_smul,
    act_apply,act_apply,map_smul r.r]

def system : (chart s B a).Section (orientation K P) (labelRep K e T) Y where
  put := put grp s K e a ht r
  get := get grp s K e a ht r
  left := get_put grp s K e a ht r
  put_move := put_move grp s K e B a ht r
  get_move := get_move grp s K e B a ht r

end Green

end LieVertices

end
end CommutingLifts
