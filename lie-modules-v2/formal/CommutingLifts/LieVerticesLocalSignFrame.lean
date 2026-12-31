module
public import CommutingLifts.LieVerticesGreenPackingMoves

/-!
# A complete frame of small Lie factors in the local partition representation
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
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
local notation "F" => Sections P (Letter n)
local notation "T" => lie K t

variable (B : Grid P (Letter n)) (a : Letter n)
    [Nonempty (Letter t)] (ht : 1 ≤ t)

def fullLie (t : ℕ) :
    Retract (MonoidAlgebra K (Sn t)) (lie K t) (lie K t) :=
  ⟨LinearMap.id,LinearMap.id,fun _ => rfl⟩

variable [Finite (Sections P (Letter n))]

theorem put_get (y : Y) :
    put grp s K e a ht (fullLie K t) (get grp s K e a ht (fullLie K t) y) = y := by
  apply pin_induction (coordinates grp s K a)
    (P := fun y => put grp s K e a ht (fullLie K t) (get grp s K e a ht (fullLie K t) y) = y)
    (by rw [map_zero,map_zero]) _ _ y
  · intro u v hu hv
    rw [map_add,map_add,hu,hv]
  intro i w z
  rw [get_single,put_single]
  change pin _ i w ((smallLie K e ht).symm (smallLie K e ht z)) = _
  rw [LinearEquiv.symm_apply_apply]

def allLie : (F → W ⊗[K] T) ≃ₗ[K] Y :=
  LinearEquiv.ofLinearMap (put grp s K e a ht (fullLie K t)) (get grp s K e a ht (fullLie K t))
    (LinearMap.ext (put_get grp s K e a ht)) (LinearMap.ext (get_put grp s K e a ht (fullLie K t)))

include B in
theorem allLie_move (g : Weyl P) (i : F) (w : W) (v : T) :
    act K (Weyl P) Y g (allLie grp s K e a ht (Pi.single i (w ⊗ₜ[K] v))) =
      orientation K P (linear s g,onSlots P g) •
      allLie grp s K e a ht (Pi.single (onSections P g i)
        (upperAction K P (linear s g) w ⊗ₜ[K] act K (Sn t) T (e.permCongrHom (onSlots P g)) v)) := by
  have h := put_move grp s K e B a ht (fullLie K t) g (Pi.single i (w ⊗ₜ[K] v))
  rw [move_pure,Pi.single_smul',map_smul,
    show Path.twist K (e.permCongrHom (onSlots P g)) =
      orientation K P (linear s g,onSlots P g) from sign_renamed K e (linear s g,onSlots P g)] at h
  exact h

end Green

end LieVertices

end
end CommutingLifts
