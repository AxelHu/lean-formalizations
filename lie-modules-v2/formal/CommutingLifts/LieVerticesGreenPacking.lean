module
public import CommutingLifts.LieVerticesGreenSection

/-!
# Insert a small Lie retract into each transverse component of the fixed coflag module.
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

def elementIn : W ⊗[K] T →ₗ[K] Z ⊗[K] W :=
  let i := (smallLie K e ht).symm.toLinearMap.comp (r.i.restrictScalars K)
  (TensorProduct.map i (LinearMap.id : End K W)).comp (TensorProduct.comm K W T).toLinearMap

def elementOut : Z ⊗[K] W →ₗ[K] W ⊗[K] T :=
  let p := (r.r.restrictScalars K).comp (smallLie K e ht).toLinearMap
  (TensorProduct.comm K T W).toLinearMap.comp (TensorProduct.map p (LinearMap.id : End K W))

def put : (F → W ⊗[K] T) →ₗ[K] Y :=
  (coordinates grp s K a).toLinearMap.comp
    (LinearMap.pi fun i => (elementIn K e ht r).comp (LinearMap.proj i))

def get : Y →ₗ[K] (F → W ⊗[K] T) :=
  (LinearMap.pi fun i => (elementOut K e ht r).comp (LinearMap.proj i)).comp
    (coordinates grp s K a).symm.toLinearMap

theorem put_single (i : F) (w : W) (v : T) :
    put grp s K e a ht r (Pi.single i (w ⊗ₜ[K] v)) =
      pin (coordinates grp s K a) i w ((smallLie K e ht).symm (r.i v)) := by
  rw [pin_apply]
  apply congrArg (coordinates grp s K a)
  funext j
  change elementIn K e ht r ((Pi.single i (w ⊗ₜ[K] v) : F → W ⊗[K] T) j) = _
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
    simp only [elementIn,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,
      TensorProduct.map_tmul,LinearMap.id_apply]
    rfl
  rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]

theorem get_single (i : F) (w : W) (z : Z) :
    get grp s K e a ht r (pin (coordinates grp s K a) i w z) =
      Pi.single i (w ⊗ₜ[K] r.r (smallLie K e ht z)) := by
  rw [pin_apply]
  funext j
  change elementOut K e ht r ((coordinates grp s K a).symm
    ((coordinates grp s K a) (Pi.single i (z ⊗ₜ[K] w))) j) = _
  rw [LinearEquiv.symm_apply_apply]
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
    simp only [elementOut,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,
      TensorProduct.map_tmul,LinearMap.id_apply]
    rfl
  rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]

end Green

end LieVertices

end
end CommutingLifts
