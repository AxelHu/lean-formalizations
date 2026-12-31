module
public import CommutingLifts.LieVerticesGreenLink
public import CommutingLifts.LieVerticesGreenLabel
public import CommutingLifts.LieVerticesOrbitSlice

/-!
# Weyl coordinates and the sign on the set of free orbits.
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

def chart : Green.Chart (Weyl P) F D₀ where
  e := B.coordinates s a
  pr := (linear s).prod (onSlots P)
  inc := B.inc
  perm := onSections P
  at_pr _ := rfl
  left g w := DFunLike.congr_fun (map_mul (onSections P) g w) B.slice
  right := B.coordinates_mul_inc s a

def orientation (P : Subgroup (Sn n)) : Grid.D P →* K where
  toFun d := ((Perm.sign d.2 : ℤ) : K)
  map_one' := by
    change ((Perm.sign (1 : Perm (Index P (Letter n))) : ℤ) : K) = 1
    rw [map_one,Units.val_one,Int.cast_one]
  map_mul' g h := by
    change ((Perm.sign (g.2 * h.2) : ℤ) : K) = _ * _
    rw [map_mul,Units.val_mul,Int.cast_mul]

omit [Fact p.Prime] [CharP K p] in
theorem sign_sq (d : D₀) : orientation K P d * orientation K P d = 1 :=
  by
    change ((d.2.sign : ℤ) : K) * ((d.2.sign : ℤ) : K) = 1
    conv_lhs => rhs; rw [← Perm.sign_inv d.2]
    rw [← Int.cast_mul,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,Int.cast_one]

omit [Fact p.Prime] [CharP K p] in
theorem sign_renamed (d : D₀) :
    Path.twist K (e.permCongrHom d.2) = orientation K P d := by
  let : DecidableEq (Letter t) := (inferInstance : LinearOrder (Letter t)).toDecidableEq
  unfold Path.twist
  change ((Perm.sign (e.permCongr d.2) : ℤ) : K) = _
  rw [Perm.sign_permCongr]
  rfl

omit [Fact p.Prime] [CharP K p] in
theorem move_pure (g : Weyl P) (i : F) (w : W) (v : T) :
    (chart s B a).move (orientation K P) (labelRep K e T) g (Pi.single i (w ⊗ₜ[K] v)) =
      Pi.single (onSections P g i)
        (Path.twist K (e.permCongrHom (onSlots P g)) •
        (upperAction K P (linear s g) w ⊗ₜ[K] act K (Sn t) T (e.permCongrHom (onSlots P g)) v)) := by
  let d := (chart s B a).pr g
  funext j
  rw [Chart.move_apply]
  change orientation K P d • labelRep K e T d
    ((Pi.single i (w ⊗ₜ[K] v) : F → W ⊗[K] T) (onSections P g⁻¹ j)) = _
  rw [map_inv]
  by_cases h : j = onSections P g i
  · subst j
    rw [show (onSections P g)⁻¹ (onSections P g i) = i from (onSections P g).symm_apply_apply i,Pi.single_eq_same,Pi.single_eq_same,label_pure,← sign_renamed K e d]
    rfl
  · have ne : (onSections P g)⁻¹ j ≠ i := fun hh =>
      h (by rw [← hh,show (onSections P g) ((onSections P g)⁻¹ j) = j from (onSections P g).apply_symm_apply j])
    rw [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne h,map_zero,smul_zero]

end Green

end LieVertices

end
end CommutingLifts
