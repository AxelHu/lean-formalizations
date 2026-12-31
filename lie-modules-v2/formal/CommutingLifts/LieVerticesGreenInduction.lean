module
public import CommutingLifts.LieVerticesGreenExtension
public import CommutingLifts.LieVerticesGreenLabel
public import CommutingLifts.LieVerticesCountingCoordinates
public import CommutingLifts.LieVerticesCountingRanks
public import CommutingLifts.LieVerticesSourceSize

/-!
# Concrete induction for the affine module, Steinberg coflags and a small Lie label.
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

open Flags.Flat Flags.Flat.Shift

local notation "S₀" => Source.Elementary.affine (Counting.elementary s) K
local notation "N₀" => NormGroup P
local notation "D₀" => Grid.D P

variable (B : Grid P (Letter n)) (a : Letter n) (b : Frame (labelRep K e T))

def induction : InducedCorner.Data K P B.H S₀ D₀ (W ⊗[K] T) where
  le := B.le_H
  π := B.π
  ker := B.π_eq_one s a
  l := B.l
  lift_eq := B.π_l
  σ := extension (Counting.elementary s) B K
  extendsP := restrict_ext (Counting.elementary s) B K
  τ := labelRep K e T
  i := b.i
  j := b.j
  split := b.split
  move_i := b.move_i
  move_j := b.move_j

abbrev upstairs := (induction s K e B a b).tensorRep

omit [CharP K p] in
theorem tensor_formula (h : B.H) (x : S₀) (w : W) (v : T) :
    upstairs s K e B a b h (x ⊗ₜ[K] (w ⊗ₜ[K] v)) =
      extension (Counting.elementary s) B K h x ⊗ₜ[K]
      (upperAction K P (B.π h).1 w ⊗ₜ[K]
        act K (Sn t) T (e.permCongrHom (B.π h).2) v) := by
  rw [upstairs,InducedCorner.Data.tensorRep_pure]
  exact congrArg (fun u => extension (Counting.elementary s) B K h x ⊗ₜ[K] u)
    (label_pure K e (B.π h) w v)

abbrev inducedOf {K G S D V : Type} [Field K] [Group G] {U H : Subgroup G}
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K U) S]
    [IsScalarTower K (MonoidAlgebra K U) S] [Group D] [AddCommGroup V] [Module K V]
    (A : InducedCorner.Data K U H S D V) := indSpace K H A.tensorRep.asModule

abbrev returnSpace := inducedOf (induction s K e B a b)

abbrev greenSpace := (induction s K e B a b).localSpace B.H_le

end Green

end LieVertices

end
end CommutingLifts
