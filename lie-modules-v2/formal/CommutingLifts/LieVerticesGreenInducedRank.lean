module
public import CommutingLifts.LieVerticesGreenFactorSize
public import CommutingLifts.LieVerticesCountingNormalizer
public import CommutingLifts.LieVerticesInducedSupportDirect
public import CommutingLifts.LieVerticesGreenInduction

/-!
# The actual stabilizer induction has the predicted normalizer dimension.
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
    {T : Type} [AddCommGroup T] [Module K T]

open Flags.Flat Flags.Flat.Shift

local notation "S₀" => Source.Elementary.affine (Counting.elementary s) K
local notation "N₀" => NormGroup P
local notation "D₀" => Grid.D P

variable (B : Grid P (Letter n)) [Fintype (Weyl P)]

include grp e in
theorem normalizer_rank (hn : 1 ≤ n)
    (A : InducedCorner.Data K P B.H S₀ D₀ (W ⊗[K] T)) :
    finrank K (A.localProj B.H_le).range =
      Nat.card P ^ (t-1) * Nat.card (MulAut P) * finrank K T := by
  let a : X := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  have ht : Nat.card J = t := by
    rw [Nat.card_congr e,Counting.letter_card]
  have hr : (B.H.subgroupOf (NormGroup P)).index = Nat.card P ^ (t-1) := by
    rw [B.index_H s a,section_card s hn,ht]
  have hh := A.localRange_finrank B.H_le
  have hq : finrank K S₀ * finrank K (W ⊗[K] T) =
      Nat.card (MulAut P) * finrank K T := by
    rw [Module.finrank_tensorProduct,← mul_assoc,factor_size grp s K hn]
  exact hh.trans ((congrArg₂ Nat.mul hr hq).trans (mul_assoc _ _ _).symm)

end Green

end LieVertices

end
end CommutingLifts
