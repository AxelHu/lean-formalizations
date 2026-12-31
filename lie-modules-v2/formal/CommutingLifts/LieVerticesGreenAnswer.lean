module
public import CommutingLifts.LieVerticesGreenAll
public import CommutingLifts.LieVerticesGreenModels
public import CommutingLifts.LieVerticesGreenAffineCopies
public import CommutingLifts.LieVerticesGreenInducedRank

/-!
# From a projector pair to the frame-free Green formula.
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

open FlagAction Flags.Symmetry
open scoped Flags.Partition Flags.Boolean Flags.Flat

local notation "M₀" => ((lie K n) : Type)
local notation "S₀" => Source.Elementary.affine (Counting.elementary s) K

variable (B : Grid P (Letter n)) {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    (T : Type) [AddCommGroup T] [Module K T] [Module (MonoidAlgebra K (Sn t)) T]
    [IsScalarTower K (MonoidAlgebra K (Sn t)) T]

variable (a : Letter n) (b : Frame (labelRep K e T))
    {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K (Sn n)) U]
    [IsScalarTower K (MonoidAlgebra K (Sn n)) U]
    (r : Retract (MonoidAlgebra K (Sn n)) (lie K n) U)

def Answer (U : Type) [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K (Sn n)) U]
    [IsScalarTower K (MonoidAlgebra K (Sn n)) U] : Prop :=
  Outcome K P U (correspondent s K B e T) (returned s K B e T) ∧
    finrank K (correspondent s K B e T) =
      Nat.card P ^ (t-1) * Nat.card (MulAut P) * finrank K T ∧
    CopiesOn K P S₀ (correspondent s K B e T)

theorem answer (hn : 1 ≤ n)
    (pair : Pair P ((first K M₀ P S₀).comp r).projector
      (near M₀ (induction s K e B a b) B.H_le) (full M₀ (induction s K e B a b))) :
    Answer s K B e T U := by
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let : FiniteDimensional K M₀ := lie_finite K n
  let : FiniteDimensional K S₀ := Module.Finite.equiv
    ((Counting.elementary s).rep K).asModuleEquiv.symm
  let A := induction s K e B a b
  have h := actual_pair M₀ A B.H_le ((first K M₀ P S₀).comp r) pair
  have hq := (recover_rank A B.H_le).trans
    (normalizer_rank (Counting.elementary s).pgroup s K e B hn A)
  have hv := on_translation A B.H_le (stable (Counting.elementary s) B K)
  exact ⟨h,hq,hv⟩

end Green

end LieVertices

end
end CommutingLifts
