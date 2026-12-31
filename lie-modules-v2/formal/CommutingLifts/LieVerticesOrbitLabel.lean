module
public import CommutingLifts.LieVerticesRenameSpace

/-!
# Identifying the orbit coflag action with the smaller Lie ideal including its character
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
variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

open _root_.CommutingLifts.LieVertices.Regular
local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)
variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    [Nonempty (Letter t)] (ht : 1 ≤ t)

def smallLie (ht : 1 ≤ t) : Z ≃ₗ[K] lie K t :=
  (renameSpace K e).trans (Path.dynkin K ht)

theorem to_lie (h : Perm J) (z : Z) :
    smallLie K e ht (lowerAction K P X h z) =
      Path.twist K (e.permCongrHom h) •
      act K (Sn t) (lie K t) (e.permCongrHom h) (smallLie K e ht z) := by
  rw [smallLie,LinearEquiv.trans_apply,LinearEquiv.trans_apply,← Path.twist_action]
  apply congrArg (Path.dynkin K ht)
  have hx : lowerAction K P X h z =
      Send.byIso K (Partition.translate h) (Partition.translate h).map_bot
        (Partition.translate h).map_top z := Symmetry.outer_eq K h z
  rw [hx,← renamed]
  exact (Symmetry.outer_eq K (e.permCongrHom h) (renameSpace K e z)).symm

theorem from_lie (h : Perm J) (x : lie K t) :
    lowerAction K P X h ((smallLie K e ht).symm x) =
      Path.twist K (e.permCongrHom h) •
        (smallLie K e ht).symm (act K (Sn t) (lie K t) (e.permCongrHom h) x) := by
  apply (smallLie K e ht).injective
  rw [to_lie,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
