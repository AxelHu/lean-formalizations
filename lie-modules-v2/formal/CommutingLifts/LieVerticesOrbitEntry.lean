module
public import CommutingLifts.LieVerticesOrbitStage

/-!
# A base section and its twisted action of the full smaller symmetric group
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
variable (S : Sylow p (MulAut P)) (B : Grid P (Letter n))

variable [Nonempty (Letter t)] (ht : 1 ≤ t)

def entry (ht : 1 ≤ t) (a : X) (w : W) : ↥(lie K t) →ₗ[K] Y :=
  (pin (coordinates grp s K a) (Grid.slice B) w).comp (smallLie K e ht).symm.toLinearMap

theorem entry_step (a : X) (w : W) (h : Sn t) (x : lie K t) :
    act K (Weyl P) Y ((layer s e S B).inc h) (entry grp s K e B ht a w x) =
      Path.twist K h • entry grp s K e B ht a w (act K (Sn t) (lie K t) h x) := by
  let j := e.permCongrHom.symm h
  change act K (Weyl P) Y (Grid.right B j)
    (pin (coordinates grp s K a) (Grid.slice B) w ((smallLie K e ht).symm x)) = _
  rw [pin_action,Grid.right_inv,Grid.right_section,Grid.right_linear,map_one,one_apply_eq_self,
    from_lie,show e.permCongrHom j = h from e.permCongrHom.apply_symm_apply h,map_smul]
  rfl

theorem lift_commutes (f : invariantRing (Sn t) (End K ↥(lie K t)))
    (h : Perm J) (z : Z) :
    (smallLie K e ht).symm (f.val (smallLie K e ht (lowerAction K P X h z))) =
      lowerAction K P X h ((smallLie K e ht).symm (f.val (smallLie K e ht z))) := by
  rw [to_lie,from_lie,map_smul,map_smul]
  have h₁ : f.val (act K (Sn t) (lie K t) (e.permCongrHom h) (smallLie K e ht z)) =
      act K (Sn t) (lie K t) (e.permCongrHom h) (f.val (smallLie K e ht z)) :=
    map_smul (asLinear f) (MonoidAlgebra.of K _ (e.permCongrHom h)) _
  rw [h₁]

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
