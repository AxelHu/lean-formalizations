module
public import CommutingLifts.LieVerticesGreenFrameLabel
public import CommutingLifts.LieVerticesGreenBuilding
public import CommutingLifts.LieVerticesGridAffineIndex
public import CommutingLifts.LieVerticesOrbitLabel

/-!
# The actual untwisted tensor factor for the affine stabilizer.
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

def labelRep (T : Type) [AddCommGroup T] [Module K T] [Module (MonoidAlgebra K (Sn t)) T]
    [IsScalarTower K (MonoidAlgebra K (Sn t)) T] :
    Representation K (Grid.D P) (W ⊗[K] T) :=
  Frame.external (upperAction K P) ((act K (Sn t) T).comp e.permCongrHom.toMonoidHom)

theorem label_pure (d : Grid.D P) (w : W) (v : T) :
    labelRep K e T d (w ⊗ₜ[K] v) =
      upperAction K P d.1 w ⊗ₜ[K] act K (Sn t) T (e.permCongrHom d.2) v :=
  Frame.external_apply _ _ _

variable [Fintype (Weyl P)]

include grp s in
theorem label_frame (hn : 1 ≤ n) (c : Retract (MonoidAlgebra K (Sn t)) (lie K t) T)
    (hp : Projective (MonoidAlgebra K (Sn t)) T) :
    Nonempty (Frame (labelRep K e T)) := by
  let S : Sylow p (MulAut P) := Classical.arbitrary _
  obtain ⟨w,hw⟩ := upper_regular grp s K S hn
  have hu : (S.toSubgroup.index : K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K p _).mp S.not_dvd_index
  let b := Frame.transfer (ρ := upperAction K P) S.toSubgroup hu (Frame.ofRegular w hw)
  have hinj : Function.Injective ((lie K t).subtype.comp c.i) :=
    Subtype.val_injective.comp (Function.LeftInverse.injective c.left)
  obtain ⟨d⟩ := Frame.exists_of_embedding _ hinj hp
  exact ⟨b.tensor (d.reindex e.permCongrHom)⟩

end Green

end LieVertices

end
end CommutingLifts
