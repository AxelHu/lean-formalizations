module
public import CommutingLifts.LieVerticesGreenJoined
public import CommutingLifts.LieVerticesGreenInduction

/-!
# Matching a specified smaller Lie summand, not merely its rank.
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

variable [Fintype (Weyl P)] [Finite (Sections P (Letter n))]
    {D : Slice K (Weyl P) (Sn t) (localRep K grp).asModule ↥(lie K t)}
    {w : Building K P} (hd : D.entry = entry grp s K e B ht a w)
    (gd : Good p D)

local notation "M₀" => ((lie K n) : Type)
local notation "S₀" => Source.Elementary.affine (Counting.elementary s) K
local notation "B₀" => Ambient K (Sn n) ((lie K n) : Type) P S₀
local notation "R₀" => Room K (Weyl P) Y

variable {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K (Sn n)) U]
    [IsScalarTower K (MonoidAlgebra K (Sn n)) U]
    (u : Retract (MonoidAlgebra K (Sn n)) (lie K n) U)

include hd gd in
theorem at_label (c : Model K P ((lie K n) : Type) (localRep K grp).asModule)
    (it : Indecomposable (MonoidAlgebra K (Sn t)) T)
    (iu : Indecomposable (MonoidAlgebra K (Sn n)) U) (vu : Vertex K P U) :
    Same (c.realize (localize P u.projector)) (system grp s K e B a ht r).projector ↔
      Same (D.reduce (c.realize (localize P u.projector))) r.projector := by
  let : FiniteDimensional K M₀ := Module.Finite.of_injective
    ((lie K n).subtype.restrictScalars K) (Submodule.injective_subtype _)
  let : FiniteDimensional K Y := Module.Finite.equiv (localRep K grp).asModuleEquiv.symm
  let : StablePowers (End K M₀) := StablePowers.finite_dimension K _
  let : StablePowers (End K Y) := StablePowers.finite_dimension K _
  have h₁ := primitive_map c.realize (local_primitive (u.projector_primitive.mpr iu)
    ((u.vertex iu P).mp vu))
  have h₂ := label_primitive grp s K e B a ht r hd gd it
  rw [← D.same_iff gd.group gd.spreads h₁ h₂,reduced grp s K e B a ht r hd]

end Green

end LieVertices

end
end CommutingLifts
