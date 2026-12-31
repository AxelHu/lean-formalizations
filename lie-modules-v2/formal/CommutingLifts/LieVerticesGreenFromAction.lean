module
public import CommutingLifts.LieVerticesGreenAtLabel

/-!
# From the comparison on induced translations to the actual Green pair.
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

variable (c : Model K P (Ambient K (Sn n) (lie K n) P
    (Source.Elementary.affine (Counting.elementary s) K))
    (Room K (Weyl P) (localRep K grp).asModule)) (b : Frame (labelRep K e T))

include hd gd in
theorem from_action
    (it : Indecomposable (MonoidAlgebra K (Sn t)) T)
    (iu : Indecomposable (MonoidAlgebra K (Sn n)) U) (vu : Vertex K P U)
    (hl : Aligned c)
    (hm : Same (D.reduce ((trim c hl).realize (localize P u.projector))) r.projector)
    (hr : OnRight c (induction s K e B a b) (chart s B a) (orientation K P) b) :
    Pair P ((first K M₀ P S₀).comp u).projector
      (near M₀ (induction s K e B a b) B.H_le)
      (full M₀ (induction s K e B a b)) := by
  let : FiniteDimensional K M₀ := Module.Finite.of_injective
    ((lie K n).subtype.restrictScalars K) (Submodule.injective_subtype _)
  let : FiniteDimensional K S₀ := Module.Finite.equiv
    ((Counting.elementary s).rep K).asModuleEquiv.symm
  have h₁ := (at_label grp s K e B a ht r hd gd u (trim c hl) it iu vu).mpr hm
  obtain ⟨hi,hv⟩ := (Counting.elementary s).indecomposable K
  exact joined c u (induction s K e B a b) B.H_le b (system grp s K e B a ht r)
    (stable (Counting.elementary s) B K) hi hv iu vu (sign_sq K) hl h₁ hr

end Green

end LieVertices

end
end CommutingLifts
