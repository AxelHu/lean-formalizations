module
public import CommutingLifts.LieVerticesDetectionIdeal
public import CommutingLifts.LieVerticesBoxFixed

/-!
# Reading the Brauer homomorphism in two blocks.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MulAction Matrix FlagAction
namespace Detection

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y]
    [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P Q : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p]

attribute [local instance] FlagAction.action

local notation "C" => X ⊕ Y
local notation "Z" => Matrix (X ⊕ Y) (X ⊕ Y) K

def board (K X Y : Type) [Field K] [CharP K p] [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (hp : IsPGroup p P) :
    invariantRing P (Matrix (X ⊕ Y) (X ⊕ Y) K) →+*
      Matrix (fixedPoints P X ⊕ fixedPoints P Y) (fixedPoints P X ⊕ fixedPoints P Y) K :=
  (Matrix.reindexRingEquiv K (Box.pieces P (X := X) (Y := Y)).symm).toRingHom.comp
    (FixedMatrix.cut hp (permutes (X := X ⊕ Y) (K := K) P))

theorem board_entry (hp : IsPGroup p P) (m : invariantRing P Z)
    (i j : fixedPoints P X ⊕ fixedPoints P Y) :
    board K X Y hp m i j = m.val (Box.pieces P i).val (Box.pieces P j).val := rfl

theorem board_onto (hp : IsPGroup p P) : Function.Surjective (board K X Y hp) :=
  (Matrix.reindexRingEquiv K (Box.pieces P (X := X) (Y := Y)).symm).surjective.comp
    (FixedMatrix.onto hp (permutes (X := X ⊕ Y) (K := K) P))

variable [Fintype G]

theorem board_zero (hp : IsPGroup p P) (m : invariantRing P Z)
    (h : board K X Y hp m = 0) : Small P m.val := by
  apply FixedMatrix.kernel hp (permutes (X := X ⊕ Y) (K := K) P)
  let r := Matrix.reindexRingEquiv K (Box.pieces P (X := X) (Y := Y)).symm
  apply r.injective
  rw [map_zero]
  exact h

end Detection

end LieVertices

end
end CommutingLifts
