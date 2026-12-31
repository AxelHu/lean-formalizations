module
public import CommutingLifts.LieVerticesGreenCut
public import CommutingLifts.LieVerticesGreenCross

/-!
# One corner identity serves every global Lie summand.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Green

variable {K G M S : Type} [Field K] [Group G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]

local notation "B" => Ambient K G M P S

def first (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    (P : Subgroup G) (S : Type) [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] :
    Retract (MonoidAlgebra K G) (Ambient K G M P S) M :=
  ⟨LinearMap.inl _ M (inducedRep K P S).asModule,
    LinearMap.fst _ M (inducedRep K P S).asModule,fun _ => rfl⟩

def cofirst (K G Y : Type) [Field K] [Group G] [AddCommGroup Y]
    [Module (MonoidAlgebra K G) Y] : Retract (MonoidAlgebra K G) (Room K G Y) Y :=
  ⟨LinearMap.inl _ Y (Regular.translate K G K).asModule,
    LinearMap.fst _ Y (Regular.translate K G K).asModule,fun _ => rfl⟩

variable {Y : Type} [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]

local notation "Z" => Room K (Weyl P) Y

local notation "s" => first K M P S
local notation "t" => cofirst K (Weyl P) Y

variable [Fintype G] (c : Model K P (Ambient K G M P S) (Room K (Weyl P) Y))

def Aligned : Prop :=
  c.iso (br P (restrict P (s).projector)) = (t).projector.val

def trim (h : Aligned c) : Model K P M Y :=
  cornerModel c s t (by rw [Marks.push_one]; exact h)

variable {U : Type} [AddCommGroup U] [Module (MonoidAlgebra K G) U]
    (r : Retract (MonoidAlgebra K G) M U)

theorem trimmed (h : Aligned c) :
    c.realize (localize P ((s).comp r).projector) =
      west ((trim c h).realize (localize P r.projector)) := by
  apply Subtype.ext
  have he := realizes_corner c s t (by rw [Marks.push_one];exact h)
    (br P (restrict P r.projector))
  exact he.symm

end Green

end LieVertices

end
end CommutingLifts
