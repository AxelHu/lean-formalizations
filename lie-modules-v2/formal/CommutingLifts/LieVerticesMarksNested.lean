module
public import CommutingLifts.LieVerticesMarksExact
public import CommutingLifts.LieVerticesMarksPartition

/-!
# A subgroup of a subgroup sees exactly the same fixed flags
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Partition.Normal Small.Bounds
open scoped Flags.Partition

namespace Marks

variable {G X : Type} [Group G] [MulAction G X]
    {T : Subgroup G} (V : Subgroup T)

def flat : V ≃* V.map T.subtype :=
  V.equivMapOfInjective T.subtype Subtype.val_injective

theorem flat_support {p : ℕ} (h : Supported V X p) : Supported (V.map T.subtype) X p := by
  constructor
  · intro g k
    obtain ⟨g,rfl⟩ := (flat V).surjective g
    obtain ⟨k,rfl⟩ := (flat V).surjective k
    rw [← map_mul,← map_mul,h.1]
  constructor
  · intro g
    obtain ⟨g,rfl⟩ := (flat V).surjective g
    rw [← map_pow,h.2.1,map_one]
  · intro g x hx
    obtain ⟨g,rfl⟩ := (flat V).surjective g
    rw [h.2.2 g x hx,map_one]

def fixed_flags :
    fixedPoints V (Full (Setoid X)) ≃ fixedPoints (V.map T.subtype) (Full (Setoid X)) where
  toFun x := ⟨x.val,by
    intro g
    obtain ⟨g,rfl⟩ := (flat V).surjective g
    exact x.property g⟩
  invFun x := ⟨x.val,fun g => x.property (flat V g)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X] (K : Type) [Field K]
abbrev fixedH {G : Type} [Group G] (P : Subgroup G) (X : Type) [MulAction G X] [Fintype X] :=
  Differential.Homology (lin (FlagAction.restriction P (mat (Setoid X) K)))

def flat_homology : fixedH K V X ≃ₗ[K] fixedH K (V.map T.subtype) X :=
  Move.hom (d := FlagAction.restriction V (mat (Setoid X) K))
    (e := FlagAction.restriction (V.map T.subtype) (mat (Setoid X) K))
    (fixed_flags V (X := X)) (fun _ _ => rfl)

end Marks

end LieVertices

end
end CommutingLifts
