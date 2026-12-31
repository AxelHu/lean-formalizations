module
public import CommutingLifts.LieVerticesRelativeReduced

/-!
# Reduced homology of the relative building and its least-rank deletion
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {D : Submodule K V} {a : List (Space K V)}


open Simplicial

omit [FiniteDimensional K V] in
theorem face_ordered (D : Submodule K V) : Ordered (Face D) where
  strict := fun _ ha => face_strict ha
  closed := by
    intro a b hs hb
    exact ⟨hb.1.sublist (hs.map ofDual),fun x hx => hb.2 x (hs.subset hx)⟩

omit [FiniteDimensional K V] in
theorem deleted_ordered (D : Submodule K V) : Ordered (DeletedFace D) where
  strict := fun _ ha => face_strict ha.1
  closed := by
    intro a b hs hb
    exact ⟨(face_ordered D).closed hs hb.1,fun x hx => hb.2 x (hs.subset hx)⟩

variable [Fintype (Space K V)] (R : Type) [CommRing R]

theorem relative_eq_cycles (hd : D ≠ ⊤) :
    cycles R R (Face D) (finrank K D) = relative R D :=
  Submodule.ext fun _ => (relative_cycle hd).symm

theorem deleted_eq_cycles (A : Type) [AddCommGroup A] [Module R A] (hd : D ≠ ⊥) :
    cycles R A (DeletedFace D) (finrank K D - 1) = truncated R A ⊤ (toDual D) :=
  Submodule.ext fun _ => (deleted_cycle hd).symm

/-- The top reduced degree is dim D − 1. -/
def buildingHomology (hd : D ≠ ⊤) :
    reduced R R (Face D) (finrank K D) ≃ₗ[R] relative R D :=
  topComparison (fun _ ha => face_bound hd ha) (relative_eq_cycles R hd)

theorem buildingHomology_at (hd : D ≠ ⊤) (f : cycles R R (Face D) (finrank K D)) :
    (buildingHomology R hd (Submodule.Quotient.mk f)).val = f.val :=
  topComparison_at _ _ f

/-- The top reduced degree here is dim D − 2, including −1 for a line. -/
def deletedHomology (A : Type) [AddCommGroup A] [Module R A] (hd : D ≠ ⊥) :
    reduced R A (DeletedFace D) (finrank K D - 1) ≃ₗ[R] truncated R A ⊤ (toDual D) :=
  topComparison (fun _ ha => Nat.le_sub_one_of_lt (deleted_bound hd ha))
    (deleted_eq_cycles R A hd)

theorem deletedHomology_at {A : Type} [AddCommGroup A] [Module R A] (hd : D ≠ ⊥)
    (f : cycles R A (DeletedFace D) (finrank K D - 1)) :
    (deletedHomology R A hd (Submodule.Quotient.mk f)).val = f.val :=
  topComparison_at _ _ f

end Primal

end
end CommutingLifts.LieVertices.Relative
