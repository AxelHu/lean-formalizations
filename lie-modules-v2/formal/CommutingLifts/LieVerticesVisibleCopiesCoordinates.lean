module

public import CommutingLifts.LieVerticesSource

/-!
# The primitive coordinate projectors of an actual power summand
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Green
noncomputable section

open Actual Finset MulAction Module
open scoped Classical

variable {G U S ι : Type} [Group G] {K : Type} [Field K]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup S] [Module (MonoidAlgebra K G) S]
    (s : Retract (MonoidAlgebra K G) U (ι → S))

/-- Keep a single copy of S by composing the given splitting with the coordinate maps. -/
def copyAt (i : ι) : Retract (MonoidAlgebra K G) U S :=
  s.comp ⟨LinearMap.single _ (fun _ => S) i, LinearMap.proj i, by
    intro x
    rw [LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same]⟩

theorem copyAt_apply (i : ι) (x : U) :
    (copyAt s i).projector.val x = s.i (Pi.single i (s.r x i)) := rfl

theorem copyAt_orthogonal (i j : ι) (hne : i ≠ j) :
    (copyAt s i).projector * (copyAt s j).projector = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (copyAt s i).projector.val ((copyAt s j).projector.val x) = 0
  rw [copyAt_apply, copyAt_apply, s.left, Pi.single_eq_of_ne hne, Pi.single_zero, map_zero]

variable [Fintype ι]

theorem copyAt_total : ∑ i, (copyAt s i).projector = s.projector := by
  apply Subtype.ext
  change (invariantRing G (End K U)).subtype (∑ i, (copyAt s i).projector) = s.projector.val
  rw [map_sum]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  change ∑ i, s.i (Pi.single i (s.r x i)) = s.i (s.r x)
  rw [← map_sum, Finset.univ_sum_single]

/-- For an indecomposable S this is a primitive decomposition, also for empty index type. -/
def copyDecomposition (hi : Indecomposable (MonoidAlgebra K G) S) :
    Decomposition s.projector ι where
  p i := (copyAt s i).projector
  prim i := (copyAt s i).projector_primitive.mpr hi
  orthogonal := copyAt_orthogonal s
  total := copyAt_total s

variable [Fintype G] [Module K S] [IsScalarTower K (MonoidAlgebra K G) S]

theorem copyAt_vertex [StablePowers (End K U)]
    (hi : Indecomposable (MonoidAlgebra K G) S) (hv : Vertex K (⊤ : Subgroup G) S)
    (i : ι) : AtVertex (⊤ : Subgroup G) ((copyDecomposition s hi).p i) :=
  ((copyAt s i).vertex hi ⊤).mp hv

end
end CommutingLifts.LieVertices.Green
