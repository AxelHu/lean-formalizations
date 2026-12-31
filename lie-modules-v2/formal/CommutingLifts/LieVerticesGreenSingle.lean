module
public import CommutingLifts.LieVerticesGreenCriterion
public import CommutingLifts.LieVerticesCompleteFamily

/-!
# In any primitive decomposition just one term survives a primitive image.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual MulAction
namespace Green

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]
    [Fintype G] (P : Subgroup G)

theorem single {R S : Type} [Ring R] [Ring S] (φ : R →+* S)
    {e : R} {ι : Type} [Fintype ι] (d : Decomposition e ι) (h : Primitive (φ e)) :
    ∃ i, φ (d.p i) = φ e ∧ ∀ j, φ (d.p j) ≠ 0 ↔ j = i := by
  have hn : ∑ i, φ (d.p i) ≠ 0 := by
    rw [← map_sum,d.total]
    exact h.nonzero
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he := h.minimal _ ((d.inside i).map φ) ((d.prim i).idem.map φ) hi
  refine ⟨i,he,fun j => ⟨fun hj => ?_,fun hji => hji.symm ▸ hi⟩⟩
  by_contra hji
  apply hj
  rw [← ((d.inside j).map φ).2,← he,← map_mul,d.orthogonal j i hji,map_zero]

variable [StablePowers A] {ι : Type} [Fintype ι]
    {e : invariantRing G A} {v : invariantRing (N P) A}

theorem restrict_single (he : Primitive e) (hv : AtVertex P e)
    (d : Decomposition (restrict (N P) e) ι) :
    ∃ i, normal P (d.p i) = localize P e ∧
      (∀ j, normal P (d.p j) ≠ 0 ↔ j = i) ∧
      (∀ j, AtVertex (E P) (d.p j) ↔ j = i) := by
  obtain ⟨i,hi,hu⟩ := single (normal P) d (local_primitive he hv)
  rw [normal_restrict] at hi
  refine ⟨i,hi,hu,fun j => ?_⟩
  rw [vertex P (d.prim j),hu j]
  exact ⟨And.left,fun h => ⟨h,by rw [h,hi]; exact hv.in_norm⟩⟩

theorem induce_single {f : invariantRing G A}
    (h : Primitive (localize P f)) (hv : InNorm (localize P f))
    (d : Decomposition f ι) :
    ∃ i, localize P (d.p i) = localize P f ∧
      (∀ j, localize P (d.p j) ≠ 0 ↔ j = i) ∧
      (∀ j, AtVertex P (d.p j) ↔ j = i) := by
  obtain ⟨i,hi,hu⟩ := single (localize P) d h
  refine ⟨i,hi,hu,fun j => ⟨fun hj => (hu j).mp (hj.nonzero (d.prim j).idem),?_⟩⟩
  rintro rfl
  exact (vertex_of_projector (d.prim _) (z := localize P f)
    (by rw [hi]; exact ⟨h.idem.eq,h.idem.eq⟩) h.idem h.nonzero hv).1

end Green

end LieVertices

end
end CommutingLifts
