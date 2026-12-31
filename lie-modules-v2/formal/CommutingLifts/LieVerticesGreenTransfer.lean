module
public import CommutingLifts.LieVerticesGreenChange

/-!
# The normalizer transfer and the ambient transfer have the same localized value.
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

def inner (x : invariantRing P A) : invariantRing (E P) A :=
  ⟨x.val,fun g => x.property (identify P g)⟩

theorem down_transfer (x : invariantRing P A) :
    down P (transfer (E P) (inner P x)) =
      ∑ q : FixedCosets P, conjugate (normalRep q) x := by
  apply Subtype.ext
  change ∑ q : N P ⧸ E P, translates (inner P x) q =
    (invariantRing P A).subtype (∑ q : FixedCosets P, conjugate (normalRep q) x)
  rw [map_sum,← (fixedEquiv P).sum_comp (translates (inner P x))]
  apply sum_congr rfl
  intro q _
  exact translates_mk (inner P x) (normalRep q)

theorem normal_transfer (x : invariantRing P A) :
    (normal P (transfer (E P) (inner P x))).val = normalSum (br P x) := by
  change br P (down P (transfer (E P) (inner P x))) = _
  rw [down_transfer,map_sum]
  rfl

theorem ambient_transfer (x : invariantRing P A) :
    normal P (transfer (E P) (inner P x)) = localize P (transfer P x) :=
  Subtype.ext ((normal_transfer P x).trans (localize_transfer x).symm)

theorem normal_inNorm (z : localRing P A) :
    InNorm z ↔ ∃ a : invariantRing (N P) A, Traced (E P) a ∧ normal P a = z := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_,⟨inner P u,rfl⟩,Subtype.ext ((normal_transfer P u).trans hx)⟩
  · rintro ⟨a,⟨x,rfl⟩,rfl⟩
    let u : invariantRing P A := ⟨x.val,fun g => x.property ((identify P).symm g)⟩
    exact ⟨br P u,(normal_transfer P u).symm⟩

end Green

end LieVertices

end
end CommutingLifts
