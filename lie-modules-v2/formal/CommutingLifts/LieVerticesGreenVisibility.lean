module
public import CommutingLifts.LieVerticesGreenDetection

/-!
# A visible decomposition certifies the whole normalizer summand.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual
namespace Green

variable {R S : Type} [Ring R] [Ring S] (φ : R →+* S)

variable {ι : Type} [Fintype ι] {e : R}

theorem piece_idempotent (d : Decomposition e ι) (s : Finset ι) :
    IsIdempotentElem (∑ i ∈ s, d.p i) := by
  change _ * _ = _
  rw [sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mul_sum,sum_eq_single_of_mem i hi (fun j _ h => d.orthogonal i j h.symm),
    (d.prim i).idem.eq]

theorem visible [StablePowers R] (d : Decomposition e ι) (hn : ∀ i, φ (d.p i) ≠ 0) :
    Detect φ e := by
  suffices ∀ s : Finset ι, Detect φ (∑ i ∈ s, d.p i) by rw [← d.total]; apply this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    intro x hx _ _
    rw [← hx.1,zero_mul]
  | @insert i u hi ih =>
    rw [sum_insert hi]
    exact eliminate _ (d.prim i) (hn i) (piece_idempotent d u) ih

open MulAction
variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]
    [StablePowers A] [Fintype G] (P : Subgroup G)

theorem at_normalizer {f : invariantRing (N P) A} {b : invariantRing P A}
    (hb : Inside b (down P f)) (d : Decomposition b ι)
    (hn : ∀ i, br P (d.p i) ≠ 0) : Detect (normal P) f := by
  intro x hx hi hx0
  have he := visible _ d hn _ (hb.restrict (hx.map _)) (hi.map (down P))
    (show br P (down P x) = 0 from congrArg Subtype.val hx0)
  have he' := congrArg Subtype.val he
  exact Subtype.ext he'

end Green

end LieVertices

end
end CommutingLifts
