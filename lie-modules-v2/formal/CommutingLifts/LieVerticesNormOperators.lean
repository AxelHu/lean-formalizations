module
public import CommutingLifts.LieVerticesFibreLift

/-!
# The transfer ideal on a left ideal consists of right multiplications by its own elements
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open Module MonoidAlgebra

variable {K G : Type} [Field K] [Group G] [Fintype G]
    {I : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)}

local notation "A" => MonoidAlgebra K G

/-- Extend a trace preimage before averaging. This works for every operator,
    regardless of whether its image is projective. -/
theorem norm_right_iff (u : End A I) :
    Traced ⊥ (invariantEquiv K G I u) ↔ ∃ e : I, rightOp e = u := by
  rw [from_trivial]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (I.subtype.restrictScalars K)
      (LinearMap.ker_eq_bot.mpr I.subtype_injective)
    have he (x : I) : l (I.subtype x) = x := LinearMap.congr_fun hl x
    let a := average G (f.comp l)
    refine ⟨a 1,LinearMap.ext fun x => ?_⟩
    have ha : x.val • a 1 = a (I.subtype x) := (map_smul a x.val 1).symm.trans
      (congrArg a (mul_one x.val))
    change x.val • a 1 = u x
    rw [ha]
    unfold a
    rw [average_apply]
    have ht := LinearMap.congr_fun hf x
    rw [LinearMap.sum_apply] at ht
    refine Eq.trans (sum_congr rfl fun g _ => ?_) ht
    rw [conjugate_apply,← map_smul I.subtype,LinearMap.comp_apply,he]
  · rintro ⟨e,rfl⟩
    exact ⟨_,right_norm e⟩

theorem projective_right {u : End A I} (h : IsIdempotentElem u) :
    Projective A u.range ↔ ∃ e : I, rightOp e = u :=
  (Retract.ofIdem h).projector_projective.symm.trans (norm_right_iff u)

end Actual

namespace Fibre
namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

local notation "I" => Submodule.span (MonoidAlgebra K H)
local notation "J" => Submodule.span (MonoidAlgebra K G)

variable (w : MonoidAlgebra K H)

open Actual

theorem reduce_right (e : ↥(J {s.up K w})) :
    s.reduce w (rightOp e) = rightOp (s.exit w e) := by
  apply LinearMap.ext
  intro x
  change s.exit w ((s.up K x.val) • e) = x.val • s.exit w e
  rw [s.exit_smul,s.left]

theorem lift_right (e : ↥(I {w})) :
    s.reduce w (rightOp (s.enter w e)) = rightOp e := by
  rw [s.reduce_right,s.exit_enter]

end Section
end Fibre

end LieVertices

end
end CommutingLifts
