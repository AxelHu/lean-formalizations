module
public import CommutingLifts.LieVerticesMarksRows

/-!
# Rational Euler characteristic from a matching over an arbitrary field
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
namespace Euler

variable {K : Type} [Field K]

variable {X : Type} [Fintype X] [DecidableEq X] {d : Matrix X X K}
    {w : X → ℤ} {n : ℤ} (r : Retraction (lin d))

variable (a : Morse.Matching w d n)
local notation "U" => {i : X // a.up i}
local notation "C" => {i : X // a.Critical i}

def split : C ⊕ U ⊕ U ≃ X :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val a.low)) (by
    constructor
    · rintro (i|i|i) (j|j|j) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (i.property.1 ((show i.val = j.val from h).symm ▸ j.property)).elim
      · exact (i.property.2 j h.symm).elim
      · exact (j.property.1 ((show i.val = j.val from h) ▸ i.property)).elim
      · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext h))
      · exact (a.apart j ((show i.val = a.low j from h) ▸ i.property)).elim
      · exact (j.property.2 i h).elim
      · exact (a.apart i ((show a.low i = j.val from h).symm ▸ j.property)).elim
      · exact congrArg Sum.inr (congrArg Sum.inr (a.inj h))
    · intro i
      by_cases hi : a.up i
      · exact ⟨Sum.inr (Sum.inl ⟨i,hi⟩),rfl⟩
      by_cases he : ∃ j, a.low j = i
      · obtain ⟨j,hj⟩ := he
        exact ⟨Sum.inr (Sum.inr j),hj⟩
      exact ⟨Sum.inl ⟨i,hi,not_exists.mp he⟩,rfl⟩)

include a in
theorem count (hd : Step w d) (hs : d*d = 0) :
    (∑ i, (-1 : ℚ) ^ w i) = (-1 : ℚ) ^ n * finrank K (Homology (lin d)) := by
  rw [← Equiv.sum_comp (split a) (fun i => (-1 : ℚ) ^ w i),
    Fintype.sum_sum_type,Fintype.sum_sum_type,← sum_add_distrib,(a.coords hd hs).finrank_eq,
    finrank_pi]
  have e (i : U) : (-1 : ℚ) ^ w i.val + (-1 : ℚ) ^ w (a.low i) = 0 := by
    have he := not_not.mp (fun h => a.lead i (hd _ _ h))
    rw [Box.step_sign w ℚ he,neg_add_cancel]
  have ce (i : C) : w i.val = n := a.degree i.val i.property.1 i.property.2
  change (∑ i : C, (-1 : ℚ) ^ w i.val) +
    (∑ i : U, ((-1 : ℚ) ^ w i.val + (-1 : ℚ) ^ w (a.low i))) = _
  simp only [e,ce,sum_const_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_comm]

end Euler

end LieVertices

end
end CommutingLifts
