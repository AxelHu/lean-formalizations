module
public import CommutingLifts.LieVerticesCritical

/-!
# Reverse the matching and the grading for the transposed differential
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Cancellation Matrix

namespace Morse.Matching
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {d : Matrix X X K} {w : X → ℤ} {n : ℤ} (a : Matching w d n)

def flipIndex : {i : X // a.up i} ≃ Set.range a.low :=
  Equiv.ofInjective a.low a.inj

omit [Fintype X] [DecidableEq X] in
theorem recover (i : Set.range a.low) :
    a.low (a.flipIndex.symm i) = i.val :=
  congrArg Subtype.val (a.flipIndex.apply_symm_apply i)

def reverse : Matching (fun x => -w x) dᵀ (-n) where
  up i := i ∈ Set.range a.low
  low i := (a.flipIndex.symm i).val
  inj _ _ he := a.flipIndex.symm.injective (Subtype.ext he)
  apart i := by
    rintro ⟨x,h⟩
    exact a.apart x (h.symm ▸ (a.flipIndex.symm i).property)
  lead i := by
    change d i.val (a.flipIndex.symm i).val ≠ 0
    simpa only [recover] using a.lead (a.flipIndex.symm i)
  height i := -a.height (a.flipIndex.symm i)
  triangular i j h := by
    have hn : d (a.low (a.flipIndex.symm j)) (a.flipIndex.symm i).val ≠ 0 := by
      rw [recover]
      exact h
    rcases a.triangular _ _ hn with e|e
    · exact Or.inl (a.flipIndex.symm.injective e.symm)
    · exact Or.inr (neg_lt_neg e)
  degree i hu hl := congrArg Neg.neg (a.degree i (fun hi =>
    hl (a.flipIndex ⟨i,hi⟩) (by rw [Equiv.symm_apply_apply])) (fun j h => hu ⟨j,h⟩))

omit [Fintype X] [DecidableEq X] in
theorem reverse_critical (i : X) : a.reverse.Critical i ↔ a.Critical i := by
  constructor
  · rintro ⟨hu,hl⟩
    exact ⟨fun hi => hl (a.flipIndex ⟨i,hi⟩) (congrArg Subtype.val
        (a.flipIndex.symm_apply_apply ⟨i,hi⟩)),fun j h => hu ⟨j,h⟩⟩
  · rintro ⟨hu,hl⟩
    refine ⟨fun ⟨j,h⟩ => hl j h,?_⟩
    intro j h
    exact hu (h ▸ (a.flipIndex.symm j).property)

omit [Fintype X] [DecidableEq X] in
theorem transpose_step (h : Step w d) : Step (fun x => -w x) dᵀ :=
  fun i j ne => h j i (by change -w i + 1 ≠ -w j at ne; omega)

omit [DecidableEq X] in
theorem transpose_sq (h : d*d = 0) : dᵀ*dᵀ = 0 := by
  rw [← transpose_mul,h,transpose_zero]

include a in
theorem equal_rank (hs : Step w d) (sq : d*d = 0) :
    finrank K (Homology (lin dᵀ)) = finrank K (Homology (lin d)) := by
  let e : {i : X // a.reverse.Critical i} ≃ {i : X // a.Critical i} :=
    Equiv.subtypeEquivRight a.reverse_critical
  rw [(a.reverse.coords (transpose_step hs) (transpose_sq sq)).finrank_eq,
    (a.coords hs sq).finrank_eq,finrank_pi,finrank_pi,Fintype.card_congr e]

end Morse.Matching

end LieVertices

end
end CommutingLifts
