module
public import CommutingLifts.LieVerticesReadEquiv
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The class of the initial-segment flag and its determinant evaluations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}
namespace Path

open Matrix

variable [LinearOrder X] [Fintype X] [Nonempty X]

variable {x : Full (Setoid X)} {s t u v : Setoid X}

open FlagAction Symmetry

variable (K : Type) [Field K]

abbrev collapse (i : X) := Setoid.ker (max i)

omit [Fintype X] [Nonempty X] in
theorem collapse_strict : StrictMono (collapse (X := X)) := by
  intro i j h
  constructor
  · intro a b e
    change max i a = max i b at e
    change max j a = max j b
    simpa only [← max_assoc,max_eq_left h.le] using congrArg (max j) e
  · intro e
    have eq : collapse i i j :=
      e (show collapse j i j from Setoid.ker_def.mpr (by simp [h.le]))
    exact h.ne (by simpa only [max_self,max_eq_right h.le] using Setoid.ker_def.mp eq)

def stair (X : Type) [Fintype X] [LinearOrder X] [Nonempty X] : Full (Setoid X) := by
  refine ⟨univ.image collapse,?_,?_,fun _ _ => ⟨bot_le,le_top⟩,?_⟩
  · refine mem_image.mpr ⟨univ.min' univ_nonempty,mem_univ _,Setoid.ext fun a b => ?_⟩
    rw [Setoid.ker_def,max_eq_right (min'_le _ a (mem_univ _)),
      max_eq_right (min'_le _ b (mem_univ _))]
    rfl
  · refine mem_image.mpr ⟨univ.max' univ_nonempty,mem_univ _,Setoid.eq_top_iff.mpr ?_⟩
    intro i j
    rw [Setoid.ker_def,max_eq_left (le_max' _ i (mem_univ _)),
      max_eq_left (le_max' _ j (mem_univ _))]
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact (le_total i j).imp (fun h => collapse_strict.monotone h) (fun h => collapse_strict.monotone h)

theorem length_stair : (stair X).val.card = Fintype.card X :=
  (card_image_of_injective _ collapse_strict.injective).trans card_univ

theorem canonical (i : X) : line (collapse i) = i := by
  have h : StrictMono (line ∘ collapse : X → X) := line_strict.comp collapse_strict
  exact le_antisymm h.dual.le_apply h.le_apply

theorem row_stair (e : X → X) (i : X) :
    table K e (stair X) i = row K e (collapse i) := by
  have h : collapse i ∈ (stair X).val := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  simpa only [canonical] using reads K e h

def maximal (x : Full (Setoid X)) (h : x.val.card = Fintype.card X) :
    LinearMap.ker (diff X K) :=
  ⟨Pi.single x 1,by
    change mat (Setoid X) K *ᵥ Pi.single x 1 = 0
    rw [mulVec_single]
    ext y
    have hn : mat (Setoid X) K y x = 0 := by
      by_contra hk
      have ht := ((incidence_ne K).mp (show incidence K y.val x.val ≠ 0 from hk)).card
      have := bound y
      omega
    simp [hn]⟩

def standard (X K : Type) [Fintype X] [LinearOrder X] [Nonempty X] [Field K] : Coh X K :=
  (boundaries _).mkQ (maximal K _ length_stair)

theorem value (e : X → X) :
    evaluate K e (standard X K) = (table K e (stair X)).det := by
  rw [standard,eval_class]
  change ∑ i, (Pi.single (stair X) 1 : Full (Setoid X) → K) i * weight K e i = _
  simp [Pi.single_apply,ite_mul]
  simp [weight,length_stair]

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
