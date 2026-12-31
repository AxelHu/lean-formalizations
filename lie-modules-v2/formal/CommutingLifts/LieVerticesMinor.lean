module
public import CommutingLifts.LieVerticesLocalAction

/-!
# A triangular minor and an algebraic matching in a graded complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction

namespace Morse

variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]

local notation "V" => X → K
local notation "M" => Matrix X X K

/-- Each upper index has a different lower pivot. Restricting the
    differential to these rows and columns gives a triangular minor. -/
structure Matching (w : X → ℤ) (d : M) (n : ℤ) where
  up : X → Prop
  low : {i : X // up i} → X
  inj : Function.Injective low
  apart : ∀ i, ¬up (low i)
  lead : ∀ i, d (low i) i.val ≠ 0
  height : {i : X // up i} → ℤ
  triangular : ∀ i j, d (low i) j.val ≠ 0 → i = j ∨ height i < height j
  degree : ∀ i, ¬up i → (∀ j, low j ≠ i) → w i = n

namespace Matching
variable {d : Matrix X X K} {w : X → ℤ} {n : ℤ} (a : Matching w d n)

local notation "U" => {i : X // a.up i}

def Supported (s : X → Prop) (x : V) := ∀ i, ¬ s i → x i = 0

def Free (x : V) := ∀ i, x (a.low i) = 0

def Critical (i : X) := ¬a.up i ∧ ∀ j, a.low j ≠ i

def insertUpper : (U → K) →ₗ[K] (X → K) where
  toFun v i := if h : a.up i then v ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases hi : a.up i <;> simp [hi]
  map_smul' r x := by ext i; by_cases hi : a.up i <;> simp [hi]

omit [Fintype X] [DecidableEq X] in
theorem insert_eq (x : U → K) (i : U) : a.insertUpper x i.val = x i :=
  dite_eq_left i.property

omit [Fintype X] [DecidableEq X] in
theorem support (x : U → K) : Supported a.up (a.insertUpper x) :=
  fun _ hi => dite_eq_right hi

def minor : (U → K) →ₗ[K] (U → K) :=
  (LinearMap.funLeft K K a.low).comp ((lin d).comp a.insertUpper)

theorem entry (x : U → K) (i : U) :
    a.minor x i = ∑ j : U, d (a.low i) j.val * x j := by
  change (∑ j, d (a.low i) j * a.insertUpper x j) = _
  symm
  refine Fintype.sum_of_injective (fun j : U => j.val) Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    rw [a.support x j (fun h => hj ⟨⟨j,h⟩,rfl⟩),mul_zero]
  · intro j
    rw [a.insert_eq]

theorem inject : Function.Injective a.minor := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra hn
  let B := univ.filter fun i : U => x i ≠ 0
  have hb : B.Nonempty := by
    by_contra! h
    exact hn (funext fun i => by simpa [B] using show i ∉ B by rw [h]; exact notMem_empty _)
  obtain ⟨i,hi,hm⟩ := exists_max_image B a.height hb
  have hxi := (mem_filter.mp hi).2
  have hv : a.minor x i = 0 := congrFun hx i
  rw [a.entry,sum_eq_single i] at hv
  · exact mul_ne_zero (a.lead i) hxi hv
  · intro j _ hj
    by_cases hxj : x j = 0
    · rw [hxj,mul_zero]
    · have hd : d (a.low i) j.val = 0 := by
        by_contra h
        exact (hm j (mem_filter.mpr ⟨mem_univ j,hxj⟩)).not_gt
          ((a.triangular i j h).resolve_left (Ne.symm hj))
      rw [hd,zero_mul]
  · exact fun h => (h (mem_univ _)).elim

end Matching
end Morse

end LieVertices

end
end CommutingLifts
