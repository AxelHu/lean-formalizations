module
public import CommutingLifts.LieVerticesMinor

/-!
# Normalize representatives at pivot rows and control their degrees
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

namespace Matching
variable {d : Matrix X X K} {w : X → ℤ} {n : ℤ} (a : Matching w d n)

local notation "U" => {i : X // a.up i}

theorem solve (x : V) : ∃ u : V, Supported a.up u ∧ a.Free (x - lin d u) := by
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp a.inject) (x ∘ a.low)
  exact ⟨a.insertUpper v,a.support v,fun i => sub_eq_zero.mpr (congrFun hv i).symm⟩

theorem detects {x : V} (hx : Supported a.up x) (h : a.Free (lin d x)) : x = 0 := by
  let u := x ∘ (Subtype.val : U → X)
  have he : a.insertUpper u = x := by
    ext i
    by_cases hi : a.up i
    · exact a.insert_eq u ⟨i,hi⟩
    · rw [a.support u i hi,hx i hi]
  have hz : a.minor u = 0 := by
    ext i
    change lin d (a.insertUpper u) (a.low i) = 0
    rw [he,h i]
  have hu := a.inject (hz.trans (map_zero a.minor).symm)
  rw [← he,hu,map_zero]

variable (step : Step w d) (sq : d*d = 0) {x : X → K}

omit [Fintype X] [DecidableEq X] in
theorem free_of_supported (h : Supported a.up x) : a.Free x :=
  fun j => h _ (a.apart j)

include step in
theorem cast_degree (i : X) (u : V) :
    lin d (fun j => if w j = n then 0 else u j) i =
      if w i + 1 = n then 0 else lin d u i := by
  change (∑ j, d i j * (if w j = n then 0 else u j)) =
    if w i + 1 = n then 0 else ∑ j, d i j * u j
  split
  · next h =>
    apply sum_eq_zero
    intro j _
    by_cases hj : w j = n
    · rw [ite_eq_left hj,mul_zero]
    · rw [step i j (by omega),zero_mul]
  · next h =>
    apply sum_congr rfl
    intro j _
    by_cases hj : w j = n
    · rw [step i j (by omega),zero_mul,zero_mul]
    · rw [ite_eq_right hj]

include step in
theorem pure (hx : a.Free x) (h : a.Free (lin d x)) (i : X) (hi : w i ≠ n) :
    x i = 0 := by
  let y := fun j => if w j = n then 0 else x j
  have hu : Supported a.up y := by
    intro j hj
    by_cases hc : ∀ t, a.low t ≠ j
    · exact ite_eq_left (a.degree j hj hc)
    · push Not at hc
      obtain ⟨t,rfl⟩ := hc
      simp only [y,hx t,ite_self]
  have hy : a.Free (lin d y) := by
    intro j
    unfold y
    rw [cast_degree (n := n) step,h j,ite_self]
  exact (show y i = x i from ite_eq_right hi).symm.trans (congrFun (a.detects hu hy) i)

include step sq in
theorem closed (hx : a.Free x) (h : a.Free (lin d x)) : lin d x = 0 := by
  have hz : lin d (lin d x) = 0 := LinearMap.congr_fun (lin_sq sq) x
  have hs : a.Free (lin d (lin d x)) := by rw [hz]; exact fun _ => rfl
  ext i
  by_cases hi : w i = n
  · change (∑ j, d i j * x j) = 0
    apply sum_eq_zero
    intro j _
    by_cases hj : w j = n
    · rw [step i j (by omega),zero_mul]
    · rw [a.pure step hx h j hj,mul_zero]
  · exact a.pure step h hs i hi

end Matching
end Morse

end LieVertices

end
end CommutingLifts
