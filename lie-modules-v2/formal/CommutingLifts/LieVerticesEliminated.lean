module
public import CommutingLifts.LieVerticesNormalize

/-!
# Coordinate description of homology by critical positions in one degree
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

variable (step : Step w d) (sq : d*d = 0)
    {x y : X → K}

include sq in
theorem clear_cycle (hx : lin d x = 0) :
    ∃ z, a.Free z ∧ lin d z = 0 ∧ x-z ∈ LinearMap.range (lin d) := by
  obtain ⟨u,_,hu⟩ := a.solve x
  refine ⟨_,hu,?_,u,by abel⟩
  rw [map_sub,hx,show lin d (lin d u) = 0 from LinearMap.congr_fun (lin_sq sq) u,sub_zero]

include step sq in
theorem no_boundary (h : a.Free x) (hy : x ∈ LinearMap.range (lin d)) : x = 0 := by
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨u,_,hu⟩ := a.solve v
  have hz : lin d (v - lin d u) = lin d v := by
    rw [map_sub,show lin d (lin d u) = 0 from LinearMap.congr_fun (lin_sq sq) u,sub_zero]
  exact hz.symm.trans (a.closed step sq hu (hz.symm ▸ h))

include a step sq in
theorem concentrated : Concentrated w d n := by
  constructor
  · intro x hx
    obtain ⟨z,hf,hz,he⟩ := a.clear_cycle sq hx
    exact ⟨z,hz,fun i hi => a.pure step hf (by rw [hz]; exact fun _ => rfl)
      i (by omega),he⟩
  · intro x hx hb
    change lin d x = 0 at hx
    obtain ⟨u,_,hf⟩ := a.solve x
    let v : V := fun i => if w i = n+1 then 0 else u i
    have hv : a.Free (x - lin d v) := by
      intro j
      change x _ - lin d v _ = 0
      unfold v
      rw [cast_degree (n := n+1) step]
      split
      · next h => rw [hb (a.low j) (by omega),sub_zero]
      · exact hf j
    have hz : lin d (x - lin d v) = 0 := by
      rw [map_sub,hx,show lin d (lin d v) = 0 from LinearMap.congr_fun (lin_sq sq) v,sub_zero]
    refine ⟨v,(sub_eq_zero.mp ?_).symm⟩
    ext i
    by_cases hi : w i = n
    · change x i - lin d v i = 0
      unfold v
      rw [hb i (by omega),cast_degree (n := n+1) step,ite_eq_left (by omega),sub_zero]
    · exact a.pure step hv (by rw [hz]; exact fun _ => rfl) i hi

omit [Fintype X] [DecidableEq X] in
theorem support_of_critical (hx : a.Free x) (hc : ∀ i, a.Critical i → x i = 0) :
    Supported a.up x := by
  intro i hi
  by_cases h : ∀ j, a.low j ≠ i
  · exact hc i ⟨hi,h⟩
  · push Not at h
    obtain ⟨j,rfl⟩ := h
    exact hx j

def representatives : Submodule K (X → K) := (LinearMap.ker (lin d)) ⊓
  (LinearMap.ker (LinearMap.funLeft K K a.low))

def coord : a.representatives →ₗ[K] ({i // a.Critical i} → K) :=
  (LinearMap.funLeft K K Subtype.val).comp a.representatives.subtype

theorem coord_injective : Function.Injective a.coord := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have hu := a.support_of_critical (x := x.val) (fun j => congrFun x.property.2 j)
    (fun i hi => congrFun hx ⟨i,hi⟩)
  exact Subtype.ext (a.detects hu (by
    rw [show lin d x.val = 0 from x.property.1]
    exact fun _ => rfl))

end Matching
end Morse

end LieVertices

end
end CommutingLifts
