module
public import CommutingLifts.LieVerticesOrbitRankSelect

/-!
# Cycles in the opposite parity are boundaries.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction
namespace OrbitRank

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    {w : X → ℤ} {n : ℤ} {d : Matrix X X K}

open Matrix

omit [Fintype X] [DecidableEq X] in
theorem opp_flip (n : ℤ) {i j : X} (e : w i + 1 = w j) :
    opp w n j ↔ ¬opp w n i := by
  have nz : (-1 : ℚ)^n ≠ 0 := zpow_ne_zero n (by norm_num)
  unfold opp
  rw [Box.step_sign _ _ e, not_not]
  constructor
  · intro h
    exact not_not.mp fun h' => h (by rw [signs n _ h',neg_neg])
  · intro h
    rw [h]
    exact neg_ne_self.mpr nz

theorem select_flip (hd : Step w d) (n : ℤ) (v : X → K) :
    select K w n (lin d v) + lin d (select K w n v) = lin d v := by
  funext i
  have key (j : X) : (if opp w n i then d i j * v j else 0) +
      d i j * (if opp w n j then v j else 0) = d i j * v j := by
    by_cases h : w i + 1 = w j
    · by_cases a : opp w n i <;> simp [opp_flip n h,a]
    · simp [hd _ _ h]
  change (if opp w n i then ∑ j, d i j * v j else 0) +
      (∑ j, d i j * (if opp w n j then v j else 0)) = ∑ j, d i j * v j
  have p : (if opp w n i then ∑ j, d i j * v j else 0) =
      ∑ j, if opp w n i then d i j * v j else 0 := by
    by_cases a : opp w n i <;> simp [a]
  rw [p,← sum_add_distrib]
  exact sum_congr rfl fun j _ => key j

theorem select_acyclic (hd : Step w d) (sq : d*d = 0) (c : Concentrated w d n)
    (v : X → K) (cy : lin d v = 0) (pr : select K w n v = v) :
    v ∈ LinearMap.range (lin d) := by
  obtain ⟨a⟩ := Box.lifts hd sq
  have pin := a.pin hd sq c
  obtain ⟨h,hh⟩ := pin.homotopy
  have hz : a.r *ᵥ v = 0 := by
    funext i
    change ∑ j, a.r i j * v j = 0
    apply sum_eq_zero
    intro j _
    by_cases hij : a.r i j = 0
    · rw [hij,zero_mul]
    have hj : ¬opp w n j := by simp [opp,(pin.layer i j hij).2]
    have hv := congrFun pr j
    change (if opp w n j then v j else 0) = v j at hv
    rw [ite_eq_right hj] at hv
    rw [← hv,mul_zero]
  refine ⟨h *ᵥ v,?_⟩
  have hc := congrArg (fun z => z *ᵥ v) hh
  change d *ᵥ v = 0 at cy
  rw [add_mulVec,add_mulVec,hz,zero_add,← mulVec_mulVec,← mulVec_mulVec,cy,mulVec_zero,
    add_zero,one_mulVec] at hc
  exact hc

end OrbitRank

end LieVertices

end
end CommutingLifts
