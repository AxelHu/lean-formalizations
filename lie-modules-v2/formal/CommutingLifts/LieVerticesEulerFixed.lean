module
public import CommutingLifts.LieVerticesEulerParity

/-!
# Only flags fixed by the cyclic subgroup enter the trace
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

variable {G : Type} [Group G] [MulAction G X] (a : Box.System G K X)

open Box.System

omit [Fintype X] [DecidableEq X] [Field K] in
theorem fixes (g : G) (i : X) :
    g⁻¹ • i = i ↔ i ∈ fixedPoints (Subgroup.zpowers g) X := by
  rw [inv_smul_eq_iff,eq_comm]
  constructor
  · intro h k
    have hs : Subgroup.zpowers g ≤ stabilizer G i := Subgroup.zpowers_le.mpr h
    exact hs k.property
  · intro h
    exact h (⟨g,Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g)

theorem fixed_trace (g : G) :
    LinearMap.trace K (X → K) (signed a g) =
      ∑ i : fixedPoints (Subgroup.zpowers g) X, (-1 : K) ^ a.w i.val := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K X),Matrix.trace]
  let P := Subgroup.zpowers g
  let S := univ.filter (fun i : X => g⁻¹ • i = i)
  have hS (i : X) : i ∈ S ↔ i ∈ fixedPoints P X := by
    unfold S
    rw [mem_filter,and_iff_right (mem_univ _)]
    exact fixes g i
  rw [← sum_subtype S hS (fun i => (-1 : K) ^ a.w i)]
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change (Box.sign a.w K *ᵥ rotate g (Pi.single i 1)) i = _
  rw [Box.sign,mulVec_diagonal]
  change (-1 : K) ^ a.w i * (Pi.single i 1 : X → K) (g⁻¹ • i) = _
  rw [Pi.single_apply,mul_ite,mul_one,mul_zero]

theorem euler_trace (hn : Concentrated a.w a.d n) (g : G) :
    (-1 : K)^n * LinearMap.trace K a.H (a.rep g) =
      ∑ i : fixedPoints (Subgroup.zpowers g) X, (-1 : K) ^ a.w i.val :=
  (homology a hn g).symm.trans (fixed_trace a g)

end Euler

end LieVertices

end
end CommutingLifts
