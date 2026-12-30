import CommonInput.Orthogonal

/-! Two one-sided residuals control the gap between subspaces. -/

noncomputable section

namespace CommonInput

namespace Rigid

open Submodule ContinuousLinearMap
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One-sided control of a projection from a test on the original ball. -/
theorem lost_part (J K : Submodule ℝ E) {u : ℝ} (hu : 0 ≤ u)
    (near : ∀ x ∈ J, ‖x‖ ≤ 1 → ‖Kᗮ.starProjection x‖ ≤ u) :
    ‖J.starProjection - K.starProjection.comp J.starProjection‖ ≤ u := by
  apply opNorm_le_of_unit_norm hu
  intro x hx
  rw [sub_apply, comp_apply, ← Visible.erase_twice]
  exact near _ (J.starProjection_apply_mem x) ((J.norm_starProjection_apply_le x).trans_eq hx)

/-- The two inclusions can be estimated separately. The rank equality
itself is unnecessary for control of the projector difference. -/
theorem gap (J K : Submodule ℝ E) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (one : ∀ x ∈ J, ‖x‖ ≤ 1 → ‖Kᗮ.starProjection x‖ ≤ u)
    (two : ∀ x ∈ K, ‖x‖ ≤ 1 → ‖Jᗮ.starProjection x‖ ≤ v) :
    dist J.starProjection K.starProjection ≤ u + v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let X := J.starProjection - K.starProjection.comp J.starProjection
  let Y := K.starProjection - J.starProjection.comp K.starProjection
  have id : X - adjoint Y = J.starProjection - K.starProjection := by
    unfold X Y
    rw [map_sub, adjoint_comp, (isSelfAdjoint_starProjection J).adjoint_eq,
      (isSelfAdjoint_starProjection K).adjoint_eq, sub_sub_sub_cancel_right]
  have hb : ‖adjoint Y‖ ≤ v := by
    rw [adjoint.norm_map]
    exact lost_part K J hv two
  rw [dist_eq_norm, ← id]
  exact (norm_sub_le X (adjoint Y)).trans (add_le_add (lost_part J K hu one) hb)

theorem same_space {J K : Submodule ℝ E}
    (h : J.starProjection = K.starProjection) : J = K :=
  J.range_starProjection.symm.trans ((congrArg
    (fun A : E →L[ℝ] E => A.toLinearMap.range) h).trans K.range_starProjection)

end Rigid

end CommonInput
