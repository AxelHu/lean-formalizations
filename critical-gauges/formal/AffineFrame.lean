import EuclideanVolumes
import ChartSource

/-! Singular-value covers do not need a measurable choice of principal
axes in the affine case. Even expanding prefixes are allowed. -/
noncomputable section
open FlagRecovery.Barrier.Passage Module Set
open scoped RealInnerProductSpace
namespace Critical.Selected

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ}

def affineSides (D : E →L[ℝ] E) (i : Fin d) := -Real.log (D.toLinearMap.singularValues i)

theorem affine_frame (D : E →L[ℝ] E) (inj : Function.Injective D)
    (rank : finrank ℝ E = d) (b : E) {K : ℝ} {X : Set E}
    (inside : ∀ y ∈ X, ∃ x, ‖x‖ ≤ K ∧ D x + b = y) :
    scaledChart X K (d : ℝ) (affineSides (d := d) D) := by
  choose x hx ex using fun y : X => inside y y.property
  let B := principal D rank
  let s := D.toLinearMap.singularValues
  have pos (i : Fin d) : 0 < s i :=
    (D.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp inj)
      i (rank.symm ▸ i.isLt)
  let w (y : X) (i : Fin d) := s i * ⟪B i,x y⟫
  refine ⟨w,?_,?_⟩
  · intro y i
    rw [affineSides,neg_neg,Real.exp_log (pos i),mul_comm K]
    have a := abs_real_inner_le_norm (B i) (x y)
    rw [B.norm_eq_one,one_mul] at a
    unfold w
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pos i)]
    exact mul_le_mul_of_nonneg_left (a.trans (hx y)) (pos i).le
  · intro y z t bound
    rw [← ex y,← ex z,dist_eq_norm,add_sub_add_right_eq_sub,← map_sub,principal_norm D rank]
    let v := axial B s (x y - x z)
    change ‖v‖ ≤ _
    calc
      _ = ‖∑ i, B.repr v i • B i‖ := by rw [B.sum_repr]
      _ ≤ ∑ _i : Fin d, t := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,B.norm_eq_one,mul_one,B.repr_apply_apply]
        unfold v
        rw [axial_coord,inner_sub_right,mul_sub]
        exact bound i
      _ = _ := by simp

end Critical.Selected
