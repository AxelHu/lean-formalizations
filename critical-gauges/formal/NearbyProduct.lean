import NearbyDual

/-! Quasimultiplicativity, comparison with the operator norm and
monotonicity under single-bit changes. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

theorem Small.comparison (h : Small z) (u : Path) {x : Point} (px : Thin x) :
    spanX z u * x 0 ≤ lin z u x 0 ∧ lin z u x 0 ≤ 3 * (spanX z u * x 0) := by
  obtain ⟨a,b⟩ := h.dual u
  have q := h.row_bounds u a b px.1
  refine ⟨q.1,q.2.trans ?_⟩
  rw [mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left (by linarith only [px.2]) (h.span_pos u).le

theorem Small.mult (h : Small z) (u v : Path) :
    spanX z u * spanX z v ≤ spanX z (u++v) ∧
    spanX z (u++v) ≤ 3 * (spanX z u * spanX z v) := by
  unfold spanX
  rw [lin_app]
  exact h.comparison u (h.thin_product v thin_ex)

theorem Small.operator (h : Small z) (u : Path) :
    spanX z u ≤ ‖lin z u‖ ∧ ‖lin z u‖ ≤ 3 * spanX z u := by
  constructor
  · rw [show spanX z u = ‖lin z u ex‖ from (h.thin_product u thin_ex).norm.symm]
    have a : ‖ex‖ = 1 := thin_ex.norm
    simpa only [a,mul_one] using (lin z u).le_opNorm ex
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (h.span_pos _).le)
  intro x
  have e : ‖lin z u (1 : Point)‖ ≤ 3 * spanX z u := by
    rw [(h.thin_product u thin_one).norm]
    simpa only [Pi.one_apply,mul_one] using (h.comparison u thin_one).2
  have upper (y : Point) : lin z u y ≤ ‖y‖ • lin z u 1 := by
    rw [← map_smul]
    apply h.monotone_product
    intro i
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact (le_abs_self _).trans (norm_le_pi_norm y i)
  have lower := upper (-x)
  rw [map_neg,norm_neg] at lower
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h.span_pos _).le)
    (norm_nonneg _))]
  intro j
  have a := upper x j
  have b := lower j
  simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at a b
  have c : ‖x‖ * lin z u 1 j ≤ 3 * spanX z u * ‖x‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (norm_le_pi_norm (lin z u 1) j)).trans e) (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨neg_le.mp (b.trans c),a.trans c⟩

theorem Small.change_bit (h : Small z) (u v : Path) :
    spanX z (u++[false]++v) ≤ spanX z (u++[true]++v) := by
  unfold spanX
  simp only [List.append_assoc,List.singleton_append,lin_app,lin_cons]
  exact h.monotone_product u (h.ordered (h.thin_product v thin_ex).1) 0

end Critical.Cantor.Near
end
