import NearbyThin

/-! Uniform product distortion and one-site changes without
perturbation expansions of long products. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

theorem ey_pos : 0 ≤ ey := by intro i; fin_cases i <;> norm_num [ey]
theorem ez_pos : 0 ≤ ez := by intro i; fin_cases i <;> norm_num [ez]

theorem Small.row_bounds (h : Small z) (w : Path)
    (y : lin z w ey 0 ≤ spanX z w) (t : lin z w ez 0 ≤ spanX z w)
    {x : Point} (a : 0 ≤ x) :
    spanX z w * x 0 ≤ lin z w x 0 ∧
      lin z w x 0 ≤ spanX z w * (x 0 + x 1 + x 2) := by
  have c (j : Fin 3) : 0 ≤ x j := a j
  have b : 0 ≤ lin z w ey 0 := h.product_positive w ey_pos _
  have d : 0 ≤ lin z w ez 0 := h.product_positive w ez_pos _
  rw [row (lin z w) x 0]
  constructor
  · unfold spanX
    linarith only [mul_nonneg (c 1) b,mul_nonneg (c 2) d]
  unfold spanX at *
  linarith only [mul_le_mul_of_nonneg_left y (c 1),mul_le_mul_of_nonneg_left t (c 2)]

theorem column_sum (i : Bool) {x : Point} (a : EntryClose z x) :
    system z i x 0 + system z i x 1 + system z i x 2 ≤
      z.1 0 * x 0 + z.1 1 * x 1 + z.1 2 * x 2 + 3/1000 := by
  cases i
  · simp only [system,diagonal_apply]
    linarith
  have b (j : Fin 3) : system z true x j < z.1 j * x j + 1/1000 := (a j).2
  linarith only [b 0,b 1,b 2]

theorem Small.dual (h : Small z) (w : Path) :
    lin z w ey 0 ≤ spanX z w ∧ lin z w ez 0 ≤ spanX z w := by
  induction w using List.reverseRecOn with
  | nil => norm_num [ey,ez]
  | append_singleton w i ih =>
    have b := h.row_bounds w ih.1 ih.2 (h.positive i thin_ex.1)
    have a := (mul_le_mul_of_nonneg_left (h.first_row i thin_ex).1 (h.span_pos w).le).trans b.1
    have s : (59/100) * ex 0 = (59/100 : ℝ) := by norm_num [ex]
    rw [s] at a
    have upper {x : Point} (px : 0 ≤ x) (cx : EntryClose z x)
        (short : z.1 0 * x 0 + z.1 1 * x 1 + z.1 2 * x 2 + 3/1000 ≤ 59/100) :
        lin z w (system z i x) 0 ≤ lin z w (system z i ex) 0 :=
      (h.row_bounds w ih.1 ih.2 (h.positive i px)).2.trans
        ((mul_le_mul_of_nonneg_left ((column_sum i cx).trans short) (h.span_pos w).le).trans a)
    unfold spanX
    rw [lin_app,lin_app,lin_app]
    refine ⟨upper ey_pos h.coly ?_,upper ez_pos h.colz ?_⟩ <;>
      norm_num [ey,ez] <;> linarith only [h.middle,h.last]

end Critical.Cantor.Near
end
