import ProjectionConcrete

/-! In addition to contraction in the sup metric, verify ordinary
Euclidean contraction for the same affine system. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Quad Jets Fibre

def EuclideanContractions (L : System) :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i x, square 0 (L i x) ≤ r^2 * square 0 x

theorem sup_le_euclid (x : Point) : ‖x‖^2 ≤ square 0 x := by
  have coord_le (i : Fin 3) : |x i| ≤ √(square 0 x) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have a : (x 0)^2 ≤ square 0 x ∧ (x 1)^2 ≤ square 0 x ∧ (x 2)^2 ≤ square 0 x := by
      simp only [square,Pi.zero_apply,sub_zero]
      constructor
      · linarith only [sq_nonneg (x 1),sq_nonneg (x 2)]
      constructor
      · linarith only [sq_nonneg (x 0),sq_nonneg (x 2)]
      linarith only [sq_nonneg (x 0),sq_nonneg (x 1)]
    fin_cases i
    · exact a.1
    · exact a.2.1
    exact a.2.2
  have h := coord3 x _ (sqrt_nonneg _) (coord_le 0) (coord_le 1) (coord_le 2)
  exact (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr h |>.trans_eq
    (Real.sq_sqrt (by unfold square; positivity))

theorem entry_control (x : Point) : |drift x| ≤ ‖x‖ / 1000 := by
  have b (i : Fin 3) : -‖x‖ ≤ x i ∧ x i ≤ ‖x‖ := abs_le.mp (norm_le_pi_norm x i)
  unfold drift
  apply abs_le.mpr
  constructor <;> linarith only [b 0,b 1,b 2,norm_nonneg x]

theorem row_control (i : Bool) (x : Point) :
    |matrices i x 0| ≤ (61/100)*‖x‖ ∧
      |matrices i x 1| ≤ (51/100)*‖x‖ ∧
      |matrices i x 2| ≤ (46/100)*‖x‖ := by
  have b (j : Fin 3) : -‖x‖ ≤ x j ∧ x j ≤ ‖x‖ := abs_le.mp (norm_le_pi_norm x j)
  have h := abs_le.mp (entry_control x)
  cases i <;> simp only [left_matrix,right_matrix,diag,abs_le,pow_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,third] <;>
    repeat' apply And.intro
  all_goals linarith only [b 0,b 1,b 2,h,norm_nonneg x]

theorem concrete_euclidean : EuclideanContractions matrices := by
  refine ⟨19/20,by norm_num,by norm_num,?_⟩
  intro i x
  obtain ⟨a,b,c⟩ := row_control i x
  have sq {x z : ℝ} (h : |x| ≤ z) : x^2 ≤ z^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  simp only [square,Pi.zero_apply,sub_zero] at *
  have h := sup_le_euclid x
  simp only [square,Pi.zero_apply,sub_zero] at h
  linarith only [sq a,sq b,sq c,h,sq_nonneg ‖x‖]

end Critical.Cantor.Projection
end
