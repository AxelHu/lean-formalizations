import ChartMove.Projection

/-! # The pivot operator on the space of all matrices -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace ChartMove
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles
open scoped Matrix.Norms.Elementwise

section Equation

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

/-- Solve for the inverse upper factor using the entire matrix space. -/
def equation (A : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun B := B + up d ((A-1)*B)
  map_add' := by
    intro B C
    rw [Matrix.mul_add,map_add]
    abel
  map_smul' := by
    intro r B
    rw [Matrix.mul_smul,map_smul,smul_add]
    rfl

lemma equation_at (A B : Mat d) :
    equation A B = B + up d ((A-1)*B) := rfl

lemma equation_inj (h : (d:ℝ) * ‖A-1‖ < 1) : Function.Injective (equation A) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro B hb
  have he : B = -up d ((A-1)*B) := eq_neg_of_add_eq_zero_left hb
  have hf : ‖B‖ ≤ (d:ℝ) * ‖A-1‖ * ‖B‖ := calc
    ‖B‖ = ‖-up d ((A-1)*B)‖ := congrArg (‖·‖) he
    _ ≤ ‖(A-1)*B‖ := by rw [norm_neg];exact up_bound _
    _ ≤ _ := product _ _
  by_contra hn
  exact (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)).not_ge
    ((one_mul _).trans_le hf)

theorem solve (h : (d:ℝ) * ‖A-1‖ < 1) : ∃! B, equation A B = 1 := by
  have hi := equation_inj h
  obtain ⟨B,hb⟩ := LinearMap.injective_iff_surjective.mp hi 1
  exact ⟨B,hb,fun _ he ↦ hi (he.trans hb.symm)⟩

theorem solution (h : equation A B = 1) :
    Typical.Upper B ∧ up d (A*B) = 1 := by
  have hu : Typical.Upper B := by
    intro i j hij
    have he := congrArg (fun M : Mat d ↦ M i j) h
    change equation A B i j = (1 : Mat d) i j at he
    rw [equation_at,Matrix.add_apply,up_at,if_neg hij.not_ge,add_zero,
      Matrix.one_apply_ne hij.ne'] at he
    exact he
  refine ⟨hu,?_⟩
  rw [equation_at,Matrix.sub_mul,Matrix.one_mul,map_sub,up_upper hu] at h
  exact (add_sub_cancel _ _).symm.trans h

end Equation

section Factors

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

lemma upper_inv (h : Typical.Upper X.val) : Typical.Upper X.inv := by
  letI := X.invertible
  have hl : X.val.BlockTriangular id := by
    intro i j he
    exact h i j he
  have hi := Matrix.blockTriangular_inv_of_blockTriangular hl
  rw [Matrix.inv_eq_left_inv X.inv_val] at hi
  exact fun _ _ he ↦ hi he

lemma below (h : up d A = 1) :
    (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = 1) := by
  have he (i j) : up d A i j = (1 : Mat d) i j := congrArg (fun M ↦ M i j) h
  constructor
  · intro i j hij
    simpa only [up_at,if_pos hij.le,Matrix.one_apply_ne hij.ne] using he i j
  · intro i
    simpa only [up_at,if_pos le_rfl,Matrix.one_apply_eq] using he i i

lemma unit_lower (h : up d A = 1) : IsUnit A := by
  have hl : A.BlockTriangular OrderDual.toDual := fun {_ _} he ↦ (below h).1 _ _ he
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_lowerTriangular A hl]
  simp only [(below h).2,prod_const_one,isUnit_one]

lemma is_lower (h : up d X.val = 1) : CutRecovery.Lower X := by
  obtain ⟨hl,hd⟩ := below h
  letI := X.invertible
  have hu : X.val.BlockTriangular OrderDual.toDual := fun {_ _} he ↦ hl _ _ he
  have hi := Matrix.blockTriangular_inv_of_blockTriangular hu
  rw [Matrix.inv_eq_left_inv X.inv_val] at hi
  have hr : ∀ i j, i < j → X.inv i j = 0 := fun _ _ he ↦ hi he
  refine ⟨hl,hr,hd,fun i ↦ ?_⟩
  have he := congrArg (fun M : Mat d ↦ M i i) X.val_inv
  change (X.val * X.inv) i i = (1 : Mat d) i i at he
  rw [Matrix.mul_apply,sum_eq_single i,hd,one_mul,Matrix.one_apply_eq] at he
  · exact he
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hji|hji
    · rw [hr j i hji,mul_zero]
    · rw [hl i j hji,zero_mul]
  · simp

end Factors

end ChartMove
end
