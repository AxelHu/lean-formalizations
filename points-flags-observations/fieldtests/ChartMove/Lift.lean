import ChartMove.Diagonal

/-! # Lifting a normalized factorization back to the physical chart -/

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

section Lift

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s t : Block d}
variable {U V : Frame d}

lemma diag_above (P : Frame d) : Typical.Upper (diagonalPart P).val := by
  intro i j hij
  change Matrix.diagonal (fun k ↦ unitEntry (diag P k)) i j = 0
  rw [Matrix.diagonal_apply_ne _ hij.ne']

lemma turn_above (h : Typical.Upper P.val) (s : Block d) :
    Typical.Upper (turn s P).val := by
  intro i j he
  rw [turn_entry,h i j he,mul_zero]

theorem normalized_split (h : Split (smallUpper P s * Z) Y Q) :
    Split (scale s P * Z) (turn (diag P) Y) (diagonalPart P * Q) := by
  refine ⟨turn_lower _ h.lower,(diag_above P).mul h.upper,?_⟩
  have he : (diagonalPart P)⁻¹ * (scale s P * Z) = Y * Q := by
    rw [← mul_assoc]
    exact h.product
  have hh : scale s P * Z = diagonalPart P * (Y*Q) := by
    rw [← he,mul_inv_cancel_left]
  rw [hh]
  change diagonalPart P * (Y*Q) =
    (diagonalPart P * Y * (diagonalPart P)⁻¹) * (diagonalPart P * Q)
  simp [mul_assoc]

theorem lift (hx : Split (g*X) U P) (hy : Split (scale s P * Z) Y Q) :
    Split (g*(X*turn s Z)) (U * turn s Y) (turn s Q) ∧
      scale s (U⁻¹ * (U * turn s Y)) = Y := by
  refine ⟨⟨lower_mul hx.lower (turn_lower _ hy.lower),turn_above hy.upper s,?_⟩,?_⟩
  · have he := congrArg (turn s) hy.product
    rw [turn_times,turn_scale,turn_times] at he
    rw [← mul_assoc,hx.product,mul_assoc,he,mul_assoc]
  · rw [inv_mul_cancel_left,scale_turn]

end Lift

section DiagonalBound

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s t : Block d}

theorem diagonal_bound (hp : Cap P c) (hc : 0 ≤ c) (h : ‖Y.val - Z.val‖ ≤ a) :
    ‖(turn (diag P) Y).val - (turn (diag P) Z).val‖ ≤ c^2*a := by
  have ha := (norm_nonneg _).trans h
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
  rw [Real.norm_eq_abs,Matrix.sub_apply,turn_entry,turn_entry,← mul_sub,abs_mul]
  have hr : |root (diag P) i j| ≤ c^2 := by
    rw [root,diag_value hp.above,diag_inverse hp.above,abs_mul,pow_two]
    exact mul_le_mul (hp.size i i) (hp.back j j) (abs_nonneg _) hc
  exact mul_le_mul hr ((entry _ i j).trans h) (abs_nonneg _) (sq_nonneg c)

lemma relative_error (h : Close (Z⁻¹ * Y) ε) (hz : Balanced Z b) :
    ‖Y.val-Z.val‖ ≤ d*b*ε := by
  have hb := (norm_nonneg _).trans hz.val
  have he := (norm_nonneg _).trans h.val
  have heq : Y.val - Z.val = Z.val * ((Z⁻¹*Y).val - 1) := by
    rw [Matrix.mul_sub,← Units.val_mul,mul_inv_cancel_left,Matrix.mul_one]
  rw [heq]
  exact (product _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hz.val
    (Nat.cast_nonneg _)) h.val (norm_nonneg _) (by positivity))

lemma relative_error_inv (h : Close (Z⁻¹ * Y) ε) (hz : Balanced Z b) :
    ‖Y.inv-Z.inv‖ ≤ d*b*ε := by
  have hb := (norm_nonneg _).trans hz.inv
  have heq : Y.inv - Z.inv = ((Z⁻¹*Y).inv - 1) * Z.inv := by
    rw [Matrix.sub_mul,Matrix.one_mul]
    change _ = ((Z⁻¹*Y)⁻¹).val * (Z⁻¹).val - _
    rw [← Units.val_mul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
    rfl
  rw [heq]
  exact (product _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left h.inv
    (Nat.cast_nonneg _)) hz.inv (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h.inv))).trans_eq (by ring))

end DiagonalBound

end ChartMove
end
