import FlagTiles.Test

/-! # Complementary projections in the maximum entry norm -/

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

section Size

abbrev Mat (d : ℕ) := Atlas.Square (Fin d)

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

lemma entry (A : Mat d) (i j : Fin d) : |A i j| ≤ ‖A‖ :=
  (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j

lemma product (A B : Mat d) : ‖A*B‖ ≤ (d:ℝ) * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Real.norm_eq_abs,Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ ‖A‖ * ‖B‖)
    (fun k _ ↦ ?_)).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (entry A i k) (entry B k j) (abs_nonneg _) (norm_nonneg _)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

lemma one_bound (d : ℕ) : ‖(1 : Mat d)‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  rcases eq_or_ne i j with h|h
  · rw [h,Matrix.one_apply_eq,Real.norm_eq_abs,abs_one]
  · rw [Matrix.one_apply_ne h,norm_zero]
    exact zero_le_one

lemma small_iff (ha : 0 ≤ a) : ‖X.val‖ ≤ a ↔ Bound X a :=
  Matrix.norm_le_iff ha

lemma near_iff (ha : 0 ≤ a) : ‖X.val - 1‖ ≤ a ↔ Near X a :=
  Matrix.norm_le_iff ha

lemma triple (A B C : Mat d) :
    ‖A*B*C‖ ≤ (d:ℝ)^2 * ‖A‖ * ‖B‖ * ‖C‖ := by
  exact (product _ _).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (product _ _) (Nat.cast_nonneg d))
    (norm_nonneg _)).trans_eq (by ring))

end Size

section Projection

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

def up (d : ℕ) : Mat d →ₗ[ℝ] Mat d where
  toFun A := Matrix.of fun i j ↦ if i ≤ j then A i j else 0
  map_add' := by
    intro A B
    ext i j
    by_cases h : i ≤ j <;> simp [h]
  map_smul' := by
    intro r A
    ext i j
    by_cases h : i ≤ j <;> simp [h]

lemma up_at (A : Mat d) (i j : Fin d) : up d A i j = if i ≤ j then A i j else 0 := rfl

lemma up_bound (A : Mat d) : ‖up d A‖ ≤ ‖A‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ ?_
  rw [up_at]
  split
  · exact entry A i j
  rw [norm_zero]
  exact norm_nonneg _

lemma rest_bound (A : Mat d) : ‖A - up d A‖ ≤ ‖A‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ ?_
  rw [Matrix.sub_apply,up_at]
  split
  · rw [sub_self,norm_zero]
    exact norm_nonneg _
  rw [sub_zero]
  exact entry A i j

lemma up_upper (h : Typical.Upper A) : up d A = A := by
  ext i j
  rw [up_at]
  split
  · rfl
  · exact (h i j (lt_of_not_ge (by assumption))).symm

lemma up_lower (h : CutRecovery.Lower X) : up d X.val = 1 := by
  ext i j
  rw [up_at]
  rcases lt_trichotomy i j with he|he|he
  · rw [if_pos he.le,h.left i j he,Matrix.one_apply_ne he.ne]
  · subst j
    rw [if_pos le_rfl,h.unit,Matrix.one_apply_eq]
  · rw [if_neg he.not_ge,Matrix.one_apply_ne he.ne']

end Projection

end ChartMove
end
