import ChartMove.Regular

/-! # Exact differential in left and right coordinates -/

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

section Tangent

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

lemma upper_tangent (h : A ∈ cell d) (B : Mat d) :
    Typical.Upper (fderiv ℝ inverseUpper A B) := by
  have hf := (analytic_inverseUpper h).differentiableAt.hasFDerivAt
  have hc := (up d).toContinuousLinearMap.hasFDerivAt.comp A hf
  have he : inverseUpper =ᶠ[𝓝 A] (up d).toContinuousLinearMap ∘ inverseUpper := by
    filter_upwards [(cell_open d).mem_nhds h] with M hm
    exact (up_upper (solution (inverse_solves hm)).1).symm
  have hp : up d (fderiv ℝ inverseUpper A B) = fderiv ℝ inverseUpper A B :=
    DFunLike.congr_fun ((hc.congr_of_eventuallyEq he).unique hf) B
  intro i j hij
  rw [← hp,up_at,if_neg hij.not_ge]

lemma lower_tangent (h : A ∈ cell d) (B : Mat d) :
    up d (fderiv ℝ low A B) = 0 := by
  have hf := (analytic_low h).differentiableAt.hasFDerivAt
  have hc := (up d).toContinuousLinearMap.hasFDerivAt.comp A hf
  have he : (fun _ : Mat d ↦ (1 : Mat d)) =ᶠ[𝓝 A] (up d).toContinuousLinearMap ∘ low := by
    filter_upwards [(cell_open d).mem_nhds h] with M hm
    exact (solution (inverse_solves hm)).2.symm
  exact DFunLike.congr_fun ((hc.congr_of_eventuallyEq he).unique (hasFDerivAt_const _ _)) B

lemma tangent (h : A ∈ cell d) (B : Mat d) :
    fderiv ℝ low A B = A * fderiv ℝ inverseUpper A B + B * inverseUpper A := by
  have hf := (analytic_inverseUpper h).differentiableAt.hasFDerivAt
  have hd := (left d).hasFDerivAt.clm_apply hf
  exact DFunLike.congr_fun hd.fderiv B

lemma lower_zero (hx : CutRecovery.Lower X) (ha : up d A = 0) : up d (X.val*A) = 0 := by
  ext i j
  rw [up_at,Matrix.zero_apply]
  split
  next h =>
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    rcases lt_or_ge i k with hk|hk
    · rw [hx.left i k hk,zero_mul]
    have he : up d A k j = (0 : Mat d) k j := congrArg (fun M ↦ M k j) ha
    rw [up_at,if_pos (hk.trans h),Matrix.zero_apply] at he
    rw [he,mul_zero]
  · rfl

end Tangent

section Derivative

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

def strict (A : Mat d) := A - up d A

lemma strict_bound (A : Mat d) : ‖strict A‖ ≤ ‖A‖ := rest_bound _

/-- Left trivialization avoids all leading-minor denominators. -/
theorem trivialized (h : Split W Z P) (B : Mat d) :
    Z.inv * fderiv ℝ low W.val B = strict (Z.inv * B * P.inv) := by
  have hm : W.val ∈ cell d := (open_cell W).mp ⟨Z,P,h⟩
  let D := fderiv ℝ inverseUpper W.val B
  have hu : Typical.Upper (P.val * D) := h.upper.mul (upper_tangent hm B)
  have hw : Z.inv * W.val = P.val := by
    rw [h.product,Units.val_mul,← Matrix.mul_assoc,Z.inv_val,Matrix.one_mul]
  have he : Z.inv * fderiv ℝ low W.val B = P.val * D + Z.inv * B * P.inv := by
    rw [tangent hm,h.identify.1,Matrix.mul_add,← Matrix.mul_assoc,hw,
      ← Matrix.mul_assoc]
  have hz : up d (Z.inv * fderiv ℝ low W.val B) = 0 :=
    lower_zero (lower_inv h.lower) (lower_tangent hm B)
  rw [he,map_add,up_upper hu] at hz
  rw [he,strict,eq_neg_of_add_eq_zero_left hz]
  abel

theorem derivative (h : Split W Z P) (B : Mat d) :
    fderiv ℝ low W.val B = Z.val * strict (Z.inv * B * P.inv) := by
  rw [← trivialized h,← Matrix.mul_assoc,Z.val_inv,Matrix.one_mul]

theorem sensitivity (h : Split W Z P) :
    ‖fderiv ℝ low W.val‖ ≤ (d:ℝ)^3 * ‖Z.val‖ * ‖Z.inv‖ * ‖P.inv‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  rw [derivative h]
  refine (product _ _).trans ((mul_le_mul_of_nonneg_left
    ((strict_bound _).trans (triple _ _ _)) (by positivity)).trans_eq ?_)
  ring

theorem left_derivative (h : Split W Z P) (B : Mat d) :
    fderiv ℝ low W.val (B * W.val) = Z.val * strict (Z.inv * B * Z.val) := by
  have he : W.val * P.inv = Z.val := by
    rw [h.product,Units.val_mul,Matrix.mul_assoc,P.val_inv,Matrix.mul_one]
  rw [derivative h,← Matrix.mul_assoc,Matrix.mul_assoc _ W.val,he]

theorem right_derivative (h : Split W Z P) (B : Mat d) :
    fderiv ℝ low W.val (W.val * B) = Z.val * strict (P.val * B * P.inv) := by
  have he : Z.inv * W.val = P.val := by
    rw [h.product,Units.val_mul,← Matrix.mul_assoc,Z.inv_val,Matrix.one_mul]
  rw [derivative h,← Matrix.mul_assoc _ W.val,he]

end Derivative

end ChartMove
end
