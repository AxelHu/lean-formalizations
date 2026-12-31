import ChartMove.Domain

/-! # Both factors and both inverses from one smallness test -/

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

section Barrier

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

/-- For C unit lower and B upper, the two errors have disjoint entries. -/
lemma complementary (hc : up d C = 1) (hb : up d B = B) (he : B + A = C) :
    ‖B-1‖ ≤ ‖A‖ ∧ ‖C-1‖ ≤ ‖A‖ := by
  have e : B + up d A = 1 := by rw [← hb,← map_add,he,hc]
  have h : B-1 = -up d A := by rw [← e]; abel
  have h' : C-1 = A - up d A := by rw [← he,← e]; abel
  rw [h,h',norm_neg]
  exact ⟨up_bound A,rest_bound A⟩

lemma barrier (hc : up d C = 1) (hb : up d B = B) (he : B + A = C)
    (h : ‖A‖ ≤ a * ‖B‖) (ha : a < 1) (ha' : 0 ≤ a) :
    ‖B-1‖ ≤ a/(1-a) ∧ ‖C-1‖ ≤ a/(1-a) := by
  obtain ⟨h₁,h₂⟩ := complementary hc hb he
  have h₃ : ‖B‖ ≤ ‖A‖ + 1 := by
    calc
      ‖B‖ = ‖B-1+1‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ (one_bound d))
  have h₄ : ‖A‖ ≤ a/(1-a) := by
    apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    linarith only [h.trans (mul_le_mul_of_nonneg_left h₃ ha')]
  exact ⟨h₁.trans h₄,h₂.trans h₄⟩

def radius (d : ℕ) (ε : ℝ) := d*ε / (1-d*ε)

lemma radius_nn (he : 0 ≤ ε) (he' : (d:ℝ)*ε < 1) : 0 ≤ radius d ε :=
  div_nonneg (by positivity) (sub_nonneg.mpr he'.le)

lemma radius_small (he : 0 ≤ ε) (he' : (d:ℝ)*ε ≤ 1/2) :
    radius d ε ≤ 2*d*ε ∧ radius d ε ≤ 1 := by
  have hh : 0 ≤ (d:ℝ)*ε := by positivity
  have h : radius d ε ≤ 2*d*ε := by
    apply (div_le_iff₀ (by linarith : 0 < 1-d*ε)).mpr
    linarith only [mul_le_mul_of_nonneg_left he' hh]
  exact ⟨h,h.trans (by linarith)⟩

end Barrier

section Accuracy

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

theorem Split.forward (h : Split W Z P) (hw : ‖W.val-1‖ ≤ ε)
    (hε : (d:ℝ)*ε < 1) :
    ‖P.inv-1‖ ≤ radius d ε ∧ ‖Z.val-1‖ ≤ radius d ε := by
  have he : P.inv + (W.val - 1) * P.inv = Z.val := by
    rw [Matrix.sub_mul,Matrix.one_mul,add_sub_cancel, h.product]
    rw [Units.val_mul,Matrix.mul_assoc,P.val_inv,Matrix.mul_one]
  refine barrier (up_lower h.lower) (up_upper (upper_inv h.upper)) he ?_ hε
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hw))
  exact (ChartMove.product _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)) (norm_nonneg _))

theorem Split.backward (h : Split W Z P) (hw : ‖W.inv-1‖ ≤ ε)
    (hε : (d:ℝ)*ε < 1) :
    ‖P.val-1‖ ≤ radius d ε ∧ ‖Z.inv-1‖ ≤ radius d ε := by
  have he : P.val + P.val * (W.inv - 1) = Z.inv := by
    rw [Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]
    change P.val * (W⁻¹).val = (Z⁻¹).val
    rw [← Units.val_mul,h.product,mul_inv_rev,mul_inv_cancel_left]
  refine barrier (up_lower (lower_inv h.lower)) (up_upper h.upper) he ?_ hε
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hw))
  refine (ChartMove.product _ _).trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_)
  ring

end Accuracy

end ChartMove
end
