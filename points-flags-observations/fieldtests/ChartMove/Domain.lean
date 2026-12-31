import ChartMove.Equation

/-! # The full domain of the triangular chart -/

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

section Decompose

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

structure Split (W Z P : Frame d) : Prop where
  lower : CutRecovery.Lower Z
  upper : Typical.Upper P.val
  product : W = Z * P

theorem of_solution (h : equation W.val B = 1) :
    ∃ Z P : Frame d, Split W Z P ∧ P.inv = B := by
  obtain ⟨hu,hl⟩ := solution h
  obtain ⟨Z,hz⟩ := unit_lower hl
  let P := Z⁻¹ * W
  have hb : P.inv = B := by
    change (P⁻¹).val = _
    rw [show P⁻¹ = W⁻¹ * Z by simp [P],Units.val_mul,hz,← Matrix.mul_assoc]
    change W.inv * W.val * _ = _
    rw [W.inv_val,Matrix.one_mul]
  have hu' : Typical.Upper P.val := by
    have ha : Typical.Upper (P⁻¹).val := by change Typical.Upper P.inv;rw [hb];exact hu
    exact upper_inv ha
  exact ⟨Z,P,⟨is_lower (by rw [hz];exact hl),hu',(mul_inv_cancel_left Z W).symm⟩,hb⟩

lemma Split.solution (h : Split W Z P) : equation W.val P.inv = 1 := by
  rw [equation_at,Matrix.sub_mul,Matrix.one_mul,map_sub,up_upper (upper_inv h.upper),
    ← show (P⁻¹).val = P.inv from rfl,← Units.val_mul,h.product,mul_inv_cancel_right,
    up_lower h.lower]
  exact add_sub_cancel _ _

theorem near_split (h : (d:ℝ) * ‖W.val-1‖ < 1) : ∃ Z P, Split W Z P := by
  obtain ⟨B,hb,_⟩ := solve h
  obtain ⟨Z,P,hs,_⟩ := of_solution (W := W) hb
  exact ⟨Z,P,hs⟩

lemma unique (h : (d:ℝ) * ‖W.val-1‖ < 1) (hs : Split W Z P) (ht : Split W Y Q) :
    Z = Y ∧ P = Q := by
  have he : P.inv = Q.inv := equation_inj h (hs.solution.trans ht.solution.symm)
  have hp : P = Q := inv_injective (Units.ext he)
  rw [hp] at hs
  exact ⟨mul_right_cancel (hs.product.symm.trans ht.product),hp⟩

end Decompose

section Uniqueness

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

lemma Split.unique_factors (h : Split W Z P) (h' : Split W Y Q) : Z = Y ∧ P = Q := by
  have he : Z⁻¹ * Y = P * Q⁻¹ := by
    apply mul_left_cancel (a := Z)
    rw [mul_inv_cancel_left,← mul_assoc,← h.product,h'.product,mul_inv_cancel_right]
  have hl := lower_mul (lower_inv h.lower) h'.lower
  have hu : Typical.Upper (Z⁻¹ * Y).val := by
    rw [he]
    exact h.upper.mul (upper_inv h'.upper)
  have h₁ : Z⁻¹ * Y = 1 := Units.ext ((up_upper hu).symm.trans (up_lower hl))
  have hz := inv_mul_eq_one.mp h₁
  rw [hz] at h
  exact ⟨hz,mul_left_cancel (h.product.symm.trans h'.product)⟩

theorem domain (W : Frame d) : (∃ Z P, Split W Z P) ↔
    Function.Bijective (equation W.val) := by
  constructor
  · rintro ⟨Z,P,h⟩
    have h₁ : Function.Injective (equation W.val) := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro B hb
      have hx : equation W.val (B + P.inv) = 1 := by
        rw [map_add,hb,zero_add]
        exact h.solution
      obtain ⟨Y,Q,h',he⟩ := of_solution (W := W) hx
      rw [← (h.unique_factors h').2] at he
      exact add_right_cancel (he.symm.trans (zero_add _).symm)
    exact ⟨h₁,LinearMap.injective_iff_surjective.mp h₁⟩
  · intro h
    obtain ⟨B,hb⟩ := h.2 1
    obtain ⟨Z,P,hs,_⟩ := of_solution (W := W) hb
    exact ⟨Z,P,hs⟩

end Uniqueness

end ChartMove
end
