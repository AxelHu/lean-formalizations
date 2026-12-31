import ChartMove.Shift

/-! # The scaled upper matrix and its diagonal limit -/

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

section Diagonal

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s t : Block d}

def diag (P : Frame d) : Block d := fun i ↦ P.val i i

def diagonalPart (P : Frame d) := axes (diag P)

lemma diag_product (hp : Typical.Upper P.val) (i : Fin d) :
    P.val i i * P.inv i i = 1 := by
  have h : (P.val * P.inv) i i = (1 : Mat d) i i := congrArg (fun A ↦ A i i) P.val_inv
  rw [Matrix.mul_apply,sum_eq_single i,Matrix.one_apply_eq] at h
  · exact h
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h'|h'
    · rw [hp i j h',zero_mul]
    · rw [upper_inv hp j i h',mul_zero]
  · simp

lemma diag_ne (hp : Typical.Upper P.val) (i : Fin d) : diag P i ≠ 0 :=
  left_ne_zero_of_mul ((diag_product hp i).trans_ne one_ne_zero)

lemma diag_value (hp : Typical.Upper P.val) (i : Fin d) :
    unitEntry (diag P i) = P.val i i := if_neg (diag_ne hp i)

lemma diag_inverse (hp : Typical.Upper P.val) (i : Fin d) :
    (unitEntry (diag P i))⁻¹ = P.inv i i := by
  rw [diag_value hp]
  exact inv_eq_of_mul_eq_one_right (diag_product hp i)

def smallUpper (P : Frame d) (s : Block d) := (diagonalPart P)⁻¹ * scale s P

lemma upper_at (hp : Typical.Upper P.val) (s : Block d) (i j : Fin d) :
    (smallUpper P s).val i j = P.inv i i * (scale s P).val i j := by
  change (Matrix.diagonal (fun a ↦ (unitEntry (diag P a))⁻¹) * (scale s P).val) i j = _
  rw [Matrix.diagonal_mul,diag_inverse hp]

lemma upper_inv_at (hp : Typical.Upper P.val) (s : Block d) (i j : Fin d) :
    (smallUpper P s).inv i j = (scale s P⁻¹).val i j * P.val j j := by
  have he : (smallUpper P s)⁻¹ = scale s P⁻¹ * diagonalPart P := by
    simp [smallUpper,FlagTiles.scale,mul_assoc]
  change ((smallUpper P s)⁻¹).val i j = _
  rw [he]
  change ((scale s P⁻¹).val * Matrix.diagonal (fun a ↦ unitEntry (diag P a))) i j = _
  rw [Matrix.mul_diagonal,diag_value hp]

end Diagonal

section Vanishing

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s t : Block d}

def Fading (s : Block d) (a : ℝ) := ∀ i j, j < i → |root s i j| ≤ a

lemma scale_decay (hs : Fading s a) (hb : Bound P c) (ha : 0 ≤ a) (h : i < j) :
    |(scale s P).val i j| ≤ a*c := by
  rw [scale_at,show (unitEntry (s i))⁻¹ * P.val i j * unitEntry (s j) =
    root s j i * P.val i j by unfold root;ring,abs_mul]
  exact mul_le_mul (hs _ _ h) (hb i j) (abs_nonneg _) ha

lemma scale_above (h : Typical.Upper P.val) (s : Block d) (hij : j < i) :
    (scale s P).val i j = 0 := by
  rw [scale_at,h i j hij,mul_zero,zero_mul]

lemma scale_eq (P : Frame d) (s : Block d) (i : Fin d) :
    (scale s P).val i i = P.val i i := by
  rw [scale_at,mul_assoc,mul_comm (P.val i i),← mul_assoc,inv_mul_cancel₀ (nz _),one_mul]

theorem vanish (hs : Fading s a) (ha : 0 ≤ a) (hp : Cap P c) (hc : 0 ≤ c) :
    Close (smallUpper P s) (a*c^2) := by
  have h := hp.above
  have h' : Typical.Upper (P⁻¹).val := hp.inverse
  have he : 0 ≤ a*c^2 := by positivity
  constructor
  · apply (near_iff he).mpr
    intro i j
    rw [upper_at h]
    rcases lt_trichotomy i j with hij|hij|hij
    · rw [Matrix.one_apply_ne hij.ne,sub_zero,abs_mul]
      exact (mul_le_mul (hp.back i i) (scale_decay hs hp.size ha hij)
        (abs_nonneg _) hc).trans_eq (by ring)
    · subst j
      rw [scale_eq,mul_comm,diag_product h,Matrix.one_apply_eq,sub_self,abs_zero]
      exact he
    rw [scale_above h s hij,mul_zero,Matrix.one_apply_ne hij.ne',sub_self,abs_zero]
    exact he
  · refine (Matrix.norm_le_iff he).mpr fun i j ↦ ?_
    rw [Matrix.sub_apply,Real.norm_eq_abs,upper_inv_at h]
    rcases lt_trichotomy i j with hij|hij|hij
    · rw [Matrix.one_apply_ne hij.ne,sub_zero,abs_mul]
      exact (mul_le_mul (scale_decay hs hp.back ha hij) (hp.size j j) (abs_nonneg _)
        (mul_nonneg ha hc)).trans_eq (by ring)
    · subst j
      rw [scale_eq,mul_comm,Matrix.one_apply_eq]
      change |P.val i i * P.inv i i - 1| ≤ _
      rw [diag_product h,sub_self,abs_zero]
      exact he
    rw [scale_above h' s hij,zero_mul,Matrix.one_apply_ne hij.ne',sub_self,abs_zero]
    exact he

end Vanishing

end ChartMove
end
