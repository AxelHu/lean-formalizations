import CutRecovery.Products

/-! # Two border strips from one product and a spectral gap -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Border

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {K T : Frame n} {s : Fin n → ℝ} {k h : Fin n}

variable {M r e : ℝ}

variable {i j : Fin n}

def Edge (k h i j : Fin n) := (h < i ∧ j = k) ∨ (i = h ∧ j < k)

lemma Lower.negative_row (H : Lower U) (hl : j < h) :
    proj U h.val h j = -U.inv h j := by
  rw [← H.row,Matrix.one_apply_ne hl.ne',zero_sub,neg_neg]

namespace Join

variable (H : Join U K T s) (HU : Lower U) (hk : k.val+1 = h.val)
include H HU hk

lemma anchor_eq : proj U h.val h k = proj K h.val h k + s h / s k * T.val h k := by
  rw [HU.simple k h hk,H.word.simple k h hk,H.pivot hk]

lemma border (side : Edge k h i j)
    (hM : 0 ≤ M) (he : 0 ≤ e) (hK : Bound K.val M) (hKi : Bound K.inv M)
    (hT : Bound T.val M) (hTi : Bound T.inv M)
    (hs : ∀ a, h < a → |s a / s k| ≤ e) (hs' : ∀ a, a < k → |s h / s a| ≤ e) :
    |proj U h.val i j - (proj K h.val i j +
      direction K k h i j * (s h / s k) * T.val h k)| ≤ (n:ℝ) * (M * e * M) := by
  rcases side with ⟨_,rfl⟩ | ⟨rfl,hj⟩
  · rw [← hk,HU.column,H.word.column,H.word.new_column]
    exact H.forward_error hk hM he hK hT hs i
  have hj' : j < i := by omega
  rw [HU.negative_row hj',H.word.negative_row hj',H.word.new_row]
  exact H.inverse_error hk hM he hKi hTi hs' j

end Join

end Border

section Budget

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {K T : Frame n} {s : Fin n → ℝ} {k h : Fin n}

variable {M r e : ℝ}

variable {i j : Fin n}

/-- a and b bound the modulus of the pivot scale, including its
subexponential fluctuation. r bounds every strictly lower diagonal ratio. -/
structure Sizes where
  a : ℝ
  b : ℝ
  M : ℝ
  r : ℝ
  pos : 0 < a
  cap : 0 ≤ b
  norm : 0 ≤ M
  gap : 0 ≤ r

def Sizes.angle (S : Sizes) (n : ℕ) := (n:ℝ) * (S.M * S.r * S.M)
def Sizes.width (S : Sizes) (n : ℕ) := S.angle n * S.b

structure Approx (U K T : Frame n) (s : Fin n → ℝ) (k h : Fin n) (S : Sizes) : Prop
    extends Join U K T s where
  start : Lower U
  K1 : Bound K.val S.M
  K2 : Bound K.inv S.M
  T1 : Bound T.val S.M
  T2 : Bound T.inv S.M
  small : ∀ i j, j < i → |s i / s j| ≤ S.r
  floor : S.a ≤ |s h / s k|
  ceil : |s h / s k| ≤ S.b

namespace Approx
variable {S : Sizes} (H : Approx U K T s k h S)
include H

lemma prefer (hl : Edge k h i j) :
    |direction U k h i j - direction K k h i j| ≤ S.angle n := by
  rcases hl with ⟨_,rfl⟩ | ⟨rfl,_⟩
  · rw [H.start.new_column,H.word.new_column]
    exact H.toJoin.column_error S.norm S.gap H.K1 H.T1 H.small _ _
  rw [H.start.new_row,H.word.new_row]
  exact H.toJoin.row_error S.norm S.gap H.K2 H.T2 H.small _ _

lemma vertical (i : Fin n) (hi : h < i) : |s i / s k| ≤ S.r * S.b := by
  rw [← div_mul_div_cancel₀ (H.nz h),abs_mul]
  exact mul_le_mul (H.small i h hi) H.ceil (abs_nonneg _) S.gap

lemma horizontal (j : Fin n) (hj : j < k) : |s h / s j| ≤ S.r * S.b := by
  rw [← div_mul_div_cancel₀ (H.nz k),abs_mul,mul_comm]
  exact mul_le_mul (H.small k j hj) H.ceil (abs_nonneg _) S.gap

lemma narrow (hk : k.val+1 = h.val) (hl : Edge k h i j) :
    |proj U h.val i j - ((proj K h.val i j - direction K k h i j * proj K h.val h k) +
      direction K k h i j * proj U h.val h k)| ≤ S.width n := by
  rw [H.toJoin.anchor_eq H.start hk]
  have hm := H.toJoin.border H.start hk hl S.norm (mul_nonneg S.gap S.cap)
    H.K1 H.K2 H.T1 H.T2 H.vertical H.horizontal
  unfold Sizes.width Sizes.angle
  convert hm using 1
  · congr 1
    ring
  ring
end Approx

end Budget

end LocalTest.Masked.CutRecovery
end
