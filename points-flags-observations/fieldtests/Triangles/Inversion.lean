import Fibres.Reference

/-! # Changing from the terminal frame to the word axes -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Triangles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

section ReverseWord

variable {d : ℕ} {U K T : Frame d} {s : Block d} {M r : ℝ}

lemma exchange (H : Join U K T s) (hu : CutRecovery.Lower U) :
    Join K U T⁻¹ s where
  word := hu
  tail := ⟨H.tail.right,H.tail.left,H.tail.counit,H.tail.unit⟩
  nz := H.nz
  product := by
    change K.val * Matrix.diagonal s = U.val * Matrix.diagonal s * T.inv
    rw [H.product,Matrix.mul_assoc (K.val * _),T.val_inv,Matrix.mul_one]

/-- The normalized word and its inverse can be bounded on the sample
without a separate estimate for either of them. -/
theorem word_bounds (H : Join U K T s) (hu : CutRecovery.Lower U)
    (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hu₁ : Bound U.val M) (hu₂ : Bound U.inv M)
    (ht₁ : Bound T.val M) (ht₂ : Bound T.inv M)
    (hs : ∀ i j, j < i → |s i / s j| ≤ r)
    (he : (d:ℝ) * (M * r * M) ≤ M) :
    Bound K.val (2*M) ∧ Bound K.inv (2*M) := by
  have hx := exchange H hu
  have ht {x y : ℝ} (ha : |x - y| ≤ (d:ℝ) * (M*r*M)) (hb : |y| ≤ M) :
      |x| ≤ 2*M := by
    calc
      _ = |x-y+y| := by rw [sub_add_cancel]
      _ ≤ |x-y| + |y| := abs_add_le _ _
      _ ≤ 2*M := by linarith only [ha,hb,he]
  exact ⟨fun i j ↦ ht (hx.column_error hM hr hu₁ ht₂ hs i j) (hu₁ i j),
    fun i j ↦ ht (hx.row_error hM hr hu₂ ht₁ hs i j) (hu₂ i j)⟩

theorem graph_error (H : Join U K T s)
    (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hk₁ : Bound K.val M) (hk₂ : Bound K.inv M)
    (ht₁ : Bound T.val M) (ht₂ : Bound T.inv M) (hu₂ : Bound U.inv M)
    (hs : ∀ i j, j < i → |s i / s j| ≤ r) (k : ℕ) (i j : Fin d) :
    |proj U k i j - proj K k i j| ≤
      (d:ℝ) * (2 * ((d:ℝ) * (M*r*M)) * M) := by
  simp only [proj,Matrix.of_apply,← Finset.sum_sub_distrib]
  apply total_bound
  intro a
  have hn : 0 ≤ (d:ℝ) * (M*r*M) := by positivity
  by_cases ha : a.val < k
  · simp only [ha,if_true]
    have h₁ := H.column_error hM hr hk₁ ht₁ hs i a
    have h₂ := H.row_error hM hr hk₂ ht₂ hs a j
    rw [show U.val i a * U.inv a j - K.val i a * K.inv a j =
      (U.val i a - K.val i a) * U.inv a j +
        (U.inv a j - K.inv a j) * K.val i a by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul h₁ (hu₂ a j) (abs_nonneg _) hn,
      mul_le_mul h₂ (hk₁ i a) (abs_nonneg _) hn]
  · simp only [ha,if_false,sub_self,abs_zero]
    positivity

end ReverseWord

end Triangles
end
