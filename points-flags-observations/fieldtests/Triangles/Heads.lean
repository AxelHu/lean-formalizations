import Fibres.Reference

/-! # Affine heads and row graphs -/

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

section Leading

open Matrix

variable {k d : ℕ} {K : Frame d} {s z y b : Block d}

def start (hk : k ≤ d) (x : Block d) : Block k :=
  fun i ↦ x (Fin.castLE hk i)

def headBlock (hk : k ≤ d) (K : Frame d) (s : Block d) : FirstCut.Square k :=
  (K.val * Matrix.diagonal s).submatrix (Fin.castLE hk) (Fin.castLE hk)

def slope (hk : k ≤ d) (K : Frame d) (i : Fin d) : Block k :=
  start hk (proj K k i)

def intercept (hk : k ≤ d) (K : Frame d) (b : Block d) (i : Fin d) : ℝ :=
  b i - slope hk K i ⬝ᵥ start hk b

lemma head_sum (hk : k ≤ d) (x : Block d) :
    (∑ i : Fin k, x (Fin.castLE hk i)) =
      ∑ i : Fin d, if i.val < k then x i else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hk i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (fun l : Fin d ↦ l.val) h)
  · intro i hi
    exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _,rfl⟩

lemma leading (hk : k ≤ d) (hK : CutRecovery.Lower K)
    (hy : y = b + (K.val * Matrix.diagonal s) *ᵥ z) :
    start hk y = start hk b + headBlock hk K s *ᵥ start hk z := by
  subst y
  ext i
  simp only [start,Pi.add_apply,headBlock,Matrix.mulVec,dotProduct,submatrix_apply]
  congr 1
  rw [head_sum hk (fun j ↦ (K.val * diagonal s) (Fin.castLE hk i) j * z j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < k
  · exact (if_pos h).symm
  rw [if_neg h, Matrix.mul_diagonal,
    hK.left _ _ (show Fin.castLE hk i < j from
      (show i.val < j.val from lt_of_lt_of_le i.isLt (le_of_not_gt h))),
    zero_mul,zero_mul]

lemma determinant (hk : k ≤ d) (hK : CutRecovery.Lower K) (s : Block d) :
    (headBlock hk K s).det = ∏ i : Fin k, s (Fin.castLE hk i) := by
  rw [Matrix.det_of_lowerTriangular]
  · exact Finset.prod_congr rfl fun i _ ↦ by
      simp [headBlock,Matrix.mul_diagonal,hK.unit]
  intro i j hj
  change i < j at hj
  simp [headBlock,Matrix.mul_diagonal,
    hK.left _ _ (show Fin.castLE hk i < Fin.castLE hk j from hj)]

end Leading

section Truncation

open Matrix

variable {k d : ℕ} {K U T : Frame d} {s z y b : Block d}
    {M r ρ : ℝ}

lemma along (k : ℕ) (K : Frame d) (i j : Fin d) :
    (proj K k * K.val) i j = if j.val < k then K.val i j else 0 := by
  simp only [mul_apply,proj,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (a : Fin d) : (∑ l, (if a.val < k then K.val i a*K.inv a l else 0) * K.val l j)
      = if a = j then (if j.val < k then K.val i j else 0) else 0 := by
    by_cases ha : a.val < k
    · simp only [ha,if_true,mul_assoc,← Finset.mul_sum,← Matrix.mul_apply,K.inv_val]
      by_cases he : a = j
      · subst a
        simp [ha]
      · simp [Matrix.one_apply_ne he,he]
    · by_cases he : a = j
      · subst a
        simp [ha]
      · simp [ha, he]
  rw [Finset.sum_congr rfl (fun a _ ↦ h a)]
  simp

lemma projected (hk : k ≤ d) (hK : CutRecovery.Lower K) (i : Fin d) (y : Block d) :
    slope hk K i ⬝ᵥ start hk y = (proj K k *ᵥ y) i := by
  simp only [slope,start,dotProduct,mulVec]
  rw [head_sum hk (fun j ↦ proj K k i j * y j)]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : j.val < k
  · rw [if_pos h]
  · rw [if_neg h,hK.tail i (le_of_not_gt h),zero_mul]

lemma residual (hk : k ≤ d) (hK : CutRecovery.Lower K)
    (hy : y = b + (K.val * Matrix.diagonal s) *ᵥ z) (i : Fin d) :
    y i - (intercept hk K b i + slope hk K i ⬝ᵥ start hk y) =
    ∑ j : Fin d, if j.val < k then 0 else K.val i j * s j * z j := by
  subst y
  rw [intercept,projected hk hK,projected hk hK,Matrix.mulVec_add,
    Pi.add_apply,Pi.add_apply,Matrix.mulVec_mulVec,← Matrix.mul_assoc]
  rw [show ∀ a b c d : ℝ, a+b-(a-c+(c+d))=b-d by intros; ring]
  simp only [mulVec,dotProduct,← Finset.sum_sub_distrib,Matrix.mul_diagonal,along]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : j.val < k <;> simp [h]

lemma residual_bound (hk : k ≤ d) (hK : CutRecovery.Lower K)
    (hy : y = b + (K.val * Matrix.diagonal s) *ᵥ z) (i : Fin d)
    (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hb : Bound K.val M) (hz : ∀ j, |z j| ≤ M)
    (hs : ∀ j : Fin d, k ≤ j.val → |s j| ≤ ρ) :
    |y i - (intercept hk K b i + slope hk K i ⬝ᵥ start hk y)| ≤
      (d:ℝ) * (M * ρ * M) := by
  rw [residual hk hK hy]
  apply total_bound
  intro j
  by_cases h : j.val < k
  · rw [if_pos h,abs_zero]
    positivity
  · rw [if_neg h]
    exact CutRecovery.triple (hb i j) (hs j (le_of_not_gt h)) (hz j)

end Truncation

section Diameter

open Matrix

variable {k d : ℕ} {K U T : Frame d} {s z y b : Block d}
    {M r ρ : ℝ}

lemma row_norm (hk : k ≤ d) (hK : Bound K.val M)
    (hM : 0 ≤ M) (hs : ∀ j : Fin d, |s j| ≤ ρ) (i : Fin k) :
    ∑ j, |headBlock hk K s i j| ≤ (k:ℝ) * (M*ρ) := by
  have h (j : Fin k) : |headBlock hk K s i j| ≤ M*ρ := by
    rw [headBlock, Matrix.submatrix_apply,Matrix.mul_diagonal,abs_mul]
    exact mul_le_mul (hK _ _) (hs _) (abs_nonneg _) hM
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)

lemma slope_norm (hk : k ≤ d) (hK : Bound K.val M) (hI : Bound K.inv M)
    (hM : 0 ≤ M) (i : Fin d) :
    ∑ j, |slope hk K i j| ≤ (k:ℝ) * (d * (M*M)) := by
  have h (j : Fin k) : |slope hk K i j| ≤ (d:ℝ) * (M*M) := by
    simp only [slope,start,proj,Matrix.of_apply]
    apply total_bound
    intro a
    by_cases ha : a.val < k
    · rw [if_pos ha,abs_mul]
      exact mul_le_mul (hK _ _) (hI _ _) (abs_nonneg _) hM
    · rw [if_neg ha,abs_zero]
      positivity
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)

lemma start_bound (hk : k ≤ d) (x y : Block d) :
    ‖start hk x - start hk y‖ ≤ dist x y := by
  rw [← dist_eq_norm]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (Fin.castLE hk i)

lemma output_range {y' z' : Block d} (hk : k ≤ d) (hK : CutRecovery.Lower K)
    (hy : y = b + (K.val * Matrix.diagonal s) *ᵥ z)
    (hy' : y' = b + (K.val * Matrix.diagonal s) *ᵥ z')
    (h : start hk z = start hk z')
    (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hb : Bound K.val M) (hz : ∀ j, |z j| ≤ M) (hz' : ∀ j, |z' j| ≤ M)
    (hs : ∀ j : Fin d, k ≤ j.val → |s j| ≤ ρ) :
    dist y y' ≤ 2*((d:ℝ)*(M*ρ*M)) := by
  have he : start hk y = start hk y' := by
    rw [leading hk hK hy,leading hk hK hy',h]
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2*((d:ℝ)*(M*ρ*M)))).mpr
  intro i
  have h₁ := residual_bound hk hK hy i hM hρ hb hz hs
  have h₂ := residual_bound hk hK hy' i hM hρ hb hz' hs
  rw [he] at h₁
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

end Diameter

section WordForm

/-- Information read from the word at one fixed initial reference. -/
structure Form (d : ℕ) (W : Type*) [MeasurableSpace W] where
  K : W → Frame d
  s : W → Block d
  b : W → Block d
  axes : BorelFrame K
  lengths : ∀ i, Measurable (fun w ↦ s w i)
  offsets : ∀ i, Measurable (fun w ↦ b w i)

namespace Form

variable {k d : ℕ} {W Y : Type*} [MeasurableSpace W] [MeasurableSpace Y]
    {u : Y → Block d} (D : Form d W)

lemma slope_m (hk : k ≤ d) (i : Fin d) (l : Fin k) :
    Measurable (fun w ↦ slope hk (D.K w) i l) := by
  simp only [slope,start,proj,Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro a _
  by_cases h : a.val < k
  · simp only [h,if_true]
    exact (D.axes i a).mul (D.axes.inverse a (Fin.castLE hk l))
  · simp only [h,if_false]
    exact measurable_const

lemma intercept_m (hk : k ≤ d) (i : Fin d) :
    Measurable (fun w ↦ intercept hk (D.K w) (D.b w) i) := by
  refine (D.offsets i).sub ?_
  unfold dotProduct
  exact Finset.measurable_fun_sum _ (fun l _ ↦ (D.slope_m hk i l).mul
    (D.offsets (Fin.castLE hk l)))

lemma leading_m (hk : k ≤ d) (i j : Fin k) :
    Measurable (fun w ↦ headBlock hk (D.K w) (D.s w) i j) := by
  simp only [headBlock,Matrix.submatrix_apply,Matrix.mul_diagonal]
  exact (D.axes _ _).mul (D.lengths _)

def legal (hk : k ≤ d) (i : Fin d) (q : Rates k) (η : ℝ) (n : ℕ) : Set W :=
  {w | (q.scales η n).det ≤ |(headBlock hk (D.K w) (D.s w)).det| ∧
    (∀ l, ∑ j, |headBlock hk (D.K w) (D.s w) l j| ≤ exp ((-q.c+η)*n)) ∧
    2 * (∑ j, |slope hk (D.K w) i j|) ≤ exp (η*n)}

lemma legal_m (hk : k ≤ d) (i : Fin d) (q : Rates k) (η : ℝ) (n : ℕ) :
    MeasurableSet (D.legal hk i q η n) := by
  have hm : Measurable (fun x : ℝ ↦ |x|) := continuous_abs.measurable
  simp only [legal,setOf_and,setOf_forall]
  refine (measurableSet_le measurable_const
    (hm.comp (measurable_det (D.leading_m hk)))).inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun l ↦ measurableSet_le
      (Finset.measurable_fun_sum _ (fun j _ ↦ hm.comp (D.leading_m hk l j))) measurable_const
  · exact measurableSet_le (measurable_const.mul
      (Finset.measurable_fun_sum _ (fun j _ ↦ hm.comp (D.slope_m hk i j)))) measurable_const

def row (hu : Measurable u) (hk : k ≤ d) (i : Fin d) (q : Rates k) (η : ℝ) (n : ℕ) :
    Fibres.Row k Y W where
  head := fun y ↦ start hk (u y)
  target := fun y ↦ u y i
  linear := fun w ↦ headBlock hk (D.K w) (D.s w)
  offset := fun w ↦ start hk (D.b w)
  slope := fun w ↦ slope hk (D.K w) i
  intercept := fun w ↦ intercept hk (D.K w) (D.b w) i
  head_m := measurable_pi_lambda _ fun j ↦ (measurable_pi_apply (Fin.castLE hk j)).comp hu
  target_m := (measurable_pi_apply _).comp hu
  slope_m := D.slope_m hk i
  intercept_m := D.intercept_m hk i
  valid := D.legal hk i q η n
  valid_m := D.legal_m hk i q η n

lemma row_regular (hu : Measurable u) (hk : k ≤ d) (i : Fin d)
    (q : Rates k) (η : ℝ) (n : ℕ) :
    (D.row hu hk i q η n).Regular u q η n :=
  ⟨fun x y ↦ start_bound hk (u x) (u y),fun _ hw ↦ hw⟩

end Form

end WordForm

end Triangles
end
