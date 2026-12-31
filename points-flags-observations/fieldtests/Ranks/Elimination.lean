import Ranks.Changes

/-! # Exact representative of a point or flag perturbation -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Eliminate

variable {d : ℕ} {Q R Y : Mat d}
    {a b : Fin (d+1) → ℝ} {t : ℝ}

def short (a : Fin (d+1) → ℝ) (j i : Fin (d+1)) := if i ≤ j then a i else 0

def partialSum (a b : Fin (d+1) → ℝ) (j : Fin (d+1)) :=
  ∑ l, b l * short a j l

def factor (a b : Fin (d+1) → ℝ) (t : ℝ) (j : Fin (d+1)) :=
  t * b j / (1 + t * partialSum a b j)

def reduceBy (a b : Fin (d+1) → ℝ) (t : ℝ) : Mat d :=
  Matrix.of fun i j ↦ (1 : Mat d) i j - short a j i * factor a b t j

def oneRank (a b : Fin (d+1) → ℝ) : Mat d := Matrix.of fun i j ↦ a i * b j

def moves (a b : Fin (d+1) → ℝ) (t : ℝ) (i : Col d) :=
  a (rowIndex i) * factor a b t (colIndex i)

theorem safe (a b : Fin (d+1) → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 1 + t * partialSum a b j ≠ 0 := by
  apply eventually_all.mpr
  intro j
  exact (show ContinuousAt (fun t : ℝ ↦ 1 + t * partialSum a b j) 0 by fun_prop).eventually_ne
    (by simp)

lemma times_column (a b : Fin (d+1) → ℝ) (t : ℝ) (i j : Fin (d+1)) :
    (oneRank a b * reduceBy a b t) i j =
      a i * (b j - partialSum a b j * factor a b t j) := by
  rw [Matrix.mul_apply]
  simp only [oneRank,reduceBy,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
  simp only [mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  simp [Matrix.one_apply,partialSum]

lemma exact_step (h : ∀ j, 1 + t * partialSum a b j ≠ 0) (i j : Fin (d+1)) :
    ((1 + t • oneRank a b) * reduceBy a b t) i j =
      (1 : Mat d) i j + (a i - short a j i) * factor a b t j := by
  rw [add_mul,one_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,times_column,
    smul_eq_mul]
  unfold reduceBy
  rw [Matrix.of_apply]
  have he : factor a b t j * (1 + t * partialSum a b j) = t * b j :=
    div_mul_cancel₀ _ (h j)
  linear_combination -a i * he

theorem eliminate (h : ∀ j, 1 + t * partialSum a b j ≠ 0) :
    (1 + t • oneRank a b) * reduceBy a b t = frame (moves a b t) := by
  ext i j
  rw [exact_step h]
  rcases le_or_gt i j with ht|ht
  · rw [upper _ ht]
    simp [short,ht]
  obtain ⟨x,rfl,rfl⟩ := at_position ht
  have hx := congrFun (data_frame (moves a b t)) x
  change frame _ _ _ = _ at hx
  rw [hx,Matrix.one_apply_ne (below x).ne']
  simp [short,not_le.mpr (below x),moves]

end Eliminate

section Geometry

variable {d : ℕ} {Q R Y : Mat d}
    {a b : Fin (d+1) → ℝ} {t : ℝ}

lemma block_lower (h : Y ∈ SharpProbe.cell d) : Y.BlockTriangular OrderDual.toDual :=
  fun i j hij ↦ h.2 i j hij

lemma cell_mul {X : Mat d} (h : Y ∈ SharpProbe.cell d) (g : X ∈ SharpProbe.cell d) :
    Y * X ∈ SharpProbe.cell d := by
  constructor
  · intro i
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),h.1,g.1,one_mul]
    intro j _ e
    rcases lt_or_gt_of_ne e with he|he
    · rw [g.2 j i he,mul_zero]
    rw [h.2 i j he,zero_mul]
  exact fun _ _ h₁ ↦ (block_lower h).mul (block_lower g) h₁

lemma cell_det (h : Y ∈ SharpProbe.cell d) : Y.det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (block_lower h)]
  simp [h.1]

lemma first_mul {X : Mat d} (h : ∀ j, Y 0 j = (1 : Mat d) 0 j)
    (g : ∀ j, X 0 j = (1 : Mat d) 0 j) (j : Fin (d+1)) :
    (Y * X) 0 j = (1 : Mat d) 0 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _),h,g,
    Matrix.one_apply_eq,one_mul]
  intro i _ hi
  rw [h,Matrix.one_apply_ne hi.symm,zero_mul]

/-- Multiplying on the right changes neither the point nor the
flag when the factor has this form. -/
def Represents (X Y : Mat d) : Prop :=
  Y ∈ SharpProbe.cell d ∧ ∃ P : Mat d, P.BlockTriangular id ∧
    (∀ j, P 0 j = (1 : Mat d) 0 j) ∧ IsUnit P ∧ X * P = Y

def vec (Q : Mat d) (i : Col d) (j : Fin (d+1)) := Q j (rowIndex i)
def covec (R : Mat d) (i : Col d) (j : Fin (d+1)) := R (colIndex i) j

lemma first_zero (h : Pair Q R) (i : Col d) : vec Q i 0 = 0 := by
  rw [vec,h.first,Matrix.one_apply_ne (lt_of_le_of_lt (Fin.zero_le _) (below i)).ne]

lemma corrected (h : Pair Q R) (i : Col d) (t : ℝ) :
    Q * (1 + t • direction i) * R =
      1 + t • oneRank (vec Q i) (covec R i) := by
  have he : change Q R i = oneRank (vec Q i) (covec R i) :=
    Matrix.ext fun a b ↦ component Q R i a b
  rw [mul_add,mul_one,mul_smul_comm,add_mul,h.left,smul_mul_assoc,← he]
  rfl

def route (Q R : Mat d) (i : Col d) (t : ℝ) := frame (moves (vec Q i) (covec R i) t)

theorem represents_step (hy : Y ∈ SharpProbe.cell d) (h : Pair Q R) (i : Col d) :
    ∀ᶠ t : ℝ in 𝓝 0, Represents (Y * Q * (1 + t • direction i)) (Y * route Q R i t) := by
  filter_upwards [safe (vec Q i) (covec R i)] with t ht
  let C := reduceBy (vec Q i) (covec R i) t
  have hC : C.BlockTriangular id := by
    intro a b (he : b < a)
    simp [C,reduceBy,Matrix.one_apply_ne he.ne',short,he.not_ge]
  have hC₀ (j : Fin (d+1)) : C 0 j = (1 : Mat d) 0 j := by
    simp [C,reduceBy,short,first_zero h]
  have hr : route Q R i t ∈ SharpProbe.cell d := frame_mem _
  have he : Q * (1 + t • direction i) * (R * C) = route Q R i t := by
    rw [← mul_assoc,corrected h]
    exact eliminate ht
  refine ⟨cell_mul hy hr, R * C,h.inv_up.mul hC,first_mul h.inv_first hC₀,?_,?_⟩
  · have hn := cell_det hr
    rw [← he,Matrix.det_mul] at hn
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one_right _ hn)
  rw [mul_assoc Y Q,mul_assoc Y,he]

end Geometry

section Unique

variable {d : ℕ} {Q R Y : Mat d}
    {a b : Fin (d+1) → ℝ} {t : ℝ}

lemma stabilizer_unique (hy : Y ∈ SharpProbe.cell d) (hu : Q.BlockTriangular id)
    (h : Y * Q ∈ SharpProbe.cell d) : Q = 1 := by
  have hdet : IsUnit Y := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [cell_det hy]; exact isUnit_one)
  letI := hdet.invertible
  have he := (Matrix.blockTriangular_inv_of_blockTriangular (block_lower hy)).mul (block_lower h)
  rw [← mul_assoc,Matrix.inv_mul_of_invertible,one_mul] at he
  ext i j
  rcases lt_trichotomy i j with h₁ | rfl | h₁
  · rw [Matrix.one_apply_ne h₁.ne]
    exact he h₁
  · have ha := h.1 i
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hy.1,one_mul] at ha
    · rw [ha,Matrix.one_apply_eq]
    intro b _ hb
    rcases lt_or_gt_of_ne hb with hb|hb
    · rw [show Q b i = 0 from he hb,mul_zero]
    rw [hy.2 i b hb,zero_mul]
  rw [Matrix.one_apply_ne h₁.ne']
  exact hu h₁

theorem Represents.unique {X Z : Mat d} (hx : Represents X Y) (hz : Represents X Z) :
    Y = Z := by
  obtain ⟨hy,P,hp,_,hp',rfl⟩ := hx
  obtain ⟨hz,T,ht,_,_,rfl⟩ := hz
  letI := hp'.invertible
  have h : X * P * (P⁻¹ * T) = X * T := by
    rw [← mul_assoc,Matrix.mul_inv_cancel_right_of_invertible]
  have he := stabilizer_unique hy
    ((Matrix.blockTriangular_inv_of_blockTriangular hp).mul ht) (h.symm ▸ hz)
  rw [← h,he,mul_one]

theorem same_path (hy : Y ∈ SharpProbe.cell d) (h : Pair Q R) (i : Col d)
    {γ : ℝ → Mat d}
    (hg : ∀ᶠ t : ℝ in 𝓝 0, Represents (Y * Q * (1 + t • direction i)) (γ t)) :
    γ =ᶠ[𝓝 0] fun t ↦ Y * route Q R i t := by
  filter_upwards [hg,represents_step hy h i] with t h₁ h₂
  exact h₁.unique h₂

end Unique

end LocalTest.Masked.Ranks
end
