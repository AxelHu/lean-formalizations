import Ranks.Prices
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Triangular substitutions preserve the relevant spans -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Triangle

variable {d : ℕ} {Q R X : Mat d}
    {W : Type} [AddCommGroup W] [Module ℝ W]
    {T : Finset (Col d)}

structure Pair (Q R : Mat d) : Prop where
  up : Q.BlockTriangular id
  inv_up : R.BlockTriangular id
  first : ∀ j, Q 0 j = (1 : Mat d) 0 j
  inv_first : ∀ j, R 0 j = (1 : Mat d) 0 j
  left : Q * R = 1
  right : R * Q = 1

lemma Pair.symm (h : Pair Q R) : Pair R Q :=
  ⟨h.inv_up,h.up,h.inv_first,h.first,h.right,h.left⟩

def change (Q R : Mat d) (i : Col d) := Q * direction i * R

lemma component (Q R : Mat d) (i : Col d) (h j : Fin (d+1)) :
    change Q R i h j = Q h (rowIndex i) * R (colIndex i) j := by
  unfold change direction
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (colIndex i) (Finset.mem_univ _)]
  · simp
  intro b _ hn
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hn _,zero_mul]

theorem support (h : Pair Q R) (ht : Accessible T) {i j : Col d}
    (hi : i ∈ T) (he : data (change Q R i) j ≠ 0) : j ∈ T := by
  change change Q R i (rowIndex j) (colIndex j) ≠ 0 at he
  rw [component] at he
  have ha : rowIndex j ≤ rowIndex i := le_of_not_gt fun h₀ ↦
    left_ne_zero_of_mul he (h.up h₀)
  have hb : colIndex i ≤ colIndex j := le_of_not_gt fun h₀ ↦
    right_ne_zero_of_mul he (h.inv_up h₀)
  rcases i with i | i <;> rcases j with j | j
  · exact ht.point (Fin.succ_le_succ_iff.mp ha) hi
  · have hn := right_ne_zero_of_mul he
    change R 0 (lo j).succ ≠ 0 at hn
    rw [h.inv_first] at hn
    exact (hn (Matrix.one_apply_ne (Fin.succ_ne_zero _).symm)).elim
  · exact ((Fin.succ_pos (lo i)).not_ge hb).elim
  · exact ht.flag (Fin.succ_le_succ_iff.mp hb) (Fin.succ_le_succ_iff.mp ha) hi

lemma data_lower (x : Col d → ℝ) : data (lower d x) = x := by
  funext i
  have hx := congrFun (data_frame x) i
  unfold data frame at hx
  rw [map_add] at hx
  have ht : readEntry i (1 : Mat d) = 0 := Matrix.one_apply_ne (below i).ne'
  rwa [ht,zero_add] at hx

theorem residual (X : Mat d) : (X - lower d (data X)).BlockTriangular id := by
  intro i j h
  obtain ⟨x,rfl,rfl⟩ := at_position h
  rw [Matrix.sub_apply]
  exact sub_eq_zero.mpr (congrFun (data_lower (data X)) x).symm

lemma data_zero (h : X.BlockTriangular id) (i : Col d) : data X i = 0 := h (below i)

lemma bypass (h : Pair Q R) (X : Mat d) :
    data (Q * lower d (data X) * R) = data (Q * X * R) := by
  have h₁ := (h.up.mul (residual X)).mul h.inv_up
  rw [mul_sub,sub_mul] at h₁
  funext i
  have ht := data_zero h₁ i
  rw [data,map_sub] at ht
  exact (sub_eq_zero.mp ht).symm

end Triangle

section Mix

variable {d : ℕ} {Q R X : Mat d}
    {W : Type} [AddCommGroup W] [Module ℝ W]
    {T : Finset (Col d)}

def extend (w : Col d → W) : Mat d →ₗ[ℝ] W where
  toFun X := ∑ j : Col d, data X j • w j
  map_add' X Y := by simp only [data,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [data,map_smul,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

def mix (Q R : Mat d) (w : Col d → W) (i : Col d) := extend w (change Q R i)

lemma extend_basis (w : Col d → W) (i : Col d) : extend w (direction i) = w i := by
  change (∑ j : Col d, data (direction i) j • w j) = w i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [data,evaluate]
  intro j _ hn
  simp [data,evaluate,hn.symm]

lemma mixing (w : Col d → W) (h : Pair Q R) (X : Mat d) :
    extend (mix Q R w) X = extend w (Q * X * R) := by
  have he : extend w (Q * lower d (data X) * R) = extend w (Q * X * R) := by
    change (∑ j : Col d, data (Q * lower d (data X) * R) j • w j) =
      ∑ j : Col d, data (Q * X * R) j • w j
    rw [bypass h X]
  rw [← he]
  change (∑ j : Col d, data X j • extend w (Q * direction j * R)) =
    extend w (Q * (∑ i : Col d, data X i • direction i) * R)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_smul, map_sum]

theorem mix_twice (w : Col d → W) (h : Pair Q R) : mix R Q (mix Q R w) = w := by
  funext i
  rw [mix,mixing w h,change,← mul_assoc,← mul_assoc,h.left,one_mul,mul_assoc,h.left,
    mul_one,extend_basis]

theorem mix_le (w : Col d → W) (h : Pair Q R) (ht : Accessible T) :
    Columns.space (mix Q R w) T ≤ Columns.space w T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change (∑ j : Col d, data (change Q R i) j • w j) ∈ Columns.space w T
  apply Submodule.sum_mem
  intro j _
  by_cases he : data (change Q R i) j = 0
  · rw [he,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_image_of_mem _ (support h ht hi he))

theorem mix_space (w : Col d → W) (h : Pair Q R) (ht : Accessible T) :
    Columns.space (mix Q R w) T = Columns.space w T := by
  have h₁ := mix_le (mix Q R w) h.symm ht
  rw [mix_twice w h] at h₁
  exact le_antisymm (mix_le w h ht) h₁

theorem mix_rank [FiniteDimensional ℝ W] (w : Col d → W) (h : Pair Q R) (ht : Accessible T) :
    Columns.rk (mix Q R w) T = Columns.rk w T := by
  rw [Columns.rk,Columns.rk,mix_space w h ht]

theorem mix_value [FiniteDimensional ℝ W] (w : Col d → W) (h : Pair Q R)
    (s : Spectrum d) (z : Allowance) :
    value s.cost (Strong (mix Q R w)) z = value s.cost (Strong w) z :=
  column_value s z (fun _ ht ↦ mix_rank w h ht)

end Mix

end LocalTest.Masked.Ranks
end
