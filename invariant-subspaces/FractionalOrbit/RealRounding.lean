module
public import FractionalOrbit.WeightedInfinite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

theorem rational_below_close (v e : ℝ) (hv : 0 ≤ v) (he : 0 < e) :
    ∃ z : ℚ, 0 ≤ z ∧ (z : ℝ) ≤ v ∧ v-e < (z : ℝ) := by
  by_cases h : v-e < 0
  · exact ⟨0,by norm_num,by simpa using hv,by simpa using h⟩
  · obtain ⟨z,hz1,hz2⟩ := exists_rat_btwn (show v-e < v by linarith)
    exact ⟨z,Rat.cast_nonneg.mp ((le_of_not_gt h).trans hz1.le),hz2.le,hz1⟩

/-- Approximate arbitrary real nonnegative values from below by rational
values while preserving any strict finite nonnegative weighted threshold. -/
theorem rational_lower_sum {ι : Type*} [Fintype ι] (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (a : ℝ)
    (ha : a < ∑ i, w i*v i) :
    ∃ z : ι → ℚ, (∀ i, 0 ≤ z i) ∧ (∀ i, (z i : ℝ) ≤ v i) ∧
      a < ∑ i, w i*(z i : ℝ) := by
  classical
  let Y := ∑ i, w i*v i
  let W := ∑ i, w i
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  let e := (Y-a)/(W+1)
  have hWp : 0 < W+1 := by linarith
  have he : 0 < e := div_pos (sub_pos.mpr ha) hWp
  choose z hz hzb hzc using fun i => rational_below_close (v i) e (hv i) he
  refine ⟨z,hz,hzb,?_⟩
  have hsum : Y - (∑ i, w i*(z i : ℝ)) =
      ∑ i, w i*(v i-(z i : ℝ)) := by
    unfold Y
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hle : (∑ i, w i*(v i-(z i : ℝ))) ≤ W*e := by
    unfold W
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by linarith [hzc i]) (hw i)
  have heq : e*(W+1)=Y-a := by dsimp [e]; field_simp
  have hlt : W*e < Y-a := by nlinarith only [heq,he]
  linarith only [hsum,hle,hlt]

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- The full real weighted relaxation has the same gap, with no appeal to
a rational optimum or a real LP compactness oracle. Two lower rational
approximations preserve a strict putative counterexample. -/
theorem fractional_direct_sum_rounding_real (U : ι → Submodule K V)
    [∀ i, FiniteDimensional K (U i)] (r : ℕ)
    (hr : 0 < r) (hrU : ∀ i, finrank K (U i) = r)
    (c x : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ A : Submodule K V, FiniteDimensional K A →
      (∑ i, x i*(profile U A i : ℝ)) ≤ (finrank K A : ℝ)) :
    ∃ J : Finset ι, DirectRank U r J ∧
      ∑ i, c i*x i ≤ (r-1+1/(r : ℝ)) * ∑ i ∈ J, c i := by
  classical
  have hα : 0 ≤ (roundFactor r : ℝ) := Rat.cast_nonneg.mpr (roundFactor_nonneg hr)
  have hαeq : (roundFactor r : ℝ) = ((r : ℝ)-1+1/(r : ℝ)) := by
    push_cast [roundFactor]
    rfl
  rw [← hαeq]
  by_contra! hn
  let C : Finset (Finset ι) := Finset.univ.filter (DirectRank U r)
  let f := fun J : Finset ι => (roundFactor r : ℝ)*∑ i ∈ J, c i
  have hC : C.Nonempty := ⟨∅,by simp [C,DirectRank]⟩
  let Q := C.image f
  have hQ : Q.Nonempty := hC.image _
  let M := Q.max' hQ
  obtain ⟨J0,hJ0,hM⟩ := Finset.mem_image.mp (Finset.max'_mem Q hQ)
  change f J0 = M at hM
  have hMlt : M < ∑ i, c i*x i := by
    rw [← hM]
    exact hn J0 (Finset.mem_filter.mp hJ0).2
  obtain ⟨y,hy,hyx,hyM⟩ := rational_lower_sum c x hc hx M hMlt
  have hyR (i : ι) : 0 ≤ (y i : ℝ) := Rat.cast_nonneg.mpr (hy i)
  have hyM' : M < ∑ i, (y i : ℝ)*c i := by simpa [mul_comm] using hyM
  obtain ⟨z,hz,hzc,hzM⟩ :=
    rational_lower_sum (fun i => (y i : ℝ)) c hyR hc M hyM'
  have hfY (A : Submodule K V) (hfin : FiniteDimensional K A) :
      rowValue y (profile U A) ≤ (finrank K A : ℚ) := by
    have hle : (∑ i, (y i : ℝ)*(profile U A i : ℝ)) ≤
        ∑ i, x i*(profile U A i : ℝ) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hyx i) (by positivity))
    have hh := hle.trans (hf A hfin)
    unfold rowValue
    exact_mod_cast hh
  obtain ⟨J,hJ,hobj⟩ := fractional_direct_sum_rounding U r hr hrU z y hz hy hfY
  have hobjR : (∑ i, (z i : ℝ)*(y i : ℝ)) ≤
      (roundFactor r : ℝ)*∑ i ∈ J, (z i : ℝ) := by exact_mod_cast hobj
  have hJmem : J ∈ C := by simp [C,hJ]
  have hJle : f J ≤ M := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨J,hJmem,rfl⟩)
  have hzcJ : (∑ i ∈ J, (z i : ℝ)) ≤ ∑ i ∈ J, c i :=
    Finset.sum_le_sum (fun i _ => hzc i)
  have hle := hobjR.trans ((mul_le_mul_of_nonneg_left hzcJ hα).trans hJle)
  exact (not_le_of_gt (show M < ∑ i, (z i : ℝ)*(y i : ℝ) by simpa [mul_comm] using hzM)) hle

end DotExplore.Packing

end
