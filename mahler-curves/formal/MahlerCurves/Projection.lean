import MahlerCurves.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Projection off a specified subgroup. A positive Gram determinant
of an extension certifies independence of the whole family. -/

noncomputable section
namespace MahlerCurves
open Module Submodule
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {L K : Submodule ℤ E}

omit [FiniteDimensional ℝ E] in
theorem independent_of_sqVol {v : ι → E} (hv : 0 < sqVol v) :
    LinearIndependent ℝ v := by
  classical
  rw [sqVol_eq] at hv
  have h : IsUnit (Matrix.gram ℝ v) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hv.ne')
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he : (Matrix.gram ℝ v).mulVec c = (Matrix.gram ℝ v).mulVec 0 := by
    rw [Matrix.mulVec_zero]
    ext j
    have ho := congrArg (fun x => ⟪v j,x⟫) hc
    simpa [Matrix.mulVec,dotProduct,Matrix.gram_apply,inner_sum,
      real_inner_smul_right,mul_comm] using ho
  exact congrFun (Matrix.mulVec_injective_of_isUnit h he) i

def out (L : Submodule ℤ E) : E →ₗ[ℝ] E := (hull L)ᗮ.starProjection.toLinearMap

theorem out_zero (L : Submodule ℤ E) (x : E) :
    out L x = 0 ↔ x ∈ hull L := by
  change (hull L)ᗮ.starProjection x = 0 ↔ _
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]

theorem out_bound (L : Submodule ℤ E) (x : E) : ‖out L x‖ ≤ ‖x‖ :=
  norm_starProjection_apply_le _ _

theorem out_sub (L : Submodule ℤ E) (x : E) : x - out L x ∈ hull L := by
  change x - (hull L)ᗮ.starProjection x ∈ _
  simpa only [orthogonal_orthogonal] using
    (sub_starProjection_mem_orthogonal (K := (hull L)ᗮ) x)

theorem out_orth (L : Submodule ℤ E) {x : E} (h : x ∈ hull L) (y : E) :
    ⟪x,out L y⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal h (starProjection_apply_mem _ _)

theorem out_self {x : E} (h : x ∈ (hull L)ᗮ) : out L x = x := by
  have he := (starProjection_apply_eq_zero_iff _).mpr h
  change (hull L)ᗮ.starProjection x = _
  rw [starProjection_orthogonal]
  simp [he]

omit [FiniteDimensional ℝ F] in
theorem out_killed (f : E →ₗ[ℝ] F) (hf : ∀ x ∈ L, f x = 0) (y : E) :
    f (out L y) = f y := by
  have hin : hull L ≤ LinearMap.ker f := Submodule.span_le.mpr hf
  have he : f (y - out L y) = 0 := hin (out_sub L y)
  exact (sub_eq_zero.mp (by rw [map_sub] at he; exact he)).symm

theorem out_mem (x : E) (h : x ∈ L) : out L x = 0 :=
  (out_zero L x).mpr (subset_span h)

theorem extend_disc [DiscreteTopology L] (b : Basis ι ℤ L) (y : κ → E) :
    sqVol (Sum.elim (rows b) y) = disc L * sqVol (out L ∘ y) := by
  rw [disc_eq b]
  apply sqVol_orthogonal
  · intro j
    rw [real_rows_span]
    exact out_sub L _
  · intro i j
    exact out_orth _ (subset_span (rows_mem b i)) _

end MahlerCurves
