import ScalarVolume

/-! Actual normalized Euclidean word matrices. Both signs are allowed. -/
noncomputable section
open MeasureTheory Filter Topology Module
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Selected.Spectral Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ}
open Matrix
open Critical.Selected (pack Paths)

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Endo (d : ℕ) := Space d →L[ℝ] Space d
abbrev UnitsOf (d : ℕ) := {A : Endo d // Function.Injective A}
theorem rankD (d : ℕ) : finrank ℝ (Space d) = d := finrank_euclideanSpace_fin

def removeLog (A : Endo d) := Real.log |A.det| / d
def neutral (A : Endo d) : Endo d := Real.exp (-removeLog A) • A
def coordinates (A : Endo d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm A.toLinearMap

theorem coord_linear : Continuous (coordinates (d := d)) := by
  let f : Endo d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    Matrix.toEuclideanLin.symm.toLinearMap.comp
      (LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact f.continuous_of_finiteDimensional

theorem coord_det (A : Endo d) : (coordinates A).det = A.det := by
  have h := LinearMap.det_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (coordinates A)
  rw [← toEuclideanLin_eq_toLin_orthonormal,coordinates,LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem coord_mul (A B : Endo d) : coordinates (A*B) = coordinates A * coordinates B := by
  apply Matrix.toEuclideanLin.injective
  rw [coordinates,LinearEquiv.apply_symm_apply,toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,coordinates,coordinates,← toEuclideanLin_eq_toLin_orthonormal,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem coord_one : coordinates (1 : Endo d) = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [coordinates,LinearEquiv.apply_symm_apply,toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_one]
  rfl

theorem det_mul_op (A B : Endo d) : (A*B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

theorem det_identity : (1 : Endo d).det = 1 :=
  map_one (LinearMap.det : (Space d →ₗ[ℝ] Space d) →* ℝ)

theorem neutral_mul {A B : Endo d} (ha : Function.Injective A) (hb : Function.Injective B) :
    neutral (A*B) = neutral A * neutral B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [neutral,removeLog,det_mul_op,abs_mul,Real.log_mul
    (determinant_positive ha).ne' (determinant_positive hb).ne',
    add_div,neg_add,Real.exp_add,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  rw [mul_comm]

theorem neutral_det (hd : 0 < d) (A : Endo d) (hp : 0 < A.det) :
    (coordinates (neutral A)).det = 1 := by
  rw [coord_det]
  change LinearMap.det (Real.exp (-removeLog A) • A.toLinearMap) = 1
  rw [LinearMap.det_smul,rankD,← Real.exp_nat_mul,removeLog,abs_of_pos hp]
  have hn : (d:ℝ) ≠ 0 := by positivity
  rw [mul_neg,mul_div_cancel₀ _ hn,Real.exp_neg,Real.exp_log hp]
  exact inv_mul_cancel₀ hp.ne'

theorem neutral_logs (A : Endo d) (inj : Function.Injective A) (i : Fin d) :
    logs d (neutral A) i = logs d A i - removeLog A := by
  rw [neutral,scale_logs (rankD d) inj (Real.exp_pos _),Real.log_exp,sub_eq_add_neg]

end Critical.Returns
