import DotLie39.SmithFaithfulSixCyclotomic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

namespace DotLie39.SmithSixInteger
open Module NumberField Matrix
open CommutingLifts.LieVertices
open DotLie39.SmithFaithfulSix
open scoped Matrix Classical
noncomputable section

variable {R : Type} [CommRing R]

theorem root_block (B : Basis (Fin 2) ℤ R) (z : R)
    (h0 : B 0 = 1) (h1 : B 1 = z) (hz : z ^ 2 - z + 1 = 0) :
    Algebra.leftMulMatrix B z = !![0,-1;1,1] := by
  have hzz : z * z = z - 1 := by rw [pow_two] at hz; linear_combination hz
  ext i j
  fin_cases j
  · rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change B.repr (z * B 0) i = _
    rw [h0, mul_one, ← h1]
    fin_cases i <;> simp
  · rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change B.repr (z * B 1) i = _
    rw [h1, hzz, ← h1, ← h0, map_sub]
    fin_cases i <;> simp

/-- Every R-linear map is read by the genuine restriction-of-scalars
matrix on the tower basis, in the original coset × coefficient order. -/
theorem integer_block_read {I W : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module R W] (B : Basis (Fin 2) ℤ R)
    (C : Basis I R W) (f : W →ₗ[R] W) :
    (f.restrictScalars ℤ).toMatrix (B.smulTower' C) (B.smulTower' C) =
      ((f.toMatrix C C).map (Algebra.leftMulMatrix B)).comp I I (Fin 2) (Fin 2) ℤ :=
  LinearMap.restrictScalars_toMatrix _ _ f

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {6} ℚ F]

theorem root_quadratic : (faithfulRoot F : 𝓞 F)^2 - (faithfulRoot F : 𝓞 F) + 1 = 0 := by
  rw [faithfulRoot_val]
  have h := (CycloQuot.integralZeta_spec 6 F).isRoot_cyclotomic (by decide : 0 < 6)
  change Polynomial.eval (CycloQuot.integralZeta 6 F)
    (Polynomial.cyclotomic 6 (𝓞 F)) = 0 at h
  rw [Polynomial.cyclotomic_six] at h
  simpa using h

theorem faithful_root_block (B : Basis (Fin 2) ℤ (𝓞 F))
    (h0 : B 0 = 1) (h1 : B 1 = CycloQuot.integralZeta 6 F) :
    Algebra.leftMulMatrix B (faithfulRoot F : 𝓞 F) = !![0,-1;1,1] :=
  root_block B _ h0 (h1.trans (faithfulRoot_val F).symm) (root_quadratic F)


theorem faithfulMove_R_entry (g : Dynkin.Sn 6) (x y : Normalized) :
    (faithfulMove (faithfulRoot F) g).toMatrix (faithfulBasis (𝓞 F))
      (faithfulBasis (𝓞 F)) y x =
    if y = g⁻¹ • x then (faithfulRoot F : 𝓞 F) ^ (normalizeExponent (x.val*g)).val
    else 0 := by
  rw [LinearMap.toMatrix_apply, faithfulMove_basis]
  simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    Units.val_pow_eq_pow_val, Finsupp.single_apply]
  by_cases h : y = g⁻¹ • x
  · simp [h]
  · simp [h]

/-- Integer entries of the original faithful move, in column convention. -/
theorem faithfulMove_integer_block (B : Basis (Fin 2) ℤ (𝓞 F))
    (h0 : B 0 = 1) (h1 : B 1 = CycloQuot.integralZeta 6 F)
    (g : Dynkin.Sn 6) (x y : Normalized) (i j : Fin 2) :
    ((faithfulMove (faithfulRoot F) g).restrictScalars ℤ).toMatrix
      (B.smulTower' (faithfulBasis (𝓞 F))) (B.smulTower' (faithfulBasis (𝓞 F)))
      (y,i) (x,j) =
    if y = g⁻¹ • x then
      ((!![0,-1;1,1] : Matrix (Fin 2) (Fin 2) ℤ) ^
        (normalizeExponent (x.val*g)).val) i j
    else 0 := by
  rw [integer_block_read]
  change Algebra.leftMulMatrix B ((faithfulMove (faithfulRoot F) g).toMatrix
    (faithfulBasis (𝓞 F)) (faithfulBasis (𝓞 F)) y x) i j = _
  rw [faithfulMove_R_entry]
  by_cases h : y = g⁻¹ • x
  · simp only [h, ite_true, map_pow, faithful_root_block F B h0 h1]
  · simp [h]


end
end DotLie39.SmithSixInteger
