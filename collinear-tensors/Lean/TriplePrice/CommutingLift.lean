module
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.PowerBasis

/-!
# Lifting a residue point without a valued field extension

Only one matrix is lifted entry by entry, namely multiplication by a generator.
All coordinates are polynomials in this single matrix. They therefore commute
even if the matrix fails to satisfy any chosen lift of the minimal polynomial.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Descent

open MvPolynomial IsLocalRing

variable {R σ : Type*} [CommRing R] [IsLocalRing R]

theorem scalar_reduction {n : Type*} [Fintype n] [DecidableEq n] :
    (algebraMap (ResidueField R) (Matrix n n (ResidueField R))).comp (residue R) =
    (residue R).mapMatrix.comp (algebraMap R (Matrix n n R)) := by
  apply RingHom.ext
  intro a
  ext i j
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.algebraMap_matrix_apply]
  split <;> simp

variable {L : Type*} [Field L] [Algebra (ResidueField R) L]

/-- Regular representation after reduction, with no chosen lift of the field. -/
theorem lift_point (b : PowerBasis (ResidueField R) L) (y : σ → L) :
    ∃ ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin b.dim) (Fin b.dim) R,
      ∀ p, (residue R).mapMatrix (ρ p) =
        (Algebra.leftMulMatrix b.basis) (aeval y (MvPolynomial.map (residue R) p)) := by
  classical
  let μ := Algebra.leftMulMatrix b.basis
  choose t ht using fun i j => residue_surjective (μ b.gen i j)
  let T := Matrix.of t
  have hT : (residue R).mapMatrix T = μ b.gen := by
    ext i j
    exact ht i j
  choose g hg using fun i => b.exists_eq_aeval' (y i)
  choose G hG using fun i => Polynomial.map_surjective (residue R) residue_surjective (g i)
  let ρ := (Polynomial.aeval T).comp (aeval G)
  refine ⟨ρ, ?_⟩
  suffices h : (residue R).mapMatrix.comp ρ.toRingHom =
      (μ.comp (aeval y)).toRingHom.comp (MvPolynomial.map (residue R)) from
    fun p => DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, MvPolynomial.map_C, aeval_C, AlgHom.commutes, ρ]
    exact DFunLike.congr_fun scalar_reduction.symm a
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, MvPolynomial.map_X, aeval_X, ρ]
    rw [Polynomial.map_aeval_eq_aeval_map scalar_reduction, hG, hT, hg i,
      Polynomial.aeval_algHom, AlgHom.comp_apply]

/-- Non-vanishing after evaluating the reduction gives a unit determinant. -/
theorem lift_det_units (b : PowerBasis (ResidueField R) L) (y : σ → L) :
    ∃ ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin b.dim) (Fin b.dim) R,
      ∀ p, aeval y (MvPolynomial.map (residue R) p) ≠ 0 → IsUnit (ρ p).det := by
  obtain ⟨ρ, hρ⟩ := lift_point b y
  refine ⟨ρ, fun p h => ?_⟩
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, hρ]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    ((isUnit_iff_ne_zero.mpr h).map (Algebra.leftMulMatrix b.basis))).ne_zero

end TriplePrice.Descent
