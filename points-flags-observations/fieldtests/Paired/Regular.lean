import Paired.Symmetries

/-! # The Sylvester determinant is a regular test -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Polynomial

open Critical.Shuffle
variable {X I U V : Type*} {c : X → I → ℝ}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

def poly (c : X → I → ℝ) (f : X → V) :=
  ∀ l : V →ₗ[ℝ] ℝ, Regular c (fun x ↦ l (f x))

namespace poly
variable {f g : X → V}

lemma post (h : poly c f) (T : V →ₗ[ℝ] U) : poly c (fun x ↦ T (f x)) :=
  fun l ↦ h (l.comp T)

lemma sub (h : poly c f) (k : poly c g) : poly c (fun x ↦ f x - g x) := by
  intro l
  simpa only [neg_one_mul,sub_eq_add_neg,map_add,map_neg] using
    (h l).add ((Regular.const (-1)).mul (k l))

lemma sum_smul {J : Type*} (s : Finset J) {a : J → X → ℝ} {b : J → X → V}
    (ha : ∀ j, Regular c (a j)) (hb : ∀ j, poly c (b j)) :
    poly c (fun x ↦ ∑ j ∈ s, a j x • b j x) := by
  intro l
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Regular.sum s _ (fun j ↦ .mul (ha j) (hb j l))

lemma bilinear [FiniteDimensional ℝ U] {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {u : X → U} (hu : poly c u) (hf : poly c f) (T : U →ₗ[ℝ] V →ₗ[ℝ] Z) :
    poly c (fun x ↦ T (u x) (f x)) := by
  let e := Module.finBasis ℝ U
  have h := sum_smul Finset.univ (fun j ↦ hu (e.coord j)) (fun j ↦ hf.post (T (e j)))
  have he : (fun x ↦ ∑ j, e.coord j (u x) • T (e j) (f x)) =
      (fun x ↦ T (u x) (f x)) := by
    funext x
    conv => rhs; rw [← e.sum_repr (u x),map_sum,LinearMap.sum_apply]
    simp only [map_smul,LinearMap.smul_apply,Module.Basis.coord_apply]
  exact he ▸ h

lemma operator [FiniteDimensional ℝ U] (A : X → U →ₗ[ℝ] V)
    (ha : ∀ v, poly c (fun x ↦ A x v)) : poly c A := by
  let e := Module.finBasis ℝ U
  have he : (fun x ↦ ∑ i, (e.coord i).smulRight (A x (e i))) = A := by
    funext x
    ext v
    conv => rhs; rw [← e.sum_repr v,map_sum]
    simp [Module.Basis.coord_apply]
  rw [← he]
  intro l
  simp only [map_sum]
  apply Regular.sum
  intro j
  let J : V →ₗ[ℝ] (U →ₗ[ℝ] V) :=
    { toFun := fun y ↦ (e.coord j).smulRight y
      map_add' := by intros; ext; simp [smul_add]
      map_smul' := by
        intro r v
        ext x
        exact smul_comm _ r v }
  exact ha (e j) (l.comp J)

end poly

end Polynomial

section Determinant

open Critical.Shuffle
variable {X I U V : Type*} {c : X → I → ℝ}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

lemma poly_det {F : X → V →ₗ[ℝ] V}
    (h : ∀ v : V, poly c (fun x ↦ F x v)) :
    Regular c (fun x ↦ LinearMap.det (F x)) := by
  let e := Module.finBasis ℝ V
  simp only [← LinearMap.det_toMatrix e,Matrix.det_apply',LinearMap.toMatrix_apply]
  refine Regular.sum _ _ (fun σ ↦ .mul (.const _) ?_)
  exact Regular.prod _ _ (fun i ↦ h (e i) (e.coord (σ i)))

lemma det_surj {A : V →ₗ[ℝ] V} : LinearMap.det A ≠ 0 ↔ Function.Surjective A := by
  rw [← isUnit_iff_ne_zero,← A.isUnit_iff_isUnit_det,A.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot,LinearMap.injective_iff_surjective]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma poly_matrix {M : X → Matrix ι ι ℝ}
    (h : ∀ i j, Regular c (fun x ↦ M x i j)) : poly c M := by
  intro l
  have he (A : Matrix ι ι ℝ) : l A = ∑ i, ∑ j, A i j * l (Matrix.single i j 1) := by
    conv => lhs; rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h₀ : A i j • Matrix.single i j (1:ℝ) = Matrix.single i j (A i j) := by
      ext p q
      simp [Matrix.single_apply]
    rw [← h₀,map_smul,smul_eq_mul]
  rw [funext (fun x ↦ he (M x))]
  exact Regular.sum _ _ (fun i ↦ Regular.sum _ _ (fun j ↦ .mul (h i j) (.const _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma poly_scaled (e : Module.Basis ι ℝ E) {x : X → SLg ι} (a : ℝ)
    (h : ∀ i j, Regular c (fun z ↦ x z i j)) :
    poly c (fun z ↦ scaled e (x z) a) := by
  let T : Matrix ι ι ℝ →ₗ[ℝ] Endo E :=
    Real.exp a • (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toLin e e).toLinearMap)
  exact (poly_matrix (M := fun z ↦ (x z).val) h).post T

end Determinant

section Witness

open Critical.Shuffle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Module.Basis ι ℝ E)

def witness (a : ℝ) (x : SLg ι) :=
  LinearMap.det (sylvester (onSlopes (scaled e x a) (scaled e x⁻¹ (-a)))
    (scaled e x⁻¹ (-a)).toLinearMap)

lemma witness_spec (a : ℝ) (x : SLg ι) :
    witness e a x ≠ 0 ↔ separated (scaled e x a) (scaled e x⁻¹ (-a)) :=
  det_surj

lemma witness_regular (a : ℝ) : Regular entries (witness e a) := by
  let A (x : SLg ι) := scaled e x a
  let B (x : SLg ι) := scaled e x⁻¹ (-a)
  have hA : poly entries A :=
    poly_scaled e (x := id) a (fun i j ↦ .coord (i,j))
  have hB : poly entries B :=
    poly_scaled e (x := fun g ↦ g⁻¹) (-a) regular_inverse
  apply poly_det
  intro H
  apply poly.operator
  intro L
  have hP : poly entries (fun x ↦ onSlopes (A x) (B x) L) :=
    hB.bilinear (hA.post (LinearMap.mulLeft ℝ L)) (LinearMap.mul ℝ (Endo E))
  let evalAt : Endo E →ₗ[ℝ] E :=
    { toFun := fun g ↦ g (H L)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (hP.post H).sub (hB.post evalAt)

lemma scalar_slope (a : ℝ) (L : Endo E) :
    onSlopes (scaled e 1 a) (scaled e 1 (-a)) L = L := by
  ext y
  change scaled e 1 (-a) (L (scaled e 1 a y)) = L y
  rw [scaled_one,scaled_one,map_smul,smul_smul,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_smul]

lemma witness_nonzero {a : ℝ} (ha : a ≠ 0) : witness e a 1 ≠ 0 := by
  rw [witness_spec,inv_one]
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro H hH
  ext L
  have he : H (onSlopes (scaled e 1 a) (scaled e 1 (-a)) L) -
      scaled e 1 (-a) (H L) = 0 := DFunLike.congr_fun hH L
  rw [scalar_slope,scaled_one] at he
  have he' : (1 - Real.exp (-a)) • H L = 0 := by rwa [sub_smul,one_smul]
  have hn : 1 - Real.exp (-a) ≠ 0 := sub_ne_zero.mpr
    (Ne.symm fun h ↦ ha (neg_eq_zero.mp (Real.exp_injective (h.trans Real.exp_zero.symm))))
  exact (smul_eq_zero.mp he').resolve_left hn

end Witness

end Paired
end
