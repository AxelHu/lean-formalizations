import NearbyReadings
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! A genuine neighbourhood in the full space of affine data.
Solve for each normalized eigenvector by the implicit function
theorem. At the base matrix the equation in the correction is
exactly the identity. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

def axis (i j : Fin 3) : ℝ := if i = j then 1 else 0

abbrev centerA := matrices false

theorem distinct {i j : Fin 3} (h : i ≠ j) :
    Projection.spectrum i - Projection.spectrum j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [Projection.spectrum]

theorem center_apply (x : Point) (j : Fin 3) :
    centerA x j = Projection.spectrum j * x j := by
  rw [centerA,← base_matrix]
  rfl

def equation (i : Fin 3) (q : End × Point) : Point :=
  let e := (q.1-centerA) (axis i + q.2)
  fun j => q.2 j - (e j - e i * q.2 j) * (Projection.spectrum i - Projection.spectrum j)⁻¹

theorem equation_center (i : Fin 3) (x : Point) : equation i (centerA,x) = x := by
  funext j
  simp [equation]

theorem smooth_equation (i : Fin 3) : ContDiff ℝ ∞ (equation i) := by
  unfold equation
  apply contDiff_pi.mpr
  intro j
  dsimp
  fun_prop

theorem implicit_column (i : Fin 3) : ∃ u : End → Point,
    u centerA = 0 ∧ ContinuousAt u centerA ∧
    ∀ᶠ A in 𝓝 centerA, equation i (A,u A) = 0 := by
  have f : HasStrictFDerivAt (equation i) (fderiv ℝ (equation i) (centerA,0)) (centerA,0) :=
    (smooth_equation i).hasStrictFDerivAt (by simp)
  have p : HasFDerivAt (fun x : Point => (centerA,x))
      (ContinuousLinearMap.inr ℝ End Point) 0 :=
    (hasFDerivAt_const centerA (0:Point)).prodMk (hasFDerivAt_id _)
  have r := f.hasFDerivAt.comp (0:Point) p
  rw [show equation i ∘ (fun x : Point => (centerA,x)) = id from funext (equation_center i)] at r
  have e := r.unique (hasFDerivAt_id _)
  have b : ((fderiv ℝ (equation i) (centerA,0)).comp
      (ContinuousLinearMap.inr ℝ End Point)).IsInvertible := by
    rw [e]
    exact ⟨ContinuousLinearEquiv.refl ℝ Point,rfl⟩
  refine ⟨f.implicitFunctionOfProdDomain b,?_,
    (f.hasStrictFDerivAt_implicitFunctionOfProdDomain b).continuousAt,?_⟩
  · exact (f.eventually_apply_eq_iff_implicitFunctionOfProdDomain b).self_of_nhds.mp rfl
  simpa only [equation_center] using f.eventually_apply_implicitFunctionOfProdDomain b

def corr (i : Fin 3) := (implicit_column i).choose
def vector (i : Fin 3) (A : End) := axis i + corr i A
def roots (A : End) : Point :=
  fun i => Projection.spectrum i + (A-centerA) (vector i A) i

theorem vector_center (i : Fin 3) : vector i centerA = axis i := by
  have e : corr i centerA = 0 := (implicit_column i).choose_spec.1
  rw [vector,e,add_zero]

theorem vector_cont (i : Fin 3) : ContinuousAt (vector i) centerA :=
  continuousAt_const.add (implicit_column i).choose_spec.2.1

theorem roots_cont : ContinuousAt roots centerA := by
  apply continuousAt_pi.mpr
  intro i
  exact continuousAt_const.add ((continuous_apply i).continuousAt.comp
    ((continuousAt_id.sub continuousAt_const).clm_apply (vector_cont i)))

theorem roots_center : roots centerA = Projection.spectrum := by ext i; simp [roots]

theorem eigenvectors (i : Fin 3) :
    ∀ᶠ A in 𝓝 centerA, A (vector i A) = roots A i • vector i A := by
  have e : ∀ᶠ A in 𝓝 centerA, equation i (A,corr i A) = 0 :=
    (implicit_column i).choose_spec.2.2
  filter_upwards [e] with A h
  let y := vector i A
  let w := (A-centerA) y
  ext j
  have b := congrFun h j
  change corr i A j - (w j - w i * corr i A j) *
    (Projection.spectrum i - Projection.spectrum j)⁻¹ = 0 at b
  have q : w j = A y j - Projection.spectrum j * y j := by
    rw [← center_apply]
    rfl
  change A y j = (Projection.spectrum i + w i) * y j
  by_cases ij : i = j
  · subst j
    simp only [sub_self,inv_zero,mul_zero,sub_zero] at b
    have yi : y i = 1 := by simp [y,vector,axis,b]
    rw [yi] at q ⊢
    linarith only [q]
  have yj : y j = corr i A j := by simp [y,vector,axis,ij]
  rw [← div_eq_mul_inv,sub_eq_zero,eq_div_iff (distinct ij)] at b
  rw [← yj] at b
  linarith only [b,q]

end Critical.Cantor.Near
end
