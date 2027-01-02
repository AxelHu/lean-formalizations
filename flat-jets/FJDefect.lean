import FJRegular

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FlatJets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {U : Set E} {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A functional that records the part lost on precomposing with P. -/
def residual (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] E) :
    (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.compL ℝ E E F).flip P

omit [MeasurableSpace E] [FiniteDimensional ℝ F] in
lemma residual_apply (P : E →L[ℝ] E) (A : E →L[ℝ] F) (v : E) :
    residual F P A v = A v - A (P v) := rfl

omit [MeasurableSpace E] [FiniteDimensional ℝ F] in
lemma residual_zero (P : E →L[ℝ] E) (A : E →L[ℝ] F) :
    residual F P A = 0 ↔ ∀ v, A v = A (P v) := by
  constructor
  · intro ha v
    exact sub_eq_zero.mp (show A v - A (P v) = 0 from DFunLike.congr_fun ha v)
  · intro ha
    ext v
    exact sub_eq_zero.mpr (ha v)

variable [FiniteDimensional ℝ E] {f : E → F}

theorem RegularNull.last (h : RegularNull μ U) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (P : E →L[ℝ] E) :
    ∀ᵐ x ∂μ, x ∈ U → residual F P (fderiv ℝ f x) = 0 →
      ∀ n (v : Fin n → E), residual F P (iteratedFDeriv ℝ n (fderiv ℝ f) x v) = 0 := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hu (by simp)
  have hg : ContDiffOn ℝ ∞ (residual F P ∘ fderiv ℝ f) U :=
    (residual F P).contDiff.comp_contDiffOn hd
  filter_upwards [h.jet hu hg] with x hx
  intro hxU hzero n v
  have hj := hx hxU hzero n
  rw [(residual F P).iteratedFDeriv_comp_left (i := n) (hd.contDiffAt (hu.mem_nhds hxU))
    (by exact_mod_cast le_top)] at hj
  exact DFunLike.congr_fun hj v

/-- Only symmetry of the second derivative is needed. -/
theorem RegularNull.next (h : RegularNull μ U) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (P : E →L[ℝ] E) :
    ∀ᵐ x ∂μ, x ∈ U → residual F P (fderiv ℝ f x) = 0 →
      residual (E →L[ℝ] F) P (fderiv ℝ (fderiv ℝ f) x) = 0 := by
  filter_upwards [h.last hu hf P] with x hx
  intro hxU hz
  have hsym := (hf.contDiffAt (hu.mem_nhds hxU)).isSymmSndFDerivAt (by
    simp
    change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  rw [residual_zero]
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [hsym v w, hsym (P v) w]
  have hk := (residual_zero P _).mp (hx hxU hz 1 (fun _ => w)) v
  rw [iteratedFDeriv_one_apply] at hk
  exact hk

end FlatJets
