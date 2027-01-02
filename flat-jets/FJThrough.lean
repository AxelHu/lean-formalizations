import FJProjection

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FlatJets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {U : Set E} {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Translate P to fix the point under consideration. -/
def through (P : E →L[ℝ] E) (x y : E) := P y + (x - P x)

omit [MeasurableSpace E] in
lemma through_self (P : E →L[ℝ] E) (x : E) : through P x x = x := by
  simp [through]

omit [MeasurableSpace E] in
lemma through_contDiff (P : E →L[ℝ] E) (x : E) : ContDiff ℝ ∞ (through P x) :=
  P.contDiff.add contDiff_const

omit [MeasurableSpace E] [FiniteDimensional ℝ F] in
lemma through_derivative (hu : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (P : E →L[ℝ] E) {x : E} (hx : x ∈ U) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (f ∘ through P x) x v = iteratedFDeriv ℝ n f x (P ∘ v) := by
  let a := x - P x
  let V := (fun y => y + a) ⁻¹' U
  let g := fun y => f (y + a)
  have hv : IsOpen V := hu.preimage (continuous_id.add continuous_const)
  have hw := hv.preimage P.continuous
  have he : P x + a = x := through_self P x
  have hp : P x ∈ V := show P x + a ∈ U from he.symm ▸ hx
  have hg : ContDiffOn ℝ ∞ g V :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (mapsTo_preimage _ _)
  have hj := P.iteratedFDerivWithin_comp_right (i := n) hg hv.uniqueDiffOn hw.uniqueDiffOn
    hp (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n hw hp,
      iteratedFDerivWithin_of_isOpen n hv hp] at hj
  change iteratedFDeriv ℝ n (g ∘ P) x v = _
  rw [hj, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold g
  rw [iteratedFDeriv_comp_add_right, he]
  rfl

variable [FiniteDimensional ℝ E] {f : E → F}

def FlatAt (f : E → F) (x : E) : Prop := ∀ n, iteratedFDeriv ℝ n f x = 0

/-- A first-order factorization on the source forces a flat affine defect.
    No regularity of the measure, measurability of the locus, or idempotence
    of the linear map is assumed. -/
theorem RegularNull.flat (h : RegularNull μ U) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (P : E →L[ℝ] E) :
    ∀ᵐ x ∂μ, x ∈ U → residual F P (fderiv ℝ f x) = 0 →
      FlatAt (f - f ∘ through P x) x := by
  filter_upwards [ae_all_iff.mpr (h.projected_order hu hf P)] with x hi
  intro hx hz n
  have hd := hf.contDiffAt (hu.mem_nhds hx)
  have hg : ContDiffAt ℝ ∞ (f ∘ through P x) x :=
    (show ContDiffAt ℝ ∞ f (through P x x) by rw [through_self]; exact hd).comp x
      (through_contDiff P x).contDiffAt
  rw [iteratedFDeriv_sub_apply (contDiffAt_infty.mp hd n) (contDiffAt_infty.mp hg n)]
  apply sub_eq_zero.mpr
  apply ContinuousMultilinearMap.ext
  intro v
  rw [through_derivative hu hf P hx]
  exact hi n hx hz v

end FlatJets
