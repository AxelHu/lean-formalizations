import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.FunProp

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FlatJets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {U : Set E} {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The graph test only asks about scalar functions at their regular
    zeros. The open domain need not have full measure. -/
def RegularNull (μ : Measure E) (U : Set E) : Prop :=
  ∀ f : E → ℝ, ContDiffOn ℝ ∞ f U →
    ∀ᵐ x ∂μ, x ∈ U → f x = 0 → fderiv ℝ f x = 0

theorem RegularNull.vector (h : RegularNull μ U) (hu : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ᵐ x ∂μ, x ∈ U → f x = 0 → fderiv ℝ f x = 0 := by
  let b := Module.finBasis ℝ F
  let g (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (b.coord i)
  have hc (i) : ContDiffOn ℝ ∞ (g i ∘ f) U :=
    ((g i).contDiff.comp_contDiffOn hf)
  filter_upwards [ae_all_iff.mpr fun i => h _ (hc i)] with x hx
  intro hxU hzero
  have hd := (hf.contDiffAt (hu.mem_nhds hxU)).differentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  apply b.ext_elem
  intro i
  have hh := hx i hxU (by simp [hzero])
  rw [((g i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv] at hh
  have hz := DFunLike.congr_fun hh v
  change g i (fderiv ℝ f x v) = 0 at hz
  change g i (fderiv ℝ f x v) = g i 0
  rw [hz, map_zero]

variable [FiniteDimensional ℝ E]

theorem RegularNull.jet_order (h : RegularNull μ U) (hu : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∀ᵐ x ∂μ, x ∈ U → f x = 0 → iteratedFDeriv ℝ n f x = 0 := by
  induction n generalizing F with
  | zero =>
    filter_upwards with x
    intro _ hx
    apply ContinuousMultilinearMap.ext
    intro v
    simpa only [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.zero_apply] using hx
  | succ n ih =>
    have hg : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hu (by simp)
    filter_upwards [h.vector hu hf, ih hg] with x hx hi
    intro hxU hz
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_succ_apply_right, hi hxU (hx hxU hz)]
    simp

theorem RegularNull.jet (h : RegularNull μ U) (hu : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ᵐ x ∂μ, x ∈ U → f x = 0 → ∀ n, iteratedFDeriv ℝ n f x = 0 := by
  filter_upwards [ae_all_iff.mpr (h.jet_order hu hf)] with x hx
  exact fun hxU hz n => hx n hxU hz

end FlatJets
