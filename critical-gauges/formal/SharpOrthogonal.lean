import SharpOrigin
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
## Orthogonality of shifted scalar differences

Stationarity is used on the whole two-sided process. The past at time n
is the pullback of the original past, so a zero integral on past events
passes to the shifted variable.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {θ : Ω ≃ᵐ Ω} {H : Past Ω} {x y : Lp ℝ 2 μ}

def moved (h : MeasurePreserving θ μ μ) (n : ℕ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (⇑θ)^[n] (h.iterate n)

theorem moved_ae (h : MeasurePreserving θ μ μ) (n : ℕ) (x : Lp ℝ 2 μ) :
    (fun ω => moved h n x ω) =ᵐ[μ] (fun ω => x (θ^[n] ω)) :=
  Lp.coeFn_compMeasurePreserving x (h.iterate n)

variable [IsProbabilityMeasure μ]

theorem orthogonal_of_past (le : H.sets ≤ m) (hx : AEStronglyMeasurable[H.sets] x μ)
    (hy : ∀ s, MeasurableSet[H.sets] s → (∫ ω in s, y ω ∂μ) = 0) :
    ⟪x,y⟫ = 0 := by
  have iy := (Lp.memLp y).integrable (by norm_num)
  have cond : (0 : Ω → ℝ) =ᵐ[μ] μ[(fun ω => y ω) | H.sets] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq le iy
      (fun _ _ _ => (integrable_const (0:ℝ)).integrableOn) ?_ aestronglyMeasurable_zero
    intro s hs _
    simp [hy s hs]
  have mult := condExp_mul_of_aestronglyMeasurable_left hx
    ((Lp.memLp x).integrable_mul (Lp.memLp y)) iy
  rw [real_inner_comm,MeasureTheory.L2.inner_def]
  change (∫ ω, ((⇑x) * (⇑y)) ω ∂μ) = 0
  rw [← integral_condExp le]
  apply integral_eq_zero_of_ae
  filter_upwards [cond,mult] with ω hz eq
  rw [eq,Pi.mul_apply,← hz,Pi.zero_apply,mul_zero]

theorem Tick.orthogonal (z : Tick H θ x) (act : PastAction μ θ H)
    {i n : ℕ} (lt : i < n) :
    ⟪moved act.ergodic.toMeasurePreserving i x,moved act.ergodic.toMeasurePreserving n x⟫ = 0 := by
  let h := act.ergodic.toMeasurePreserving
  obtain ⟨f,mf,eq,zero⟩ := z
  have rep (k : ℕ) : f ∘ (⇑θ)^[k] =ᵐ[μ] (fun ω => moved h k x ω) :=
    ((h.iterate k).quasiMeasurePreserving.ae_eq eq).trans (moved_ae h k x).symm
  have meas (k : ℕ) : Measurable[history θ H (k+1)] (f ∘ (⇑θ)^[k]) := by
    have mk := mf.comp (comap_measurable (m := H.sets.comap θ) ((⇑θ)^[k]))
    rw [MeasurableSpace.comap_comp] at mk
    rw [history,Function.iterate_succ']
    exact mk
  apply orthogonal_of_past (H := ⟨history θ H n⟩) (act.history_le n)
  · have m' : Measurable[history θ H n] (f ∘ (⇑θ)^[i]) :=
      (meas i).mono (act.history_mono lt) le_rfl
    exact m'.aestronglyMeasurable.congr (rep i)
  · rintro _ ⟨s,hs,rfl⟩
    have mg := (h.iterate n).measurable
    have m₀ := (meas 0).mono (act.history_le 1) le_rfl
    have mg' : Measurable f := m₀
    rw [← setIntegral_congr_ae (mg (act.le s hs)) ((rep n).mono fun _ e _ => e)]
    change (∫ ω in (⇑θ)^[n] ⁻¹' s, f (θ^[n] ω) ∂μ) = 0
    rw [← setIntegral_map (act.le s hs) mg'.aestronglyMeasurable mg.aemeasurable,
      (h.iterate n).map_eq,zero s hs]

end FlagRecovery.Barrier.Passage.Sharp
end
