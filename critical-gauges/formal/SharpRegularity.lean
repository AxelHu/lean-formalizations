import SharpLines
import SharpTransverse
import Mathlib.MeasureTheory.Function.L2Space

/-!
## Uniform diagonal estimates from projective regularity

The only moment input here is the log-pairing estimate for a *single*
independent stationary pair. The proof works with arbitrary dependencies
between the different times of each process.
-/

noncomputable section
open Filter Topology ProbabilityTheory MeasureTheory
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω V : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
  [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
  {B : ℕ → ℕ → Ω → V →L[ℝ] V} {x : ℕ → Ω → V}
  {f : ℕ → Ω → V →L[ℝ] ℝ} {H : ℕ → MeasurableSpace Ω}

omit [FiniteDimensional ℝ V] [BorelSpace V] [BorelSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] ℝ)] in
theorem Lines.pair_product (h : Lines μ H B x f) (i : ℕ) :
    μ.map (fun ω => (x i ω, f i ω)) = (μ.map (x 0)).prod (μ.map (f 0)) := by
  have ind : IndepFun (x i) (f i) μ :=
    indep_of_indep_of_le_left (h.future i) (measurable_iff_comap_le.mp (h.line i))
  have xm := (h.line i).mono (h.le i) le_rfl
  rw [(indepFun_iff_map_prod_eq_prod_map_map xm.aemeasurable
    (h.dual i).aemeasurable).mp ind, h.line_law, h.dual_law]

omit [BorelSpace (V →L[ℝ] V)] in
theorem Lines.pair_stationary (h : Lines μ H B x f) (i : ℕ) :
    IdentDistrib (pair x f i) (pair x f 0) μ μ := by
  have meas (k : ℕ) : Measurable (fun ω => (x k ω, f k ω)) :=
    ((h.line k).mono (h.le k) le_rfl).prodMk (h.dual k)
  have eq : IdentDistrib (fun ω => (x i ω, f i ω)) (fun ω => (x 0 ω, f 0 ω)) μ μ :=
    ⟨(meas i).aemeasurable, (meas 0).aemeasurable, (h.pair_product i).trans (h.pair_product 0).symm⟩
  have app : Continuous (fun p : V × (V →L[ℝ] ℝ) => |p.2 p.1|) :=
    (continuous_snd.clm_apply continuous_fst).abs
  exact eq.comp app.measurable


omit [BorelSpace (V →L[ℝ] V)] in
/-- Except on a null set the initial pair has nonzero pairing. This is
required explicitly because the real logarithm is totalized at zero. -/
theorem Lines.initial_pos (h : Lines μ H B x f)
    (unit : ∀ᵐ v ∂μ.map (x 0), ‖v‖ = 1)
    (avoid : ∀ v : V, v ≠ 0 → ∀ᵐ g ∂μ.map (f 0), g v ≠ 0) :
    ∀ᵐ ω ∂μ, 0 < pair x f 0 ω := by
  have m₀ : Measurable (fun ω => (x 0 ω, f 0 ω)) :=
    ((h.line 0).mono (h.le 0) le_rfl).prodMk (h.dual 0)
  have app : Continuous (fun p : V × (V →L[ℝ] ℝ) => p.2 p.1) :=
    continuous_snd.clm_apply continuous_fst
  have ok : ∀ᵐ p ∂(μ.map (x 0)).prod (μ.map (f 0)), p.2 p.1 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : V × (V →L[ℝ] ℝ) => p.2 p.1 ≠ 0)
      (measurableSet_eq_fun app.measurable measurable_const).compl).mpr
    filter_upwards [unit] with v hv
    exact avoid v (norm_pos_iff.mp (by rw [hv]; norm_num))
  rw [← h.pair_product 0] at ok
  exact (ae_of_ae_map m₀.aemeasurable ok).mono fun _ hv => abs_pos.mpr hv

omit [BorelSpace (V →L[ℝ] V)] in
/-- Integrate the uniform fixed-hyperplane estimate in the terminal
covector. This is where the second log moment of Péneau is used. -/
theorem Lines.log_pair (h : Lines μ H B x f) {C : ℝ}
    (reg : ∀ᵐ g ∂μ.map (f 0),
      (∫⁻ v, ENNReal.ofReal ((Real.log |g v|)^2) ∂μ.map (x 0)) ≤ ENNReal.ofReal C) :
    MemLp (fun ω => Real.log (pair x f 0 ω)) 2 μ := by
  have m₀ : Measurable (fun ω => (x 0 ω, f 0 ω)) :=
    ((h.line 0).mono (h.le 0) le_rfl).prodMk (h.dual 0)
  let a : V × (V →L[ℝ] ℝ) → ℝ := fun p => Real.log |p.2 p.1|
  have app : Continuous (fun p : V × (V →L[ℝ] ℝ) => |p.2 p.1|) :=
    (continuous_snd.clm_apply continuous_fst).abs
  have am : Measurable a := app.measurable.log
  let b := fun p => ENNReal.ofReal ((a p)^2)
  have bm : Measurable b := (am.pow_const 2).ennreal_ofReal
  haveI : IsProbabilityMeasure (μ.map (f 0)) :=
    Measure.isProbabilityMeasure_map (h.dual 0).aemeasurable
  have integr : Integrable (fun p => (a p)^2) ((μ.map (x 0)).prod (μ.map (f 0))) := by
    refine ⟨(am.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _))]
    change (∫⁻ p, b p ∂(μ.map (x 0)).prod (μ.map (f 0))) < ⊤
    rw [lintegral_prod_symm b bm.aemeasurable]
    exact lt_of_le_of_lt (lintegral_mono_ae reg) (by simp)
  rw [← h.pair_product 0] at integr
  exact (memLp_two_iff_integrable_sq (am.comp m₀).aestronglyMeasurable).mpr
    (integr.comp_aemeasurable m₀.aemeasurable)

/-- The second log moment may be supplied at one initial pair. Its law is
the product of the stationary marginal laws by Lines.pair_product. -/
theorem Lines.uniform (h : Lines μ H B x f)
    (avoid : ∀ v : V, v ≠ 0 → ∀ᵐ g ∂μ.map (f 0), g v ≠ 0)
    (nz : ∀ᵐ ω ∂μ, 0 < pair x f 0 ω)
    (moment : MemLp (fun ω => Real.log (pair x f 0 ω)) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i ≤ n, ∀ j, loss B x i j ω ≤ ε * Real.sqrt n := by
  haveI : IsProbabilityMeasure (μ.map (f 0)) :=
    Measure.isProbabilityMeasure_map (h.dual 0).aemeasurable
  obtain ⟨δ,pos,tr⟩ := transverse_exists avoid
  have all (i : ℕ) : ∀ᵐ ω ∂μ, 0 < pair x f i ω := by
    have eq := (h.pair_stationary i).measure_mem_eq (measurableSet_Iic (a := (0:ℝ)))
    rw [ae_iff] at nz ⊢
    simp only [not_lt] at nz ⊢
    exact eq.trans nz
  apply all_starts (μ := μ) (U := threshold x f δ)
    (fun i t _ => h.dual_tail pos tr all i t)
  · intro i
    exact (h.pair_stationary i).comp
      (show Measurable (fun y : ℝ => -Real.log y - Real.log (δ / 2)) by fun_prop)
  · exact (moment.neg.sub (memLp_const (Real.log (δ / 2)))).integrable_sq

end FlagRecovery.Barrier.Passage.Sharp
end
