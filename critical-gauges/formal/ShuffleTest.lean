import SLPerfect
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A non-point limit law for the difference of two coupled samples
obstructs approximation by any statistic preserved by the coupling. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
namespace Critical.Shuffle

variable {X Ω E : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem nonzero_limit {f : ℕ → Ω → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (law : TendstoInDistribution f atTop id (fun _ => ν) ρ)
    (nz : ρ ≠ Measure.dirac 0) :
    ¬ (∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 0)) := by
  intro ae
  have prob := tendstoInMeasure_of_tendsto_ae (μ := ν) (f := f) (g := fun _ => 0)
    (fun n => (law.forall_aemeasurable n).aestronglyMeasurable) ae
  have lim := prob.tendstoInDistribution_of_aemeasurable law.forall_aemeasurable
    aemeasurable_const
  have eq := tendstoInDistribution_unique f law lim
  apply nz
  simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using eq

theorem bounded_over_sqrt {f : ℕ → ℝ} {b : ℝ} (h : ∀ n, |f n| ≤ b) :
    Tendsto (fun n : ℕ => f n / Real.sqrt n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => b / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => norm_nonneg _) ?_
  intro n
  simp only [sub_zero,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (h n) (Real.sqrt_nonneg _)

def contrast (x y : Ω → X) (τ : Ω → ℕ → ℕ) (F : X → ℕ → ℝ) (n : ℕ) (w : Ω) :=
  (F (x w) (τ w n) - F (y w) (τ w n)) / Real.sqrt n

theorem coupling_test {x y : Ω → X} (hx : MeasurePreserving x ν μ)
    (hy : MeasurePreserving y ν μ) {τ : Ω → ℕ → ℕ} {F B : X → ℕ → ℝ}
    (inv : ∀ᵐ w ∂ν, ∀ n, B (x w) (τ w n) = B (y w) (τ w n))
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (nz : ρ ≠ Measure.dirac 0)
    (law : TendstoInDistribution (contrast x y τ F) atTop id (fun _ => ν) ρ) :
    ¬ (∀ᵐ a ∂μ, ∃ K, ∀ i, |F a i - B a i| ≤ K) := by
  intro track
  apply nonzero_limit law nz
  filter_upwards [hx.quasiMeasurePreserving.ae track,hy.quasiMeasurePreserving.ae track,inv]
    with w h₁ h₂ h
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨C,hC⟩ := h₂
  apply bounded_over_sqrt (b := A+C)
  intro n
  have a := abs_le.mp (hA (τ w n))
  have b := abs_le.mp (hC (τ w n))
  rw [abs_le]
  constructor <;> linarith [h n]

variable {n : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup E] [Module ℝ E]

/-- Isolate precisely the external CLT input. Its use only requires a
non-point limit, not its covariance or the form of the Gaussian law. -/
theorem trace_by_exchange {x y : Ω → X} (hx : MeasurePreserving x ν μ)
    (hy : MeasurePreserving y ν μ) {τ : Ω → ℕ → ℕ}
    {s : Set (SLg n)} (dense : DenseIn entries s)
    (h : Submonoid (SLg n × SLg n))
    (diag : ∀ u ∈ s, (u,u) ∈ h)
    (swap : ∀ u ∈ s, ∀ v ∈ s, (u*v,v*u) ∈ h)
    {V : Type*} [Zero V] (L : E → V) (tr : E) (F B : E → X → ℕ → ℝ)
    (centred : ∀ z, L z = 0 → ∀ᵐ a ∂μ, ∃ K, ∀ i, |F z a i - B z a i| ≤ K)
    (inv : ∀ z, ∀ᵐ w ∂ν, ∀ j, B z (x w) (τ w j) = B z (y w) (τ w j))
    (clt : DenseIn (pair (entries (n := n))) (h : Set (SLg n × SLg n)) →
      ∀ z, (¬ ∃ t : ℝ, z = t • tr) → ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
      ρ ≠ Measure.dirac 0 ∧ TendstoInDistribution
        (contrast x y τ (F z)) atTop id (fun _ => ν) ρ) :
    ∀ z, L z = 0 → ∃ t : ℝ, z = t • tr := by
  intro z hz
  by_contra fail
  obtain ⟨ρ,inst,nz,law⟩ := clt (shuffled_SL dense h diag swap) z fail
  exact coupling_test hx hy (inv z) nz law (centred z hz)

end Critical.Shuffle
