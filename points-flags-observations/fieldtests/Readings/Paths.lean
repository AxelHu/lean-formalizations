import Readings.Conditioning
import Readings.Restrictions

/-! # Conditional images from sample estimates in moving coordinates -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section MarkedLocal

variable {d k : ℕ} {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)}
    {μ : Measure (Col d → ℝ)}

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq M]
    {ν : Measure Ω} [IsFiniteMeasure ν] {mark : Ω → M} {Z : Ω → Col d → ℝ}
    {s : Spectrum d} {z : Allowance} {c : ℝ}

/-- The local estimates may use a different adapted basis at every
sample. They are stated for the changes of actual paths. -/
def Fits (ρ : Measure Ω) (Z : Ω → Col d → ℝ) (H : Mat d → Fin k → ℝ)
    (P : ℕ → Patch (Z ⁻¹' U)) (s : Spectrum d) (z : Allowance) (c : ℝ) (x : Ω) : Prop :=
  ∃ Q R γ, Pair Q R ∧ Paths (frame (Z x)) Q γ ∧
    LocalScore ρ (Z ⁻¹' U) (observed H ∘ Z) P c (value s.cost (Strong (changes H γ)) z) x

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Fits.read (ρ : Measure Ω) {P : ℕ → Patch (Z ⁻¹' U)} {x : Ω}
    (h : Fits ρ Z H P s z c x) (hi : Intrinsic H U (Z x)) :
    LocalScore ρ (Z ⁻¹' U) (observed H ∘ Z) P c (reading H U s z) x := by
  obtain ⟨Q,R,γ,hp,hg,h'⟩ := h
  rwa [reading,hi.read Q R hp γ hg]

/-- The predicted rate is assumed only on the grid samples of the
unrestricted law. The conclusion refers to every sufficiently small
ball in the image of the restricted conditional law. -/
theorem marked (hm : Measurable mark) (hz : Measurable Z)
    (hn : AnalyticNull (ν.map Z) U) (hU : MeasurableSet U) (h : onChart H U)
    (hc : 0 < c) (P : ℕ → Patch (Z ⁻¹' U))
    (hs : ∀ᵐ x ∂ν, Z x ∈ U → Fits (source ν mark (mark x)) Z H P s z c x) :
    ∀ᵐ m ∂ν.map mark, ExactDim (result (condDistrib Z mark ν m) U H) (reading H U s z) := by
  have hi : ∀ᵐ x ∂ν, Z x ∈ U → Intrinsic H U (Z x) :=
    ae_of_ae_map hz.aemeasurable (intrinsic_ae hn h)
  filter_upwards [lift_ae hm hi,lift_ae hm hs,law hm hz,same_mark (ν := ν) hm]
    with m hm₁ hm₂ h₁ h₂
  rw [h₁,result_source _ hU h hz]
  apply local_image P hc (hz hU) (visible_source hU h hz)
  rw [ae_restrict_iff' (hz hU)]
  filter_upwards [hm₁,hm₂,h₂] with x hx he he'
  intro hh
  have hv := he hh
  rw [he'] at hv
  exact hv.read _ (hx hh)

end MarkedLocal

section Answers

variable {d k : ℕ} {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)}
    {μ : Measure (Col d → ℝ)}

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq M]
    {ν : Measure Ω} [IsFiniteMeasure ν] {mark : Ω → M} {Z : Ω → Col d → ℝ}
    {s : Spectrum d} {z : Allowance} {c : ℝ}

/-- The statement is required only for almost every mark with nonzero
mass in the domain. The exceptional set may depend on the observation. -/
def Returned (ν : Measure Ω) [IsFiniteMeasure ν] (mark : Ω → M)
    (Z : Ω → Col d → ℝ) (U : Set (Col d → ℝ)) (H : Mat d → Fin k → ℝ) (a : ℝ) : Prop :=
  ∀ᵐ m ∂ν.map mark, condDistrib Z mark ν m U ≠ 0 →
    ExactDim (result (condDistrib Z mark ν m) U H) a

omit [MeasurableEq M] [StandardBorelSpace Ω] [Nonempty Ω] in
lemma some_mass (hm : Measurable mark) (hz : Measurable Z)
    (hU : MeasurableSet U) (hp : ν.map Z U ≠ 0)
    {A : M → Prop} (ha : ∀ᵐ m ∂ν.map mark, A m) :
    ∃ m, A m ∧ condDistrib Z mark ν m U ≠ 0 := by
  by_contra! hf
  apply hp
  have he : ∀ᵐ m ∂ν.map mark, condDistrib Z mark ν m U = 0 :=
    ha.mono fun m h ↦ hf m h
  rw [← condDistrib_comp_map hm.aemeasurable hz.aemeasurable,
    Measure.bind_apply hU (condDistrib Z mark ν).measurable.aemeasurable]
  exact (lintegral_congr_ae he).trans lintegral_zero

omit [MeasurableEq M] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Returned.unique {a b : ℝ} (ha : Returned ν mark Z U H a) (hb : Returned ν mark Z U H b)
    (hm : Measurable mark) (hz : Measurable Z) (hU : MeasurableSet U)
    (h : onChart H U) (hp : ν.map Z U ≠ 0) : a = b := by
  obtain ⟨m,⟨h₁,h₂⟩,hm'⟩ := some_mass hm hz hU hp (ha.and hb)
  exact (h₁ hm').unique (h₂ hm') (result_ne hU h hm')

/-- Numerical predictions can now be replaced by actual conditional
image measurements provided the local probability estimates hold. -/
theorem observed_iff (hm : Measurable mark) (hz : Measurable Z)
    (hn : AnalyticNull (ν.map Z) U) (hU : MeasurableSet U) (h : onChart H U)
    (hp : ν.map Z U ≠ 0) (hc : 0 < c) (P : ℕ → Patch (Z ⁻¹' U))
    (hs : ∀ᵐ x ∂ν, Z x ∈ U → Fits (source ν mark (mark x)) Z H P s z c x) (a : ℝ) :
    Returned ν mark Z U H a ↔ a = reading H U s z := by
  have ha : Returned ν mark Z U H (reading H U s z) :=
    (marked hm hz hn hU h hc P hs).mono fun _ hx _ ↦ hx
  exact ⟨fun h' ↦ h'.unique ha hm hz hU h hp,fun he ↦ he.symm ▸ ha⟩

end Answers

end Readings
end
