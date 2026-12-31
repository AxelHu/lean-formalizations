import Ranks.Derivative
import Mathlib.Probability.Kernel.CondDistrib

/-! # Conditional ranks, readings and finite queries -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Conditional

variable {d k : ℕ}
variable {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)} {μ : Measure (Col d → ℝ)}
variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {ν : Measure Ω} [IsFiniteMeasure ν] {mark : Ω → M} {Z : Ω → Col d → ℝ}

theorem given_marks (hm : AEMeasurable mark ν) (hz : AEMeasurable Z ν)
    (hμ : AnalyticNull (ν.map Z) U) (hs : MeasurableSet U)
    (h : ∀ x ∈ U, AnalyticAt ℝ H (frame x)) :
    ∀ᵐ m ∂ν.map mark, ∀ᵐ x ∂(condDistrib Z mark ν m).restrict U,
      Matches H (familyOn H U) x := by
  have he : ∀ᵐ x ∂(ν.map mark).bind (condDistrib Z mark ν),
      x ∈ U → Matches H (familyOn H U) x := by
    rw [condDistrib_comp_map hm hz]
    exact ae_matches hμ h
  filter_upwards [Measure.ae_ae_of_ae_bind (condDistrib Z mark ν).measurable.aemeasurable he]
    with m h₁
  exact (ae_restrict_iff' hs).mpr h₁

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : Lift (Col d) V} {Y : (ℕ → A) → Col d → ℝ} {label : (ℕ → A) → M}

/-- The field is fixed before conditioning. The marked distributions
may fail to satisfy any analytic zero-set criterion themselves. -/
theorem marked_product (hm : AEMeasurable label (iid p)) (hz : Measurable Y)
    (ht : F.Total ((iid p).map Y)) (hf : Fast p F Y)
    (ho : IsOpen U) (hc : IsPreconnected U) (h : ∀ x ∈ U, AnalyticAt ℝ H (frame x)) :
    ∀ᵐ m ∂(iid p).map label, ∀ᵐ x ∂(condDistrib Y label (iid p) m).restrict U,
      Matches H (familyOn H U) x :=
  given_marks hm hz.aemeasurable (fast_null hz ht hf ho hc) ho.measurableSet h

end Conditional

section Marked

variable {d k : ℕ}
variable {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)} {μ : Measure (Col d → ℝ)}
variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {ν : Measure Ω} [IsFiniteMeasure ν] {mark : Ω → M} {Z : Ω → Col d → ℝ}

theorem after_marks (hm : AEMeasurable mark ν) (hz : AEMeasurable Z ν)
    (hμ : AnalyticNull (ν.map Z) U) (hs : MeasurableSet U) (h : onChart H U) :
    ∀ᵐ m ∂ν.map mark, ∀ᵐ x ∂(condDistrib Z mark ν m).restrict U, Intrinsic H U x := by
  filter_upwards [given_marks hm hz hμ hs h] with m hx
  rw [ae_restrict_iff' hs] at hx ⊢
  filter_upwards [hx] with x he
  exact fun hu ↦ intrinsic (he hu) (h x hu).differentiableAt

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : Lift (Col d) V} {Y : (ℕ → A) → Col d → ℝ} {label : (ℕ → A) → M}

/-- A single exceptional set for each analytic observation. The
adapted basis can then depend on the point or on the marks. -/
theorem marked_frames (hm : AEMeasurable label (iid p)) (hz : Measurable Y)
    (ht : F.Total ((iid p).map Y)) (hf : Fast p F Y)
    (ho : IsOpen U) (hc : IsPreconnected U) (h : onChart H U) :
    ∀ᵐ m ∂(iid p).map label, ∀ᵐ x ∂(condDistrib Y label (iid p) m).restrict U,
      Intrinsic H U x :=
  after_marks hm hz.aemeasurable (fast_null hz ht hf ho hc) ho.measurableSet h

/-- Only finitely many spectra and bills are required. The same
menu applies to any two connected domains. -/
theorem finite_menu (hd : 2 ≤ d) {ε : ℝ} (he : 0 ≤ ε) (hb : ε < gap d / 2) :
    ∃ C : Finset (Col d) → Spectrum d,
      ∀ {k l : ℕ} {U D : Set (Col d → ℝ)}
        {f : Mat d → Fin k → ℝ} {g : Mat d → Fin l → ℝ},
      Domain U → Domain D → onChart f U → onChart g D →
      (∀ T, Accessible T → T.Nonempty → ∀ S ⊆ T, S.Nonempty →
        agrees f U g D (C T) ((C T).cost.total S) ε) →
      ∀ E, Accessible E → localRank f U E = localRank g D E := by
  obtain ⟨C,hC⟩ := SharpProbe.recover hd he hb
  refine ⟨C,?_⟩
  intro k l U D f g hu hd' hf hg hdata E hE
  obtain ⟨i,_,J,hJ,rfl⟩ := represent hE
  obtain ⟨hr,hr'⟩ := local_law hu hf
  obtain ⟨hs,hs'⟩ := local_law hd' hg
  refine hC _ _ hr hs ?_ i J hJ
  intro T hT hn S hS he'
  unfold Spectrum.prediction
  rw [hr',hs']
  exact hdata T hT hn S hS he'

end Marked

end LocalTest.Masked.Ranks
end
