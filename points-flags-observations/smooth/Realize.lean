import MeasurableDepth

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace PairTest
open Schedule

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
  {η : Measure X} {μ : Measure Ω} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
  {γ b d r : ℝ} {l u : X → ℝ} (P : PairTest Ω X)

def Achieved (η : Measure X) (l u : X → ℝ) (w : Ω) (x : X) : Prop :=
  liminf (fun m => -Real.log (P.mass η m w x) / m) atTop = l x ∧
  limsup (fun m => -Real.log (P.mass η m w x) / m) atTop = u x

theorem measurable_achieved (hl : Measurable l) (hu : Measurable u) :
    MeasurableSet {z : X × Ω | P.Achieved η l u z.2 z.1} := by
  have hm (m : ℕ) : Measurable (fun z : X × Ω => -Real.log (P.mass η m z.2 z.1) / m) :=
    ((P.measurable_mass η m).comp measurable_swap).log.neg.div measurable_const
  exact (measurableSet_eq_fun (Measurable.liminf hm) (hl.comp measurable_fst)).inter
    (measurableSet_eq_fun (Measurable.limsup hm) (hu.comp measurable_fst))

/-- Sufficient conditions expressed by covers, input mass decay and the
probability of a collision for two inputs in different subcubes.  In
particular neither the expected sampled mass nor its a.e. decay rate
is an input to this theorem. -/
theorem realize (hg : 1 ≤ γ) (hbd : b < d) (hbr : b < r)
    (hl : Measurable l) (hu : Measurable u)
    (htri : ∀ᵐ x ∂η, b ≤ l x ∧ l x ≤ u x ∧ u x ≤ b + (d-b)/γ ∧ u x ≤ r)
    {f g : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n)) (hh : ∀ n, Measurable (g n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => f n x) atTop (𝓝 ((l x-b)/(d-b))))
    (ht' : ∀ᵐ x ∂η, Tendsto (fun n => g n x) atTop (𝓝 ((u x-b)/(d-b))))
    (C : Ω → ℕ → FiniteCover X)
    (hc : ∀ w, ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂η, ∀ᶠ m in atTop,
      (C w m).Covers x (P.ball m w x)
        (Real.exp (-(randomPath hg f g x).target d b m - ε*m)))
    (hs : ∀ᵐ x ∂η, ∃ S : CommonCubes η d, P.Spreads (randomPath hg f g x) μ b (r-b) x S) :
    ∀ᵐ w ∂μ, ∀ᵐ x ∂η, P.Achieved η l u w x := by
  have hb := cover_lower_swapped (μ := μ) (B := P.ball)
    (p := fun m x => (randomPath hg f g x).target d b m) C
    (target_measurable d b (path_measurable hg hf hh)) (P.measurable_mass η) hc
  apply ae_reverse (P.measurable_achieved hl hu)
  filter_upwards [htri,ht,ht',hb,hs] with x hx h₁ h₂ h₃ h₄
  obtain ⟨hbl,hlu,hup,hr⟩ := hx
  obtain ⟨S,hS⟩ := h₄
  exact coded_pair (mass := fun m w => P.mass η m w x)
    (f := fun n => f n x) (g := fun n => g n x) hg hbd hbr hbl hlu hup hr h₁ h₂
    (fun n => P.measurable_at η n x) (fun n => P.integrable_at η μ n x)
    (fun _ _ => measureReal_nonneg)
    (fun _ he he' => P.pair_estimate _ (sub_nonneg.mpr hbr.le) hS he he') h₃

end PairTest
end FlagRecovery.Smooth
