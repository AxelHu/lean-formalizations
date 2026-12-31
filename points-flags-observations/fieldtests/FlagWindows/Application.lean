import FlagWindows.Across

/-! # All marks and the actual diagonal products -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagWindows
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section WithMarks

variable {d : ℕ} {e : Block d}
    {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ξ : (ℕ → A) → Ξ} {R S : Ξ × A → Ξ}
    {M : Type*} [MeasurableSpace M] {m : A → M}
    {F : Ξ × (ℕ → A) → Frame d} {L : Form d (Ξ × A)}

variable [Nonempty A] [StandardBorelSpace A] [Nonempty Ξ] [StandardBorelSpace Ξ]
    [StandardBorelSpace M]

variable {β ρ D : ℝ}

variable {W : Type*} [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W]
    {N : ℕ → ℕ} {r : ℕ} {U : Schedule d (Ξ × (ℕ → A)) W N}

theorem marked_transfer (a : Past.Code p ν ξ R) (hS : Measurable S)
    (hi : ∀ᵐ y ∂ν.prod p, S (R y,y.2) = y.1)
    (hm : Measurable m) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂ν.prod (iid p), Join (F x) (L.K (now x)) (F (walk R x)) (L.s (now x)))
    (he : StrictMono e)
    (hr : Drift (ν.prod (iid p)) L Prod.fst letter e)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ)
    (P : Lists (marked m) letter (walk R) U β) (hN : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^r) :
    ∀ᵐ x ∂ν.prod (iid p), Stable F (walk R) x (actual L a.measurable x) D ρ β →
      Transfers P (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x F
        (actual L a.measurable x) D := by
  let B := markedChart a.measurable hm hS (a.backward hi)
  let D := B.record a.measurable a.stationary
  have hh : ∀ᵐ x ∂ν.prod (iid p), link (markedForm M L) F (marked m) letter (walk R) x := h
  have hg : Drift (ν.prod (iid p)) (markedForm M L) (marked m) letter e := hr
  have result := transfer D a.ergodic hF hh he hg hD hβ hρ P hN
  rw [actual_widths D a.measurable (fun _ ↦ rfl), Forecasts.original_tape] at result
  exact result

end WithMarks

section Application

variable {d : ℕ} {e : Block d}
    {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ξ : (ℕ → A) → Ξ} {R S : Ξ × A → Ξ}
    {M : Type*} [MeasurableSpace M] {m : A → M}
    {F : Ξ × (ℕ → A) → Frame d} {L : Form d (Ξ × A)}

variable [Nonempty A] [StandardBorelSpace A] [Nonempty Ξ] [StandardBorelSpace Ξ]
    [StandardBorelSpace M]

variable {β ρ D : ℝ}

theorem marked_windows (a : Past.Code p ν ξ R) (hS : Measurable S)
    (hi : ∀ᵐ y ∂ν.prod p, S (R y,y.2) = y.1)
    (hm : Measurable m) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂ν.prod (iid p), Join (F x) (L.K (now x)) (F (walk R x)) (L.s (now x)))
    (he : StrictMono e)
    (hr : Drift (ν.prod (iid p)) L Prod.fst letter e)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ g : ℕ → (Ξ × (ℕ → A)) → ℝ, Tests (ν.prod (iid p)) (marked m) F letter g ∧
      ∀ᵐ x ∂ν.prod (iid p),
        Stable F (walk R) x (actual L a.measurable x) D ρ β →
        Uniform (ν.prod (iid p)) (marked m) F letter (walk R) x (actual L a.measurable x) D β g ∧
        Across (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x F
          (actual L a.measurable x) D β ∧
        Vanishes (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x F
          (actual L a.measurable x) D β := by
  let B := markedChart a.measurable hm hS (a.backward hi)
  let E := B.record a.measurable a.stationary
  have hh : ∀ᵐ x ∂ν.prod (iid p), link (markedForm M L) F (marked m) letter (walk R) x := h
  have hg : Drift (ν.prod (iid p)) (markedForm M L) (marked m) letter e := hr
  obtain ⟨g,hg',hu⟩ := one_step E a.ergodic hF hh he hg D hβ hρ
  have ha := across E a.ergodic hF hh he hg hD hβ hρ
  rw [actual_widths E a.measurable (fun _ ↦ rfl)] at hu ha
  rw [Forecasts.original_tape] at ha
  refine ⟨g,hg',?_⟩
  filter_upwards [hu,ha] with x hx hy hs
  exact ⟨hx hs,hy hs,(hy hs).absolute hF⟩

theorem from_step (a : Past.Code p ν ξ R) (hS : Measurable S)
    (hi : ∀ᵐ y ∂ν.prod p, S (R y,y.2) = y.1)
    (hm : Measurable m) (hF : BorelFrame F)
    {Z : Ξ × (ℕ → A) → Block d}
    (h : ∀ᵐ x ∂ν.prod (iid p), StepAt L R F Z x)
    (he : StrictMono e)
    (hl : ∀ i, Integrable (Triangles.cost L i) (ν.prod (iid p)))
    (hu : ∀ i, (∫ x, Triangles.cost L i x ∂ν.prod (iid p)) = -e i)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ)
    (hc : ∀ᵐ x ∂ν.prod (iid p), ∃ C : ℝ, ∀ᶠ n in atTop,
      Controls F (walk R) x (actual L a.measurable x) D ρ C n) :
    ∃ g : ℕ → (Ξ × (ℕ → A)) → ℝ, Tests (ν.prod (iid p)) (marked m) F letter g ∧
      ∀ᵐ x ∂ν.prod (iid p),
        Uniform (ν.prod (iid p)) (marked m) F letter (walk R) x (actual L a.measurable x) D β g ∧
        Across (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x F
          (actual L a.measurable x) D β ∧
        Vanishes (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x F
          (actual L a.measurable x) D β := by
  have hr : Drift (ν.prod (iid p)) L Prod.fst letter e := by
    intro i j _
    refine ⟨(hl i).sub (hl j),?_⟩
    change (∫ x, Triangles.cost L i x - Triangles.cost L j x ∂ν.prod (iid p)) = _
    rw [integral_sub (hl i) (hl j),hu,hu]
    ring
  obtain ⟨g,hg,hg'⟩ := marked_windows a hS hi hm hF
    (h.mono fun _ hx ↦ hx.link) he hr hD hβ hρ
  refine ⟨g,hg,?_⟩
  filter_upwards [hc,hg'] with x ⟨C,hC⟩ hx
  exact hx (stable hρ hβ hC)

end Application

end FlagWindows
end
