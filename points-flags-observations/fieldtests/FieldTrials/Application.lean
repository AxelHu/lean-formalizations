import FieldTrials.Passage
import FieldTrials.Gain

/-! # The original products and the marked law -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FieldTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials
open FlagWindows

section Words

variable {d : ℕ} {e : Block d}
    {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ξ : (ℕ → A) → Ξ} {R S : Ξ × A → Ξ}
    {M : Type*} [MeasurableSpace M] {m : A → M}
    {F : Ξ × (ℕ → A) → Frame d} {L : Form d (Ξ × A)}

def replay (M : Type*) [MeasurableSpace M] (L : Form d (Ξ × A)) (hR : Measurable R) :
    Plans d (Ξ × (ℕ → M)) A :=
  fun n ↦ (Triangles.product L hR n).pull (measurable_fst.fst.prodMk measurable_snd)

lemma same_form {Y : Type*} [MeasurableSpace Y] {E D : Form d Y}
    (h : ∀ x, E.K x = D.K x ∧ E.s x = D.s x ∧ E.b x = D.b x) : E = D := by
  have hk := funext fun x ↦ (h x).1
  have hs := funext fun x ↦ (h x).2.1
  have hb := funext fun x ↦ (h x).2.2
  cases E
  cases D
  congr

omit [IsProbabilityMeasure p] [IsProbabilityMeasure ν] in
lemma erase {U : (Ξ × (ℕ → M)) × A → Ξ × (ℕ → M)}
    (hU : Measurable U) (hR : Measurable R)
    (hu : ∀ y, (U y).1 = R (y.1.1,y.2)) (L : Form d (Ξ × A)) (n : ℕ) :
    Triangles.product (markedForm M L) hU n = replay M L hR n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply same_form
    intro y
    have he : ((nextPair U y).1.1,(nextPair U y).2) = nextPair R (y.1.1,y.2) :=
      Prod.ext (hu (leadingPair y)) rfl
    rw [Triangles.product,ih]
    simp only [replay,Triangles.product,Form.addTail,Form.pull,Function.comp_apply,he]
    exact ⟨rfl,rfl,rfl⟩

omit [IsProbabilityMeasure p] [IsProbabilityMeasure ν] in
lemma actual_plans (D : Record (ν.prod (iid p)) (marked m) (walk R) letter)
    (hR : Measurable R) (h : ∀ y, (D.pull y).1 = R (y.1.1,y.2)) (L : Form d (Ξ × A)) :
    plans D (markedForm M L) = replay M L hR := by
  funext n
  exact erase D.map_pull hR h L n

end Words

section Marked

variable {d : ℕ} {e : Block d}
    {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ξ : (ℕ → A) → Ξ} {R S : Ξ × A → Ξ}
    {M : Type*} [MeasurableSpace M] {m : A → M}
    {F : Ξ × (ℕ → A) → Frame d} {L : Form d (Ξ × A)}

variable [Nonempty A] [StandardBorelSpace A] [Nonempty Ξ] [StandardBorelSpace Ξ]
    [StandardBorelSpace M]

variable {β ρ D : ℝ}

variable {k : ℕ} {J : Type*} [MeasurableSpace J] [Fintype J]
    [MeasurableSingletonClass J] [Nonempty J]
    {U : Charts d (Ξ × (ℕ → A)) (Ξ × (ℕ → M)) A J}
    {C σ τ χ : ℝ} {V : Read d k}

theorem marked_passage (a : Past.Code p ν ξ R) (hS : Measurable S)
    (hi : ∀ᵐ y ∂ν.prod p, S (R y,y.2) = y.1)
    (hm : Measurable m) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂ν.prod (iid p), Join (F x) (L.K (now x)) (F (walk R x)) (L.s (now x)))
    (he : StrictMono e)
    (hr : Drift (ν.prod (iid p)) L Prod.fst letter e)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ)
    (hg : BorelChanges U (marked m) letter (walk R)) (hc : 0 ≤ C)
    (hp : ∀ᵐ x ∂ν.prod (iid p), Paired U F (marked m) letter (walk R) C x)
    (hσ : 0 < σ) (hτ : χ < τ) (hs : Suitable V β χ) :
    ∀ᵐ x ∂ν.prod (iid p), Stable F (walk R) x (actual L a.measurable x) D ρ β →
      Passage (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x U F (replay M L a.measurable)
        (marked m) letter (walk R) V (actual L a.measurable x) D ρ σ τ β := by
  let B := markedChart a.measurable hm hS (a.backward hi)
  let E := B.record a.measurable a.stationary
  have hh : ∀ᵐ x ∂ν.prod (iid p), link (markedForm M L) F (marked m) letter (walk R) x := h
  have hd : Drift (ν.prod (iid p)) (markedForm M L) (marked m) letter e := hr

  have h₀ := passage E a.ergodic hF hh he hd hD hβ hρ hg hc hp hσ hτ hs
  rw [actual_widths E a.measurable (fun _ ↦ rfl), Forecasts.original_tape,
    actual_plans E a.measurable (fun _ ↦ rfl)] at h₀
  exact h₀

theorem from_steps (a : Past.Code p ν ξ R) (hS : Measurable S)
    (hi : ∀ᵐ y ∂ν.prod p, S (R y,y.2) = y.1)
    (hm : Measurable m) (hF : BorelFrame F)
    {Z : Ξ × (ℕ → A) → Block d}
    (h : ∀ᵐ x ∂ν.prod (iid p), StepAt L R F Z x)
    (he : StrictMono e)
    (hl : ∀ i, Integrable (Triangles.cost L i) (ν.prod (iid p)))
    (hu : ∀ i, (∫ x, Triangles.cost L i x ∂ν.prod (iid p)) = -e i)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ)
    (hc' : ∀ᵐ x ∂ν.prod (iid p), ∃ C : ℝ, ∀ᶠ n in atTop,
      Controls F (walk R) x (actual L a.measurable x) D ρ C n)
    (hg : BorelChanges U (marked m) letter (walk R)) (hc : 0 ≤ C)
    (hp : ∀ᵐ x ∂ν.prod (iid p), Paired U F (marked m) letter (walk R) C x)
    (hσ : 0 < σ) (hτ : χ < τ) (hs : Suitable V β χ) :
    ∀ᵐ x ∂ν.prod (iid p),
      Passage (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x U F (replay M L a.measurable)
        (marked m) letter (walk R) V (actual L a.measurable x) D ρ σ τ β := by
  have hr : Drift (ν.prod (iid p)) L Prod.fst letter e := by
    intro i j _
    refine ⟨(hl i).sub (hl j),?_⟩
    change (∫ x, Triangles.cost L i x - Triangles.cost L j x ∂ν.prod (iid p)) = _
    rw [integral_sub (hl i) (hl j),hu,hu]
    ring
  have ht := marked_passage a hS hi hm hF
    (h.mono fun _ hx ↦ hx.link) he hr hD hβ hρ hg hc hp hσ hτ hs
  filter_upwards [ht,hc'] with x hx ⟨C,hC⟩
  exact hx (stable hρ hβ hC)

end Marked

section MarkedGains

variable {d : ℕ} {e : Block d}
    {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ξ : (ℕ → A) → Ξ} {R S : Ξ × A → Ξ}
    {M : Type*} [MeasurableSpace M] {m : A → M}
    {F : Ξ × (ℕ → A) → Frame d} {L : Form d (Ξ × A)}

variable [Nonempty A] [StandardBorelSpace A] [Nonempty Ξ] [StandardBorelSpace Ξ]
    [StandardBorelSpace M]

variable {β ρ D : ℝ}

variable {k : ℕ} {J : Type*} [MeasurableSpace J] [Fintype J]
    [MeasurableSingletonClass J] [Nonempty J]
    {U : Charts d (Ξ × (ℕ → A)) (Ξ × (ℕ → M)) A J}
    {C σ τ χ : ℝ} {V : Read d k}

variable {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    [Countable Y] [MeasurableSingletonClass Y] [Countable W] [MeasurableSingletonClass W]
    {T : Test d (Ξ × (ℕ → A)) Y W}

theorem marked_gains (a : Past.Code p ν ξ R) (hS : Measurable S)
    (hi : ∀ᵐ y ∂ν.prod p, S (R y,y.2) = y.1)
    (hm : Measurable m) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂ν.prod (iid p), Join (F x) (L.K (now x)) (F (walk R x)) (L.s (now x)))
    (hr : Drift (ν.prod (iid p)) L Prod.fst letter e)
    (hc : 0 ≤ C)
    (hp : ∀ᵐ x ∂ν.prod (iid p), Paired U F (marked m) letter (walk R) C x)
    (hd : Decodes T U F (marked m) letter (walk R)) (hβ : 0 < β) (hσ : 0 < σ) (D ρ : ℝ) :
    ∀ᵐ x ∂ν.prod (iid p), Stable F (walk R) x (actual L a.measurable x) D ρ β →
      AtPrefix (ν.prod (iid p)) (marked m) letter (walk R) U F T.Q
          (actual L a.measurable x) D β ρ σ x ∧
      Gains T U F (beliefs (ν.prod (iid p)) (marked m) Prod.snd x)
        (actual L a.measurable x) D β ρ σ x := by
  let B := markedChart a.measurable hm hS (a.backward hi)
  let E := B.record a.measurable a.stationary
  have hh : ∀ᵐ x ∂ν.prod (iid p), link (markedForm M L) F (marked m) letter (walk R) x := h
  have hg : Drift (ν.prod (iid p)) (markedForm M L) (marked m) letter e := hr
  have h₀ := at_prefix E a.ergodic hF hh hg hc hp T.Q_m hβ hσ D ρ
  have h₁ := add_step E a.ergodic hF hh hg hc hp hd hβ hσ D ρ
  rw [actual_widths E a.measurable (fun _ ↦ rfl)] at h₀ h₁
  rw [Forecasts.original_tape] at h₁
  filter_upwards [h₀,h₁] with x hx hy hs
  exact ⟨hx hs,hy hs⟩

end MarkedGains

end FieldTrials
end
