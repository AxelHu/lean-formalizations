import MeshCounts.Comparison

/-! # One conversion at the start of a short block -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Side

variable {Ω U V W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ : Measure Ω}
    {B : Set Ω} {x : Ω} {t c : ℝ}
variable [MeasurableSpace Y] [StandardBorelSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y}
variable {L : Type*} {D : Ω → L}

omit [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    [MeasurableSpace Y] [StandardBorelSpace Y] [StandardBorelSpace Ω] in
/-- A list for D given R extends to one for (D,S) given (Q,R).
The rule giving S only has to work on the retained subset. -/
theorem side (h : On B v R D c) (Q : Ω → U) (S : Ω → W)
    (hs : ∀ x ∈ B, ∀ y ∈ B, v x = v y → Q x = Q y → R x = R y → D x = D y → S x = S y) :
    On B v (pair Q R) (pair D S) c := by
  rintro y ⟨q,r⟩
  obtain ⟨s,hc,hl⟩ := h y r
  let A (w : L) (x : Ω) := x ∈ B ∧ v x = y ∧ Q x = q ∧ R x = r ∧ D x = w
  let read (w : L) := if h : ∃ x, A w x then h.choose else Classical.arbitrary Ω
  let f (w : L) := (w,S (read w))
  refine ⟨s.image f,(Nat.cast_le.mpr Finset.card_image_le).trans hc,?_⟩
  rintro x ⟨hx,hB⟩ he
  obtain ⟨hq,hr⟩ := Prod.mk.inj he
  have hex : ∃ z, A (D x) z := ⟨x,hB,hx,hq,hr,rfl⟩
  have hh : A (D x) (read (D x)) := by
    unfold read
    rw [dif_pos hex]
    exact hex.choose_spec
  obtain ⟨hz,hy,hq',hr',hd⟩ := hh
  refine Finset.mem_image.mpr ⟨D x,hl x ⟨hx,hB⟩ hr,Prod.ext rfl ?_⟩
  exact hs _ hz _ hB (hy.trans (Eq.symm hx)) (hq'.trans hq.symm) (hr'.trans hr.symm) hd

end Side

section Switch

variable {Ω U V W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ : Measure Ω}
    {B : Set Ω} {x : Ω} {t c : ℝ}
variable [MeasurableSpace Y] [StandardBorelSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y}
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {u : Ω → ℕ → A} {i k : ℕ}
variable {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L] [Countable L]
    {D : Ω → L} {b : ℝ}

/-- Read S at D, but charge the gain at R. Both conversion lists and
the rule for S may be restricted to B. No terminal list is required. -/
theorem add_step (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hu : Measurable u) (hik : i ≤ k) (hr : Measurable R) (hq : Measurable Q)
    (hs : Measurable S) (hd : Measurable D) (hB : MeasurableSet B)
    (h₁ : On B (before v u i) R D b) (h₂ : On B (before v u i) D R c)
    (he : ∀ x ∈ B, ∀ y ∈ B, before v u i x = before v u i y →
      Q x = Q y → R x = R y → D x = D y → S x = S y) (t : ℝ) :
    μ {x | ¬(x ∈ B →
      gain (belief μ v u i x) (belief μ v u k x) R x +
        movement (belief μ v u i x) (belief μ v u k x) D S x - b - c - 4*t ≤
        gain (belief μ v u i x) (belief μ v u k x) (pair Q R) x)} ≤ 4 * mass (-t) := by
  have h₃ := side h₁ Q S he
  have h₄ := bound μ (before_m hv hu i) hB (pair_m hq hr) (pair_m hd hs) h₃ t
  have h₅ := bound μ (before_m hv hu i) hB hd hr h₂ t
  simp only [← Classical.not_imp] at h₄ h₅
  refine four μ (compare_prefix μ hv hu hik hr hd t)
    (compare_prefix μ hv hu hik (pair_m hd hs) (pair_m hq hr) t)
    h₄ h₅ ?_
  intro x h₆ h₇ h₈ h₉ hx
  have hq' := direct h₇
  have hd' := direct h₆
  specialize h₈ hx
  specialize h₉ hx
  unfold gain movement at *
  unfold extra at *
  unfold belief at *
  linarith only [h₈,h₉,hq',hd']

end Switch

end MeshCounts
end
