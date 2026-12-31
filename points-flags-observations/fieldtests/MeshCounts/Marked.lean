import MeshCounts.Transfer

/-! # The iid marked model with the lists specified before sampling -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Marked

universe uL

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {M : Type*} [MeasurableSpace M] [StandardBorelSpace M] {m : A → M}
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ξ × (ℕ → A) → Z} {R F : Ξ × A → Ξ}
variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {U W : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {N H G : ℕ → ℕ} {d e g : ℕ}

theorem marked_transfer (a : Past.Code p ν ξ R) (hF : Measurable F)
    (hinv : ∀ᵐ y ∂ν.prod p, F (R y,y.2) = y.1)
    (hm : Measurable m) (hz : Measurable z)
    {u r : ((Ξ × (ℕ → M)) × Z) × A → Z} (hu : Measurable u) (hr : Measurable r)
    (h₁ : ∀ᵐ x ∂ν.prod (iid p), z x = u (pair (marked m) z (walk R x),letter x))
    (h₂ : ∀ᵐ x ∂ν.prod (iid p), z (walk R x) = r (pair (marked m) z x,letter x))
    (hi : info (ν.prod (iid p)) (marked m) z letter ≠ ∞)
    (P : ∀ n, Fin (N n) → Panel (Ξ × (ℕ → A)) (Ξ × (ℕ → M)) A Z U)
    (A' : ∀ n, Fin (H n) → Probe (Ξ × (ℕ → A)) U U W)
    (I : ∀ n, Fin (G n) → Item.{uL, _, _, _} (marked (S := Ξ) m) (tape (walk R) letter))
    (hg : ∀ᶠ n in atTop, G n + 1 ≤ (n+2)^g)
    (hn : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d)
    (hh : ∀ᶠ n in atTop, H n + 1 ≤ (n+2)^e) :
    ∀ᵐ x ∂ν.prod (iid p), ∀ (J : ℕ → Run (Ξ × (ℕ → A)) U W)
      (K : ℕ → ℕ) (L : ℕ) (D β C : ℝ),
      (∀ᶠ n in atTop, (J n).allowed (A' n) (K n)) →
      (∀ᶠ n in atTop, (J n).lag ≤ L) →
      0 ≤ D → 0 < β → (∀ᶠ n in atTop, (K n:ℝ) * block β n ≤ C*n) →
      Economical P (ν.prod (iid p)) (marked m) z letter (walk R) I x J K D →
      Tendsto (fun n ↦ totalCost J K (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x n / n)
        atTop (𝓝 0) := by
  let B := markedChart a.measurable hm hF (a.backward hinv)
  let G := add_reading B hz hu hr h₁ h₂
  have h := MeshCounts.transfer (B.record a.measurable a.stationary)
    (G.record a.measurable a.stationary) hi a.ergodic P A' I
  filter_upwards [h] with x hx
  intro J K L D β C ha hl hd hb hk hs
  have ha' := hx J K L D ha hl hd (light hb hn hh hk) (light hb hg hg hk) hs
  rw [original_tape] at ha'
  exact ha'

end Marked

end MeshCounts
end
