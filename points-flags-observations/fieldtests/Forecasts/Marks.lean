import Forecasts.Limit

/-! # Reading every mark in advance and all preceding letters -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Marked

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {M : Type*} [MeasurableSpace M] [StandardBorelSpace M] {m : A → M}
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ξ × (ℕ → A) → Z} {R F : Ξ × A → Ξ}

/-- Lift one additional reading to a known chart. Allow both maps of the
reading to see the entire base record at the corresponding time. -/
def add_reading {Y : Type*} [MeasurableSpace Y] {v : Ξ × (ℕ → A) → Y}
    (D : Chart ν p R v) (hz : Measurable z)
    {U V : (Y × Z) × A → Z} (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ x ∂ν.prod (iid p), z x = U (pair v z (walk R x),letter x))
    (hv : ∀ᵐ x ∂ν.prod (iid p), z (walk R x) = V (pair v z x,letter x)) :
    Chart ν p R (pair v z) where
  observable := D.observable.prodMk hz
  read := D.read ∘ Prod.fst
  map_read := D.map_read.comp measurable_fst
  seed := D.seed
  push := fun y ↦ (D.push (y.1.1,y.2), U y)
  map_push := (D.map_push.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk hU
  forward := (D.forward.and hu).mono fun _ h ↦ Prod.ext h.1 h.2
  pull := fun y ↦ (D.pull (y.1.1,y.2), V y)
  map_pull := (D.map_pull.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk hV
  backward := (D.backward.and hv).mono fun _ h ↦ Prod.ext h.1 h.2

omit [MeasurableSpace A] [MeasurableSpace Ξ] [Nonempty A] [Nonempty Ξ] in
theorem original_tape (R : Ξ × A → Ξ) : tape (walk R) letter = Prod.snd := by
  have h (n : ℕ) (x : Ξ × (ℕ → A)) (k : ℕ) : ((walk R)^[n] x).2 k = x.2 (n+k) := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((walk R)^[n] x).2 (k+1) = _
      rw [ih]
      rw [show n+(k+1)=n+1+k from by omega]
  funext x n
  exact h n x 0

end Marked

section Application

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
    {N H : ℕ → ℕ} {d e : ℕ}

theorem marked_transfer (a : Past.Code p ν ξ R) (hF : Measurable F)
    (hinv : ∀ᵐ y ∂ν.prod p, F (R y,y.2) = y.1)
    (hm : Measurable m) (hz : Measurable z)
    {u r : ((Ξ × (ℕ → M)) × Z) × A → Z} (hu : Measurable u) (hr : Measurable r)
    (h₁ : ∀ᵐ x ∂ν.prod (iid p), z x = u (pair (marked m) z (walk R x),letter x))
    (h₂ : ∀ᵐ x ∂ν.prod (iid p), z (walk R x) = r (pair (marked m) z x,letter x))
    (hi : info (ν.prod (iid p)) (marked m) z letter ≠ ∞)
    (P : ∀ n, Fin (N n) → Panel (Ξ × (ℕ → A)) (Ξ × (ℕ → M)) A Z U)
    (A' : ∀ n, Fin (H n) → Probe (Ξ × (ℕ → A)) U U W)
    (hn : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d)
    (hh : ∀ᶠ n in atTop, H n + 1 ≤ (n+2)^e) :
    ∀ᵐ x ∂ν.prod (iid p), ∀ (J : ℕ → Run (Ξ × (ℕ → A)) U W)
      (K : ℕ → ℕ) (L : ℕ) (D β C : ℝ),
      (∀ᶠ n in atTop, (J n).allowed (A' n) (K n)) →
      (∀ᶠ n in atTop, (J n).lag ≤ L) →
      0 ≤ D → 0 < β → (∀ᶠ n in atTop, (K n:ℝ) * block β n ≤ C*n) →
      Small P (ν.prod (iid p)) (marked m) z letter (walk R) x J K D →
      Tendsto (fun n ↦ totalCost J K (beliefs (ν.prod (iid p)) (marked m) Prod.snd x) x n / n)
        atTop (𝓝 0) := by
  let B := markedChart a.measurable hm hF (a.backward hinv)
  let G := add_reading B hz hu hr h₁ h₂
  have h := transfer (B.record a.measurable a.stationary)
    (G.record a.measurable a.stationary) hi a.ergodic P A'
  filter_upwards [h] with x hx
  intro J K L D β C ha hl hd hb hk hs
  have ha' := hx J K L D ha hl hd (light hb hn hh hk) hs
  rw [original_tape] at ha'
  exact ha'

end Application

end Forecasts
end
