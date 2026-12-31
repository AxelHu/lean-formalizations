import MeshCounts.Grid

/-! # Aggregated costs and shared precision -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Tiny

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z]
    {z : Ω → Z} {s : ℝ}
variable {U : Type*} [MeasurableSpace U]
    {Q : Ω → U} {q : Y × Z → U}
variable [MetricSpace Z]
variable {W : Type*} [MeasurableSpace W]
    {N R K : ℕ → ℕ} {x : Ω} {d : ℝ} {L : ℕ}
    {P : ∀ n, Fin (N n) → Panel Ω Y A Z U}
    {J : ℕ → Run Ω U W}

variable {H : ℕ → ℕ} {I : ∀ n, Fin (H n) → Item.{u, _, _, _} v (tape T a)}

open Finset

def Economical (P : ∀ n, Fin (N n) → Panel Ω Y A Z U) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Y) (z : Ω → Z) (a : Ω → A) (T : Ω → Ω)
    (I : ∀ n, Fin (H n) → Item.{u, _, _, _} v (tape T a)) (x : Ω)
    (J : ℕ → Run Ω U W) (K : ℕ → ℕ) (d : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ (B : ℝ) (err c : ℕ → ℝ),
    Listed (P n) μ v z a T (I n) x (J n) (K n) n d B err c ∧
    0 ≤ B ∧ B ≤ δ*n ∧ (∑ j ∈ range (K n), err j) ≤ δ*n ∧
    (∑ j ∈ range (K n), c j) ≤ δ*n

theorem Economical.small (h : Economical P μ v z a T I x J K d) (hl : Light H H K)
    (hp : ∀ᶠ n in atTop, Paid (I n) x (beliefs μ v (tape T a) x) (priceAt n (H n))) :
    Small P μ v z a T x J K d := by
  intro δ hd
  have hd' : 0 < δ/2 := half_pos hd
  filter_upwards [h _ hd',hl _ hd',hp] with n hh hv he
  obtain ⟨B,err,c,hg,hB,hc,hm,hs⟩ := hh
  obtain ⟨h₁,h₂⟩ := hg.grid he (price_nn _ _)
  refine ⟨_,err,h₁,add_nonneg hB (price_nn _ _),?_,?_,h₂.trans ?_⟩
  · linarith only [hc,hv.1]
  · exact hm.trans (mul_le_mul_of_nonneg_right (half_le_self hd.le) (Nat.cast_nonneg n))
  · linarith only [hs,hv.2]

end Tiny

section Transfer

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}
variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    {Q : Ω → U} {q : Y × Z → U}
variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {N R K : ℕ → ℕ} {x : Ω} {d : ℝ} {L : ℕ}
    {P : ∀ n, Fin (N n) → Panel Ω Y A Z U}
    {J : ℕ → Run Ω U W}

variable {H : ℕ → ℕ} {I : ∀ n, Fin (H n) → Item.{u, _, _, _} v (tape T a)}

open Finset

/-- All three local losses and the terminal losses are now controlled
by finite lists. Use the same labels for repeated times. -/
theorem transfer (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) (ht : Ergodic T μ)
    (P : ∀ n, Fin (N n) → Panel Ω Y A Z U) (A' : ∀ n, Fin (R n) → Probe Ω U U W)
    (I : ∀ n, Fin (H n) → Item.{u, _, _, _} v (tape T a)) :
    ∀ᵐ x ∂μ, ∀ (J : ℕ → Run Ω U W) (K : ℕ → ℕ) (L : ℕ) (d : ℝ),
      (∀ᶠ n in atTop, (J n).allowed (A' n) (K n)) →
      (∀ᶠ n in atTop, (J n).lag ≤ L) →
      0 ≤ d → Light N R K → Light H H K → Economical P μ v z a T I x J K d →
      Tendsto (fun n ↦ totalCost J K (beliefs μ v (tape T a) x) x n / n) atTop (𝓝 0) := by
  filter_upwards [Forecasts.transfer D E hi ht P A',
    menu μ D.observable (measurable_tape D.shift D.letter) I] with x hx hp
  intro J K L d hA hL hd hl hb hs
  exact hx J K L d hA hL hd hl (hs.small hb hp)

end Transfer

end MeshCounts
end
