import FlagTiles.Charts
import FlagTiles.Dyadic

/-! # One short block in physical and absolute coordinates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Test

variable {Ω E A₀ J U₀ V₀ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace A₀] [StandardBorelSpace A₀]
    [MeasurableSpace U₀] [MeasurableSingletonClass U₀] [Countable U₀]
    [MeasurableSpace V₀] [MeasurableSingletonClass V₀] [Countable V₀]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {Q : Ω → U₀} {S : Ω → V₀} {u : Ω → ℕ → A₀} {v : Ω → E} {l : Ω → J}
    {d i k : ℕ} {s w : Block d} {B : Set Ω} {F G : Ω → Frame d} {C H : ℝ}
    {P : Forecasts.History E A₀ i → Frame d} {a : Forecasts.History E A₀ i → Block d}
    {G₀ : Forecasts.History E A₀ i → J → Frame d}

open Angular MeshCounts

theorem test (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hu : Measurable u) (hik : i ≤ k) (hB : MeasurableSet B)
    (hf : BorelFrame F) (hg : BorelFrame G) (hl : Measurable l)
    (hq : Measurable Q) (hs : Measurable S)
    (h : ∀ x ∈ B, Carries (P (before v u i x)) (a (before v u i x))
      (G₀ (before v u i x) (l x)) (F x) (G x) C)
    (hr : ∀ x ∈ B, Round (a (before v u i x)) w H)
    (ht : Shrinks (relative_width s w)) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (t : ℝ) :
    let R := fun x ↦ mesh s (F x)
    let D := pair l (fun x ↦ mesh (relative_width s w) (G x))
    (∀ x ∈ B, ∀ y ∈ B, before v u i x = before v u i y →
      Q x = Q y → R x = R y → D x = D y → S x = S y) →
    μ {x | ¬(x ∈ B →
      gain (belief μ v u i x) (belief μ v u k x) R x +
        movement (belief μ v u i x) (belief μ v u k x) D S x -
        localCost d (Fintype.card J) C H - absCost d C H - 4*t ≤
        gain (belief μ v u i x) (belief μ v u k x) (pair Q R) x)} ≤ 4 * mass (-t) := by
  intro R D he
  have hm : Measurable R := mesh_m (fun _ ↦ measurable_const) hf
  have hn : Measurable D := pair_m hl (mesh_m (fun _ ↦ measurable_const) hg)
  obtain ⟨h₁,h₂⟩ := conversion h (fun x hx ↦ (align_rounding s (hr x hx)).1)
    (fun x hx ↦ (align_rounding s (hr x hx)).2) ht hc hh
  exact MeshCounts.add_step μ hv hu hik hm hq hs hn hB h₁ h₂ he t

end Test

end FlagTiles
end
