import FieldTrials.Accumulate
import FieldTrials.Admissibility

/-! # Travel through the physical chart at the chosen times -/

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

section Passage

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {K : ℕ → ℕ}
    {Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)}

variable {u q t l : ℕ} {b : ℕ → Block d} {z : ℕ}

variable [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    {G : Form d (Y × A)}

structure Travel (p : ℕ → Measure Ω) (x : Ω)
    (Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)) (K : ℕ → ℕ) (β : ℝ) : Prop where
  prediction : Covered Z K p x β
  beginChange : FitsAt Z K p x β (fun l _ ↦ l)
  endChange : FitsAt Z K p x β (fun _ t ↦ t)
  original : Tendsto (fun n ↦ totalCost Z K p x n / n) atTop (𝓝 0)
  row : ShiftBill Z K p x β
  coordinate : Tendsto (fun n ↦ localSum Z K p x n / n) atTop (𝓝 0)

def Passage (p : ℕ → Measure Ω) (x : Ω) (U : Charts d Ω Y A J)
    (X : Ω → Frame d) (P : Plans d Y A) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (L : Read d k) (w : ℕ → Block d) (D ρ σ τ β : ℝ) :=
  ∀ (Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)) K,
    Sparse Z K β → Ordered Z K → Uses Z K X w D →
    Follows Z K U X P v a T L w ρ σ τ β → Travel p x Z K β

/-- Physical and absolute reports in one experiment. No member of a
chosen chain has to be selected measurably after the null set is removed. -/
theorem passage (B : Record μ v T a) (ht : Ergodic T μ) (hX : BorelFrame X)
    (h : ∀ᵐ x ∂μ, FlagTrials.link G X v a T x)
    (he : StrictMono e) (hr : Drift μ G v a e)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ)
    (hg : BorelChanges U v a T) (hc : 0 ≤ C) (hp : ∀ᵐ x ∂μ, Paired U X v a T C x)
    (hσ : 0 < σ) (hτ : χ < τ) (hs : Suitable L β χ) :
    ∀ᵐ x ∂μ, Stable X T x (widths (plans B G) v a T x) D ρ β →
      Passage (beliefs μ v (tape T a) x) x U X (plans B G) v a T L
        (widths (plans B G) v a T x) D ρ σ τ β := by
  obtain ⟨ha,hw⟩ := prefixes B ht h hr
  obtain ⟨E,hm,hb,hl⟩ := full_part ((ha.and hp).mono
    (fun x hx ↦ show Regular U X (plans B G) v a T C x from hx))
  let rows := register B hX hg (plans B G) hm hc hl hσ hτ β L
  have ho := FlagWindows.transfer B ht hX h he hr hD hβ hρ rows
    (Eventually.of_forall (polynomial d))
  have hpred := FlagWindows.predict B rows (Eventually.of_forall (polynomial d)) hβ
  have h₀ := histories B hX hg hm hc hl hσ hτ hβ L (fun l _ ↦ l) (fun _ _ _ ↦ le_rfl)
  have h₁ := histories B hX hg hm hc hl hσ hτ hβ L (fun _ t ↦ t) (fun _ _ hij ↦ hij)
  have hpassed := Angular.selected μ B.observable (measurable_tape B.shift B.letter)
    (schedule B hX hg (plans B G) L)
  filter_upwards [hb,hw,ho,hpred,h₀,h₁,hpassed] with x hx hy hz hpr hu hv hp' hb' Z K hk hord hm' hf
  have hh := selected B hX hg hm hc hl hρ hβ hσ hτ hs hx hb' hy hm' hord hf
  have hcost := hz hb' Z K hh hk hord hm'
  have hrow : ∀ᶠ n in atTop, ∀ j < K n,
      (Z n).Passed (beliefs μ v (tape T a) x) x (priceAt n (many d n)) j := by
    filter_upwards [hp',hh.allowed] with n hn ha'
    exact hn _ _ ha'
  have hl' := hu Z K hh
  have hr' := hv Z K hh
  have hpp := hpr Z K hh
  exact ⟨hpp,hl',hr',hcost,shift hβ hrow hpp hl' hr',accumulated hk hl' hr' hcost⟩

end Passage

end FieldTrials
end
