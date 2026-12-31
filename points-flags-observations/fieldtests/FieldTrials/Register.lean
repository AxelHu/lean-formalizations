import FieldTrials.Panels

/-! # Short lists for physical reports -/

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

section Events

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

def Allowed (d k b : ℕ) (η σ τ χ ε β : ℝ) (L : Read d k) (n : ℕ) (R : Data d) :=
  LocalTiles.Room d b k η σ τ χ ε (Angular.block β n) ∧
  LocalTiles.Gaps R.first R.coarse R.fine R.other η σ τ (Angular.block β n) ∧
  ∀ i, exp (-χ*Angular.block β n) ≤ L.size n R i

def event {J : Type*} [Fintype J] (X : Ω → Frame d) (P : Plans d Y A)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (E : Set Ω) (C η σ τ χ ε β : ℝ)
    (L : Read d k) (n : ℕ) (R : Data d) :=
  if Allowed d k (Fintype.card J) η σ τ χ ε β L n R then
    preciseAt X P v a T E C (η*Angular.block β n) R.first R.i
  else ∅

omit [MeasurableSpace J] [MeasurableSingletonClass J] [Nonempty J] in
lemma event_m (B : Record μ v T a) (hX : BorelFrame X) (P : Plans d Y A)
    (he : MeasurableSet E) (C η σ τ χ ε β : ℝ) (L : Read d k) (n : ℕ) (R : Data d) :
    MeasurableSet (event X P v a T E C η σ τ χ ε β L n R (J := J)) := by
  unfold event
  split
  · exact precise_m B hX P he _ _ _ _
  exact MeasurableSet.empty

omit [MeasurableSingletonClass J] in
lemma list (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (η σ τ χ ε β : ℝ) (L : Read d k) (n : ℕ) (R : Data d) :
    MeshCounts.On (event X P v a T E C η σ τ χ ε β L n R (J := J))
      (past v a T R.start) (pair (report X R.coarse) (report X R.fine))
      (labelAt U X P v a T L n R) (ε * Angular.block β n) := by
  apply previous R.early
  unfold event
  split
  · rename_i hR
    exact LocalTiles.covered (L.sections n R) hR.1 hR.2.1
      (fun _ hx ↦ retained hc h hx) (fun _ hx ↦ hx.2) hR.2.2
  intro y z
  exact ⟨∅,by simpa using (exp_pos (ε * Angular.block β n)).le,by simp⟩

end Events

section Register

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

def prec (d : ℕ) (σ τ χ : ℝ) (hσ : 0 < σ) (hτ : χ < τ) (z : ℕ) :=
  (LocalTiles.available d hσ hτ (accuracy_pos z)).choose

lemma margin (d : ℕ) (hσ : 0 < σ) (hτ : χ < τ) (z : ℕ) :
    LocalTiles.Margin d (prec d σ τ χ hσ hτ z) σ τ χ (accuracy z) :=
  (LocalTiles.available d hσ hτ (accuracy_pos z)).choose_spec

def register (B : Record μ v T a) (hX : BorelFrame X) (hg : BorelChanges U v a T)
    (P : Plans d Y A) (he : MeasurableSet E) (hc : 0 ≤ C)
    (h : ∀ x ∈ E, Regular U X P v a T C x)
    (hσ : 0 < σ) (hτ : χ < τ) (β : ℝ) (L : Read d k) :
    Lists v a T (schedule B hX hg P L) β where
  keep z n j := event X P v a T E C (prec d σ τ χ hσ hτ z) σ τ χ (accuracy z)
    β L n (use (decodeRow d n j)) (J := J)
  measurable _ n _ := event_m B hX P he _ _ _ _ _ _ _ L n _ (J := J)
  short _ n _ := list hc h _ _ _ _ _ _ L n _

end Register

end FieldTrials
end
