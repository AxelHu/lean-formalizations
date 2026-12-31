import FieldTrials.Register

/-! # Reading the chosen paths on a common list -/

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

section Description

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

def Follows (Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)) (K : ℕ → ℕ)
    (U : Charts d Ω Y A J) (X : Ω → Frame d) (P : Plans d Y A)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (L : Read d k) (b : ℕ → Block d)
    (ρ σ τ β : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ j < K n,
    let t := (Z n).time j
    let u := (Z n).time (j+(Z n).lag)
    ∃ i q, ∃ hi : i ≤ (Z n).start j, q ≤ u ∧
      σ*Angular.block β n ≤ ρ*((t:ℝ)-i) ∧ τ*Angular.block β n ≤ ρ*((u:ℝ)-t) ∧
      (Z n).read j = labelAt U X P v a T L n (atPath b hi ((Z n).le j) u q)

lemma probes_equal {V : Type*} [MeasurableSpace V]
    {p q : Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) V}
    (h₁ : p.start = q.start) (h₂ : p.stop = q.stop)
    (h₃ : p.coarse = q.coarse) (h₄ : p.fine = q.fine) (h₅ : p.report = q.report) :
    p = q := by
  cases p
  cases q
  simp only at h₁ h₂ h₃ h₄ h₅
  subst_vars
  rfl

end Description

section Admit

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

omit [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J] [Nonempty J] in
lemma admits (hρ : 0 < ρ) (hβ : 0 < β) (hσ : 0 < σ) (hτ : χ < τ)
    (hr : Suitable L β χ)
    (hx : x ∈ E) (hb : Stable X T x (widths P v a T x) D ρ β)
    (C : ℝ) (z : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i l t u q : ℕ, ∀ hi : i ≤ l, ∀ hl : l ≤ t,
      t ≤ u → q ≤ u → (u:ℝ) ≤ D*n →
      σ*Angular.block β n ≤ ρ*((t:ℝ)-i) → τ*Angular.block β n ≤ ρ*((u:ℝ)-t) →
      x ∈ event X P v a T E C (prec d σ τ χ hσ hτ z) σ τ χ (accuracy z) β L n
        (atPath (widths P v a T x) hi hl u q) (J := J) := by
  have hm := margin d hσ hτ z
  have hg := LocalTiles.room (Fintype.card J) k hm hβ
  filter_upwards [hr,hg,hb _ hm.pos,keep hx hb P v a C hβ hm.pos] with
    n hn hu hs hk i l t u q hi hl ht hq he h₁ h₂
  have ht' := (Nat.cast_le.mpr ht).trans he
  have hf := LocalTiles.actual_gaps (hi.trans hl) ht hq
    (hs _ ht').2 (hs _ he).2 hρ.le h₁ h₂
  have hd : Allowed d k (Fintype.card J) (prec d σ τ χ hσ hτ z) σ τ χ (accuracy z) β L n
      (atPath (widths P v a T x) hi hl u q) := ⟨hu,hf,hn _⟩
  rw [event,if_pos hd]
  exact hk i ((Nat.cast_le.mpr (hi.trans hl)).trans ht')

end Admit

section Selected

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

omit [MeasurableSingletonClass J] in
lemma selected (B : Record μ v T a) (hX : BorelFrame X) (hg : BorelChanges U v a T)
    (he : MeasurableSet E) (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (hρ : 0 < ρ) (hβ : 0 < β) (hσ : 0 < σ) (hτ : χ < τ)
    (hr : Suitable L β χ) (hx : x ∈ E)
    (hb : Stable X T x (widths P v a T x) D ρ β)
    (hw : approach (widths P v a T x) e)
    (hu : Uses Z K X (widths P v a T x) D) (ho : Ordered Z K)
    (hf : Follows Z K U X P v a T L (widths P v a T x) ρ σ τ β) :
    Admissible (register B hX hg P he hc h hσ hτ β L) x Z K := by
  intro z
  filter_upwards [hu,ho,hf,admits (J := J) hρ hβ hσ hτ hr hx hb C z,
    eventually_short hw,early_enough D] with n hn hn' hf' ha hs hd j hj
  obtain ⟨_,h₀⟩ := hn j (by omega)
  obtain ⟨hu',h₁⟩ := hn (j+(Z n).lag) (by omega)
  obtain ⟨i,q,hi,hq,hσ',hτ',hh⟩ := hf' j hj
  obtain ⟨p,hp⟩ := indexed hs hi ((Z n).le j) (hn' j hj) hq (hd _ hu')
  refine ⟨p,?_,?_⟩
  · rw [schedule,hp]
    exact probes_equal rfl rfl (h₀.trans (same_cell X _).symm) (h₁.trans (same_cell X _).symm) hh
  · simp only [register,hp]
    exact ha i _ _ _ q hi ((Z n).le j) (hn' j hj) hq hu' hσ' hτ'

end Selected

end FieldTrials
end
