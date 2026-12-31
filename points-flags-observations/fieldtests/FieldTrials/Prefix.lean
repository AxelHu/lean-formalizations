import FieldTrials.Uniform

/-! # Switching cells before, at or after the target time -/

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

section Natural

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {V : Type*} [MeasurableSpace V] {W : ℕ → Type*} [∀ l, MeasurableSpace (W l)]
    {l t : ℕ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [∀ l, StandardBorelSpace (W l)] [Countable V] [MeasurableSingletonClass V]

variable {M : Menu d Ω V W}

variable {G : Form d (Y × A)} {Q : ℕ → Clock d → Ω → V}
    [StandardBorelSpace Y] [StandardBorelSpace A]

lemma natural (b : Block d) :
    Shrinks (relative_width b b) := by
  exact LocalTiles.shrinks_between (s := b) (w := b) (δ := 1)
    (by intro i j _; rw [one_mul])

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] in
lemma shrinks {z : ℕ → Block d} (hb : Stable X T x z D ρ β)
    (hβ : 0 < β) (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ i t : ℕ, i ≤ t → (t:ℝ) ≤ D*n →
      i = t ∨ σ*Angular.block β n ≤ ρ*((t:ℝ)-i) →
      Shrinks (relative_width (power (bits (z t))) (power (bits (z i)))) := by
  have hη : 0 < σ/2 := by positivity
  have hh := LocalTiles.eventually_exponential hβ 4 (by linarith : σ/2-σ < 0)
  filter_upwards [hh,hb _ hη] with n hn hs i t hi ht hg
  rcases hg with rfl|hg
  · exact natural _
  have hp := LocalTiles.shrinks_between (LocalTiles.later hi (hs t ht).2 hg)
  have hle : LocalTiles.relativeGap (σ/2) σ (Angular.block β n) ≤ 1 := by
    unfold LocalTiles.relativeGap
    rw [← sub_mul]
    simpa only [zero_mul,exp_zero] using hn.le
  exact fun p j hj ↦ (hp p j hj).trans hle

def AtPrefix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (U : Charts d Ω Y A J)
    (X : Ω → Frame d) (Q : ℕ → Clock d → Ω → V) (w : ℕ → Block d)
    (D β ρ σ : ℝ) (x : Ω) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i l t : ℕ, ∀ hi : i ≤ l,
    i ≤ t → (l:ℝ) ≤ D*n → (t:ℝ) ≤ D*n →
    i = t ∨ σ*Angular.block β n ≤ ρ*((t:ℝ)-i) →
    Exchangeable (belief μ v (tape T a) l x) (cells X w t)
      (LocalTiles.address (U.number i) (U.frame i)
        (relative_width (power (bits (w t))) (power (bits (w i)))))
      (Q n (timeAt w hi t)) x (ε * Angular.block β n)

theorem at_prefix (B : Record μ v T a) (ht : Ergodic T μ) (hX : BorelFrame X)
    (h : ∀ᵐ x ∂μ, FlagTrials.link G X v a T x) (hr : Drift μ G v a e)
    (hc : 0 ≤ C) (hp : ∀ᵐ x ∂μ, Paired U X v a T C x)
    (hq : ∀ n r, Measurable (Q n r)) (hβ : 0 < β) (hσ : 0 < σ) (D ρ : ℝ) :
    ∀ᵐ x ∂μ, Stable X T x (widths (plans B G) v a T x) D ρ β →
      AtPrefix μ v a T U X Q (widths (plans B G) v a T x) D β ρ σ x := by
  filter_upwards [shared B ht hX h hr hc hp (knows B hq) hβ D ρ] with x hx hb ε he
  filter_upwards [hx hb ε he,shrinks hb hβ hσ,early_enough D] with
    n hn hs hd i l t hi hit hl ht hg
  have h₀ := (Nat.cast_le.mpr hi).trans hl
  have h₁ := hn i l t hi h₀ (hd _ hl) (hd _ ht) (hs i t hit ht hg)
  rw [cells,← FlagWindows.same_cell]
  exact h₁

end Natural

end FieldTrials
end
