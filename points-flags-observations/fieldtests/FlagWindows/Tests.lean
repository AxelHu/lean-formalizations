import FlagWindows.Menus

/-! # Two comparisons with the information of the full flag -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagWindows
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Tests

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β C h : ℝ} {f : Ω → ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

def Holds (hF : BorelFrame F) (P : Plans d Y A) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (x : Ω) (f : Ω → ℝ)
    (C D : ℝ) (n : ℕ) :=
  ∀ i k t : ℕ, i ≤ k → k ≤ t → (t:ℝ) ≤ D*n →
    (FlagTrials.trial P hF (dyadic (widths P v a T x t)) i (k-i)).valid μ v
      (observe F) a T f C (tests d n) x

/-- The test is fixed at a given accuracy, before the trajectory. -/
theorem test (B : Record μ v T a) (G : Record μ (pair v (observe F)) T a)
    (hi : Forecasts.info μ v (observe F) a ≠ ∞) (hF : BorelFrame F)
    (hw : ∀ᵐ x ∂μ, approach (widths P v a T x) e)
    (D : ℝ) (hc : c < (Forecasts.info μ v (observe F) a).toReal) :
    ∃ (f : Ω → ℝ) (C : ℝ), Measurable f ∧ Integrable f μ ∧
      c < (∫ x, f x ∂μ) ∧ 0 ≤ C ∧ ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
        Holds hF P μ v a T x f C D n := by
  obtain ⟨f,C,hm,hf,he,hC,h⟩ := Forecasts.panels (U := FlagTiles.Label d) B G hi hc
  have hp := simultaneously (d := d) μ (fun _ i k z _ t x ↦
    (FlagTrials.trial P hF (power z) i (k-i)).valid μ v (observe F) a T f C t x)
    (fun _ _ _ _ _ t ↦ h _ t)
  refine ⟨f,C,hm,hf,he,hC,?_⟩
  filter_upwards [hw,hp] with x hx hu
  filter_upwards [hu,eventually_short hx,early_enough D] with n hn hz hh i k t hik hk ht
  have ht' := hh _ ht
  have hz' := hz t ht'
  have hh' := hn i (hik.trans (hk.trans ht')) k (hk.trans ht') _ _ hz' hz'
  unfold bits at hh'
  rw [center_trial] at hh'
  exact hh'

end Tests

section Gain

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β C h : ℝ} {f : Ω → ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

omit [StandardBorelSpace Y] [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure μ] in
lemma ready (P : Plans d Y A) (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x)) (s : Block d) (i k : ℕ) :
    (FlagTrials.trial P hF s i k).readable μ v (observe F) a T := by
  refine ⟨fun r ↦ report decode s r.1.2, (report_m (decode_m d) s).comp
    (measurable_snd.comp measurable_fst),?_⟩
  filter_upwards [hl] with x hx
  change FlagTiles.mesh s (decode (picture (F x))) = FlagTiles.mesh s (F x)
  rw [decode_picture hx]

omit [StandardBorelSpace Y] in
theorem both (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x))
    (hx : connected P F v a T x) (hp : Holds hF P μ v a T x f C D n)
    (hw : envelope (widths P v a T x) ρ H t)
    (hρ : 0 < ρ) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (hik : i ≤ k) (hk : k ≤ t) (ht : (t:ℝ) ≤ D*n)
    (hb : ∀ j, i ≤ j → j < k → burden F (T^[j] x) ≤ exp H) :
    let Q := cellAt F (widths P v a T x t)
    let g := reading μ v (observe F) a
    let V := surprise μ v a T x Q
    Orbit.score T f k x - Orbit.score T f i x - C*trackingCost d ρ H - tests d n ≤
      V i - V k ∧ V i - V k ≤ Orbit.score T g k x - Orbit.score T g i x + tests d n := by
  let Q := cellAt F (widths P v a T x t)
  let p := FlagTrials.trial P hF (dyadic (widths P v a T x t)) i (k-i)
  let L : Fin 1 → Panel Ω Y A (View d) (FlagTiles.Label d) := fun _ ↦ p
  have hs : p.stop = k := Nat.add_sub_of_le hik
  have hm : Traces L v (observe F) a T x i k Q (trackingCost d ρ H) :=
    ⟨0,rfl,hs,rfl,window hF hx hw hρ hh hik hk hb⟩
  have ha : Available L μ v (observe F) a T i k Q :=
    ⟨0,rfl,hs,rfl,ready P hF hl _ _ _⟩
  have h : ∀ j, (L j).valid μ v (observe F) a T f C (tests d n) x :=
    fun _ ↦ hp i k t hik hk ht
  exact ⟨hm.lower hc h,ha.upper h⟩

end Gain

end FlagWindows
end
