import FlagTrials.Uniform

/-! # The full law at the actual signed diagonal products -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise

section Law

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

variable {L : Form d (Y × A)}

/-- The frozen convention, the law of a separately selected label,
and an upper bound for the gap between the two conditional costs. -/
structure Law (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (F : Ω → Frame d) (e : Block d)
    (w : Ω → ℕ → Block d) : Prop where
  bound : Forecasts.info μ v (observe F) a ≤ ENNReal.ofReal (capacity e)
  any_dyadic : ∀ᵐ x ∂μ, ∀ z : ℕ → Powers d, approach (fun n ↦ power (z n)) e →
    Profile μ v a T F x (fun n ↦ power (z n)) (Forecasts.info μ v (observe F) a).toReal
  frozen : ∀ᵐ x ∂μ, Profile μ v a T F x (fun n ↦ dyadic (w x n))
    (Forecasts.info μ v (observe F) a).toReal
  difference : ∀ᵐ x ∂μ, Differs μ v a T F x w
  selected : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ n,
    |surprise μ v a T x (adaptive F w n) k -
      (Forecasts.info μ v (observe F) a).toReal*(n-k:ℝ)| ≤ ε*n

theorem law (D : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, link L F v a T x) (he : StrictMono e) (hr : Drift μ L v a e) :
    Law μ v a T F e (widths (plans D L) v a T) := by
  obtain ⟨hc,hp⟩ := stationary D ht hF h he hr
  have hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x) := h.mono fun _ hx ↦ output_lower hx
  have ha := every_power D hF hl hp
  let w := widths (plans D L) v a T
  have hu : ∀ᵐ x ∂μ, approach (w x) e := (prefixes D ht h hr).2
  have hw (n : ℕ) (i : Fin d) : Measurable fun x ↦ w x n i :=
    (((plans D L) n).lengths i).comp (past_m D n)
  have hd := differs D hF hw hu
  have hf : ∀ᵐ x ∂μ, Profile μ v a T F x (fun n ↦ dyadic (w x n))
      (Forecasts.info μ v (observe F) a).toReal := by
    filter_upwards [ha,hu] with x hx hx'
    exact hx (fun n ↦ levels (w x n)) (rounded_approach hx')
  exact ⟨hc,ha,hf,hd,(hd.and hf).mono fun _ hx ↦ hx.1.transfer hx.2⟩

end Law

end FlagTrials
end
