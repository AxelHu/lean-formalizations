import FlagTrials.Products
import FlagTrials.Profile

/-! # A one-step theorem for anisotropic conditional entropy -/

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

section Stationary

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

variable {L : Form d (Y × A)}

def Drift (μ : Measure Ω) (L : Form d (Y × A)) (v : Ω → Y) (a : Ω → A) (e : Block d) :=
  ∀ i j : Fin d, j < i →
    Integrable (ratioLog L v a i j) μ ∧ (∫ x, ratioLog L v a i j x ∂μ) = -(e i - e j)

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A]
    [Nonempty A] [StandardBorelSpace Y] in
theorem prefixes (D : Record μ v T a) (ht : Ergodic T μ)
    (h : ∀ᵐ x ∂μ, link L F v a T x) (hr : Drift μ L v a e) :
    (∀ᵐ x ∂μ, connected (plans D L) F v a T x) ∧
      (∀ᵐ x ∂μ, approach (widths (plans D L) v a T x) e) := by
  have hp := paths D h
  refine ⟨hp.mono fun _ hx n ↦ (hx n).exactStep,?_⟩
  unfold approach
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : j < i
  · obtain ⟨hi,he⟩ := hr i j hij
    have hl := Likelihood.limit ht (ratio_m D L i j) hi
    rw [he] at hl
    filter_upwards [hp,hl] with x hx hu _
    simp only [fun n ↦ (hx n).rootLog i j]
    exact hu
  exact ae_of_all _ fun _ hh ↦ (hij hh).elim

/-- A one-step theorem. Only the differences of the diagonal logarithms
enter this statement. The innovations can be non-discrete. -/
theorem stationary (D : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, link L F v a T x) (he : StrictMono e) (hr : Drift μ L v a e) :
    Forecasts.info μ v (observe F) a ≤ ENNReal.ofReal (capacity e) ∧
      ∀ᵐ x ∂μ, Profile μ v a T F x (nominal e) (Forecasts.info μ v (observe F) a).toReal := by
  obtain ⟨hp,hg⟩ := prefixes D ht h hr
  exact ⟨capacity_bound D ht hF hp hg he,whole D (with_flag D hF h) ht hF hp hg he⟩

end Stationary

end FlagTrials
end
