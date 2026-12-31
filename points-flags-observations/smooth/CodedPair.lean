import SamplePair
import Selection
import Mathlib.Probability.Martingale.Convergence

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Schedule
variable {γ l u b d r : ℝ} {f g : ℕ → ℝ}

theorem triangle (hbd : b < d) (hbl : b ≤ l) (hlu : l ≤ u)
    (hu : u ≤ b + (d-b)/γ) (hr : u ≤ r) :
    0 ≤ (l-b)/(d-b) ∧ (l-b)/(d-b) ≤ (u-b)/(d-b) ∧
    (u-b)/(d-b) ≤ 1/γ ∧ (u-b)/(d-b) * (d-b) ≤ r-b := by
  have hd := sub_pos.mpr hbd
  refine ⟨div_nonneg (sub_nonneg.mpr hbl) hd.le,
    div_le_div_of_nonneg_right (sub_le_sub_right hlu b) hd.le, ?_, ?_⟩
  · rw [div_le_iff₀ hd,one_div,inv_mul_eq_div]
    linarith
  · rw [div_mul_cancel₀ _ hd.ne']
    linarith

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mass : ℕ → Ω → ℝ}

/-- For each typical input, two converging sequences of local averages
and the two geometric estimates suffice. The conclusion is almost sure
in the random choice of output map. All dimensions use natural log units
per level, so a binary grid multiplies b,d,r,l,u by log 2. -/
theorem coded_pair (hg : 1 ≤ γ) (hbd : b < d) (hbr : b < r)
    (hbl : b ≤ l) (hlu : l ≤ u) (hu : u ≤ b + (d-b)/γ) (hr : u ≤ r)
    (hf : Tendsto f atTop (𝓝 ((l-b)/(d-b)))) (hh : Tendsto g atTop (𝓝 ((u-b)/(d-b))))
    (hm : ∀ n, Measurable (mass n)) (hi : ∀ n, Integrable (mass n) μ)
    (hp : ∀ n x, 0 ≤ mass n x)
    (h : ∀ ε : ℝ, 0 < ε → ε < d - b → ∀ᶠ m in atTop,
        (∫ x, mass m x ∂μ) ≤ Real.exp (ε * m) * (path hg f g).bill (d-ε) b (r-b) m)
    (hl : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        Real.exp (-(path hg f g).target d b m - ε * m) ≤ mass m x) :
    ∀ᵐ x ∂μ, liminf (fun m => -Real.log (mass m x) / m) atTop = l ∧
      limsup (fun m => -Real.log (mass m x) / m) atTop = u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := triangle hbd hbl hlu hu hr
  have h₅ := selection hg h₁ h₂ h₃ hf hh
  have h₆ := growth hg (sub_pos.mpr hbr) (sub_pos.mpr hbd) h₁ h₂ h₃ h₄ hf hh
  exact (path hg f g).sample_pair (sub_nonneg.mpr hbr.le) hbd h₅
    (by simpa only [sub_right_comm d b] using h₆) hm hi hp h hl

end Schedule
end FlagRecovery.Smooth
