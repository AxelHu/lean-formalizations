import Realize

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Schedule

variable {X : Type} {mX : MeasurableSpace X} {η : Measure X} [IsProbabilityMeasure η]
    (ℱ : Filtration ℕ mX)

def average (η : Measure X) (b d : ℝ) (v : X → ℝ) (n : ℕ) : X → ℝ :=
  η[fun x => (v x - b) / (d-b) | ℱ n]

theorem average_measurable (η : Measure X) (b d : ℝ) (v : X → ℝ) (n : ℕ) :
    Measurable (average ℱ η b d v n) :=
  (stronglyMeasurable_condExp.mono (ℱ.le n)).measurable

theorem average_converges {b d : ℝ} {v : X → ℝ}
    (hgen : (⨆ n, ℱ n) = mX) (hv : Measurable v) (hd : b < d)
    (h : ∀ᵐ x ∂η, b ≤ v x ∧ v x ≤ d) :
    ∀ᵐ x ∂η, Tendsto (fun n => average ℱ η b d v n x) atTop (𝓝 ((v x-b)/(d-b))) := by
  have hm : Measurable (fun x => (v x-b)/(d-b)) :=
    (hv.sub measurable_const).div measurable_const
  have hi : Integrable (fun x => (v x-b)/(d-b)) η := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    filter_upwards [h] with x hx
    have hp := sub_pos.mpr hd
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hp.le)]
    exact (div_le_one hp).mpr (sub_le_sub_right hx.2 _)
  exact hi.tendsto_ae_condExp (ℱ := ℱ) (by rw [hgen]; exact hm.stronglyMeasurable)

def prescribe (η : Measure X) {γ : ℝ} (hg : 1 ≤ γ) (b d : ℝ) (l u : X → ℝ) (x : X) :=
  randomPath hg (average ℱ η b d l) (average ℱ η b d u) x

end Schedule

namespace PairTest
open Schedule
variable {X Ω : Type} {mX : MeasurableSpace X} [MeasurableSpace Ω]
    {η : Measure X} {μ : Measure Ω} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {b d r γ : ℝ} {l u : X → ℝ}

theorem prescribed (P : PairTest Ω X) (ℱ : Filtration ℕ mX) (hgen : (⨆ n, ℱ n) = mX)
    (hg : 1 ≤ γ) (hbd : b < d) (hbr : b < r)
    (hl : Measurable l) (hu : Measurable u)
    (htri : ∀ᵐ x ∂η, b ≤ l x ∧ l x ≤ u x ∧ u x ≤ b + (d-b)/γ ∧ u x ≤ r)
    (C : Ω → ℕ → FiniteCover X)
    (hc : ∀ w, ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂η, ∀ᶠ m in atTop,
      (C w m).Covers x (P.ball m w x)
        (Real.exp (-(prescribe ℱ η hg b d l u x).target d b m - ε*m)))
    (hs : ∀ᵐ x ∂η, ∃ S : CommonCubes η d,
      P.Spreads (prescribe ℱ η hg b d l u x) μ b (r-b) x S) :
    ∀ᵐ w ∂μ, ∀ᵐ x ∂η, P.Achieved η l u w x := by
  have h₁ : b + (d-b)/γ ≤ d := by
    linarith [div_le_self (sub_nonneg.mpr hbd.le) hg]
  exact P.realize hg hbd hbr hl hu htri
    (average_measurable ℱ η b d l) (average_measurable ℱ η b d u)
    (average_converges ℱ hgen hl hbd (htri.mono fun _ hx =>
      ⟨hx.1, hx.2.1.trans (hx.2.2.1.trans h₁)⟩))
    (average_converges ℱ hgen hu hbd (htri.mono fun _ hx =>
      ⟨hx.1.trans hx.2.1, hx.2.2.1.trans h₁⟩))
    C hc hs

end PairTest
end FlagRecovery.Smooth
