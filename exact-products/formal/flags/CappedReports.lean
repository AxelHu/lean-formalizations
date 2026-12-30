import CappedEntropy
import OneSidedBalance

/-! Integrate over the joint report and the independent grid shifts.
The set of interior steps and their number can depend on both the
report and the leaf. -/

noncomputable section
namespace FlagRecovery.Cap
open MeasureTheory Filter Real
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Report (L ι : Type*) [Fintype L] (μ : Measure Ω) (k : ℝ) where
  p : Ω → L → ℝ
  b : Ω → L → ℝ
  s : Ω → L → Finset ι
  J : Ω → L → ι → ℝ
  valid : ∀ᵐ x ∂μ, Accounts (p x) (b x) (s x) (J x)
  prob : ∀ᵐ x ∂μ, ∀ l, p x l ≤ 1
  meas : AEStronglyMeasurable (fun x => entropy (p x)) μ
  edges : Integrable (fun x => boundary (p x) (b x)) μ
  caps : Integrable (fun x => interior (p x) (s x) (J x) k) μ

namespace Report
variable {L ι : Type*} [Fintype L] {k : ℝ} (r : Report L ι μ k)

def H := ∫ x, entropy (r.p x) ∂μ
def B := ∫ x, boundary (r.p x) (r.b x) ∂μ
def T := ∫ x, interior (r.p x) (r.s x) (r.J x) k ∂μ

theorem average (kp : 0 < k) {h : ℝ} (hp : 0 ≤ h)
    (size : (Fintype.card L : ℝ) ≤ exp h) :
    Integrable (fun x => entropy (r.p x)) μ ∧
    0 ≤ r.H ∧ r.H ≤ r.B + (1+h/k) * r.T + 1 := by
  let cost := fun x => boundary (r.p x) (r.b x) +
      (1+h/k)*interior (r.p x) (r.s x) (r.J x) k
  have ic : Integrable cost μ := r.edges.add (r.caps.const_mul _)
  have hi := ic.add (integrable_const (μ := μ) (1:ℝ))
  have pos : ∀ᵐ x ∂μ, 0 ≤ entropy (r.p x) := by
    filter_upwards [r.valid, r.prob] with x a pr
    exact positive (fun l => ⟨a.mass l, pr l⟩)
  have bound : ∀ᵐ x ∂μ, entropy (r.p x) ≤ cost x + 1 :=
    r.valid.mono fun x a => a.restore kp hp size
  have ok : Integrable (fun x => entropy (r.p x)) μ := by
    refine hi.mono' r.meas ?_
    filter_upwards [pos,bound] with x hx hs
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact hs
  refine ⟨ok,integral_nonneg_of_ae pos, (integral_mono_ae ok hi bound).trans_eq ?_⟩
  change (∫ x, cost x + (1:ℝ) ∂μ) = _
  rw [integral_add ic (integrable_const _)]
  unfold cost B T
  rw [integral_add r.edges (r.caps.const_mul _), integral_const_mul]
  simp

end Report
end FlagRecovery.Cap
