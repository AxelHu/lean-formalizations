import RareEvent

/-!
Two-stage posterior replacement on an arbitrary measurable space.
A is agreement with the reported coarse label. The comparison Q
can miss A. M uses the full posterior at the coarse label. P first
receives the updated fine label and resamples its coding.

The two balance conditions are identities of measures, not
identities of log likelihoods or bounds on a relative entropy.
-/

noncomputable section
namespace FlagRecovery.Posterior
open MeasureTheory Real Set Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  {P M Q : Measure Ω} {p q r : Ω → ℝ≥0∞} {A : Set Ω}

def FinitePos (P : Measure Ω) (q : Ω → ℝ≥0∞) :=
  ∀ᵐ x ∂P, q x ≠ 0 ∧ q x ≠ ∞

structure Update (P M Q : Measure Ω) (A : Set Ω) (p q r : Ω → ℝ≥0∞) : Prop where
  ma : MeasurableSet A
  mp : Measurable p
  mq : Measurable q
  mr : Measurable r
  hp : FinitePos P p
  hq : FinitePos P q
  hr : FinitePos M r
  fine : P.withDensity q = M.withDensity p
  coarse : Q.restrict A = M.withDensity r

theorem unweight (mq : Measurable q) (hq : FinitePos P q) :
    (P.withDensity q).withDensity q⁻¹ = P := by
  rw [← withDensity_mul P (g := q⁻¹) mq mq.inv]
  have one : q * q⁻¹ =ᵐ[P] 1 := by
    filter_upwards [hq] with x hx
    exact ENNReal.mul_inv_cancel hx.1 hx.2
  rw [withDensity_congr_ae one,withDensity_one]

namespace Update
variable (w : Update P M Q A p q r)

include w

theorem original : P = M.withDensity (p * q⁻¹) := by
  rw [withDensity_mul _ (g := q⁻¹) w.mp w.mq.inv,← w.fine, unweight w.mq w.hq]

theorem middle : M = (Q.restrict A).withDensity r⁻¹ := by
  rw [w.coarse, unweight w.mr w.hr]

theorem ac : P ≪ M := by
  conv_lhs => rw [w.original]
  exact withDensity_absolutelyContinuous _ _

theorem support : ∀ᵐ x ∂P, x ∈ A := by
  have sub : M ≪ Q.restrict A := by
    conv_lhs => rw [w.middle]
    exact withDensity_absolutelyContinuous _ _
  exact (ae_restrict_mem w.ma).filter_mono (w.ac.trans sub).ae_le

theorem density :
    P = Q.withDensity (A.indicator (r⁻¹ * (p * q⁻¹))) := by
  rw [withDensity_indicator w.ma,
    withDensity_mul _ (f := r⁻¹) (g := p * q⁻¹) w.mr.inv (w.mp.mul w.mq.inv),← w.middle,← w.original]

theorem comparison : P ≪ Q := by
  conv_lhs => rw [w.density]
  exact withDensity_absolutelyContinuous _ _

def surprise (w : Ω → ℝ≥0∞) (x : Ω) : ℝ := -log (w x).toReal

theorem likelihood [SigmaFinite Q] :
    llr P Q =ᵐ[P] (fun x => surprise q x - surprise p x + surprise r x) := by
  have der : P.rnDeriv Q =ᵐ[Q] A.indicator (r⁻¹ * (p * q⁻¹)) := by
    rw [w.density]
    exact Measure.rnDeriv_withDensity _ ((w.mr.inv.mul (w.mp.mul w.mq.inv)).indicator w.ma)
  have hr : FinitePos P r := w.hr.filter_mono w.ac.ae_le
  filter_upwards [der.filter_mono w.comparison.ae_le, w.support, w.hp,w.hq,hr]
    with x val mem hp hq hr
  have a := ENNReal.toReal_ne_zero.mpr hp
  have b := ENNReal.toReal_ne_zero.mpr hq
  have c := ENNReal.toReal_ne_zero.mpr hr
  unfold llr surprise
  rw [val, indicator_of_mem mem]
  simp only [Pi.mul_apply,Pi.inv_apply,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [Real.log_mul (inv_ne_zero c) (mul_ne_zero a (inv_ne_zero b)),
    Real.log_mul a (inv_ne_zero b),Real.log_inv,Real.log_inv]
  ring

end Update
end FlagRecovery.Posterior
