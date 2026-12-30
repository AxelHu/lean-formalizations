import OneSidedBalance

/-! The increment bound of Section 7 of the first-moment paper.
Arguments denote probabilities evaluated at the sampled labels. In
order they are the old and new coarse masses, the marginal and word
fine masses, the refinement mass, the fine mass given the word and
old coarse label, and the reverse probability of that old label.
The last quantity need not have integrable surprisal. -/

noncomputable section
namespace FlagRecovery.Balance
open MeasureTheory Real Filter

def J (x : ℝ) : ℝ := -log x

structure Cells (v u z r q c e : ℝ) : Prop where
  hv : 0 < v
  hu : 0 < u
  hq : 0 < q
  hc : 0 < c
  hr : 0 < r
  he : 0 < e
  le : e ≤ 1
  refine : z = u * q
  word : r * e = v * c

theorem debit {v u z r q c e : ℝ} (w : Cells v u z r q c e) :
    J q - log (r / z) - J c ≤ J v - J u := by
  have pos := mul_pos w.hu w.hq
  have ht := congrArg log w.word
  rw [Real.log_mul w.hr.ne' w.he.ne',Real.log_mul w.hv.ne' w.hc.ne'] at ht
  unfold J
  rw [w.refine, Real.log_div w.hr.ne' pos.ne',Real.log_mul w.hu.ne' w.hq.ne']
  linarith [Real.log_nonpos w.he.le w.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem increment {v u z r q c e : Ω → ℝ}
    (mv : Measurable v) (mu : Measurable u)
    (pv : ∀ᵐ x ∂P, v x ≤ 1) (pu : ∀ᵐ x ∂P, u x ≤ 1)
    (same : P.map v = P.map u)
    (w : ∀ᵐ x ∂P, Cells (v x) (u x) (z x) (r x) (q x) (c x) (e x))
    (iq : Integrable (fun x => J (q x)) P)
    (ic : Integrable (fun x => J (c x)) P)
    (ii : Integrable (fun x => log (r x / z x)) P) :
    (∫ x, J (q x) ∂P) ≤ (∫ x, log (r x / z x) ∂P) + ∫ x, J (c x) ∂P := by
  have mj : Measurable J := by unfold J; fun_prop
  have eq : P.map (J ∘ v) = P.map (J ∘ u) := by
    rw [← Measure.map_map mj mv, ← Measure.map_map mj mu, same]
  have hp : ∀ᵐ x ∂P, 0 ≤ (J ∘ v) x := by
    filter_upwards [pv,w] with x hx wx
    exact neg_nonneg.mpr (Real.log_nonpos wx.hv.le hx)
  have hq : ∀ᵐ x ∂P, 0 ≤ (J ∘ u) x := by
    filter_upwards [pu,w] with x hx wx
    exact neg_nonneg.mpr (Real.log_nonpos wx.hu.le hx)
  have b := comparison (mj.comp mv) (mj.comp mu) hp hq eq ((iq.sub ii).sub ic)
    (w.mono fun x hx => debit hx)
  simp only [Pi.sub_apply] at b
  have both : Integrable (fun x => J (q x) - log (r x / z x)) P := iq.sub ii
  rw [integral_sub both ic, integral_sub iq ii] at b
  linarith

end FlagRecovery.Balance
