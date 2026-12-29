import SignedNorm

/-! Moment bookkeeping on the matrix marginal. -/
noncomputable section
open MeasureTheory Filter Topology Module
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Selected.Spectral Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ}
variable [MeasurableSpace (Endo d)] [BorelSpace (Endo d)]
  {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
  {p : Measure (M × A)} [IsProbabilityMeasure p] {B : M × A → Endo d}

def unitLetter (B : M × A → Endo d) (inj : ∀ i, Function.Injective (B i)) (x : M × A) :
    UnitsOf d := ⟨B x,inj x⟩

theorem meas_cost : Measurable (totalCost (d := d)) := by
  have h : Measurable (fun x : UnitsOf d => height x.val) := measurable_subtype_coe.norm.log
  have v := ContinuousLinearMap.continuous_det.measurable.comp
    (measurable_subtype_coe (p := fun T : Endo d => Function.Injective T))
  exact measurable_const.mul ((measurable_const.max h).add (v.abs.log.div_const _).abs)

omit [IsProbabilityMeasure p] in
theorem log_second (mb : Measurable B) (moment : MatrixMoment p B)
    : MemLp (fun i => removeLog (B i)) 2 p := by
  have c := (det_moment moment (det_measurable mb)).mul_const (d:ℝ)⁻¹
  simpa only [removeLog,detAbs,div_eq_mul_inv] using c

omit [IsProbabilityMeasure p] in
theorem cost_second (mb : Measurable B) (inj : ∀ i, Function.Injective (B i))
    (moment : MatrixMoment p B) :
    MemLp (totalCost ∘ unitLetter B inj) 2 p := by
  have s := log_second mb moment
  obtain ⟨c,mc,dom⟩ := moment
  have h : MemLp (fun i => max 0 (height (B i))) 2 p := by
    have mh : Measurable (fun i => max 0 (height (B i))) := measurable_const.max mb.norm.log
    apply mc.norm.mono' mh.aestronglyMeasurable
    filter_upwards [dom] with i hi
    simp only [Real.norm_eq_abs,abs_of_nonneg (le_max_left (0:ℝ) (height (B i)))]
    exact max_le (abs_nonneg _) (hi.up.trans (le_abs_self _))
  exact (h.add s.norm).const_mul ((d:ℝ)+1)

end Critical.Returns
