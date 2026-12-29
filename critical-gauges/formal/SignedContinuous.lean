import SignedWords

/-! Continuity holds across all paths since the sign is locally
constant on invertible products. -/
noncomputable section
open MeasureTheory Filter Topology Module
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Selected.Spectral Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ}

theorem raw_cont (n : ℕ) :
    Continuous (fun x : ℕ → UnitsOf d => raw (readWord x n)) := by
  change Continuous (fun x => prefixMap (Subtype.val : UnitsOf d → Endo d) x n)
  induction n with
  | zero => simp only [prefix_zero];exact continuous_const
  | succ n ih =>
    simp only [prefix_succ]
    exact ih.mul (continuous_subtype_val.comp (continuous_apply n))

theorem lift_cont (hd : 0 < d) (n : ℕ) :
    Continuous (fun x => liftWord hd (readWord x n)) := by
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  let f := fun y : ℕ → UnitsOf d => raw (readWord y n)
  have c : Continuous f := raw_cont n
  have det : Continuous (fun y => (f y).det) := ContinuousLinearMap.continuous_det.comp c
  rcases (abs_pos.mp (determinant_positive (raw_inj (readWord x n)))).lt_or_gt with neg|pos
  · apply (continuousAt_const (y := (1 : SLg (Fin d)).val)).congr
    filter_upwards [det.continuousAt.eventually (gt_mem_nhds neg)] with y hy
    change (raw (readWord y n)).det < 0 at hy
    simp only [Function.comp_apply,liftWord,dif_neg hy.not_gt]
  · have nz : |(f x).det| ≠ 0 := (abs_pos.mpr pos.ne').ne'
    have h : ContinuousAt (fun y => removeLog (f y)) x :=
      (det.continuousAt.abs.log nz).div_const _
    have v : ContinuousAt (fun y => neutral (f y)) x :=
      (Real.continuous_exp.continuousAt.comp h.neg).smul c.continuousAt
    apply (coord_linear.continuousAt.comp v).congr
    filter_upwards [det.continuousAt.eventually (lt_mem_nhds pos)] with y hy
    change 0 < (raw (readWord y n)).det at hy
    simp only [Function.comp_apply,liftWord,dif_pos hy]
    rfl

end Critical.Returns
