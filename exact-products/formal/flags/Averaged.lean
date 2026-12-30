import TwoScale

/-! The averaged collision estimate for independent conditional inputs.
The escape hypothesis is tested separately for each pair of frequencies
and each reference point. No measurability of a choice of bad tubes
across these parameters is needed. -/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Filter Function

variable {A S Q : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Q]
  {μ : Measure S} {ν : Measure Q} {ρ : Measure A}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

def majorant (μ : Measure S) (ν : Measure Q) (X Y : S → ℝ) (P R : A → Q → ℝ)
    (t : A) : ℝ :=
  4 * ∫ w, square (μ.prod ν) (combined X Y P R t w) ∂freqLaw

theorem majorizes {I : Type*} {l : Finset I} {C : I → Set (S × Q)}
    {X Y : S → ℝ} {P R : A → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R)) (t : A)
    (h : Rectangles (fun z => X z.1 + P t z.2) (fun z => Y z.1 + R t z.2) l C) :
    ∑ k ∈ l, (μ.prod ν).real (C k) ^ 2 ≤ majorant μ ν X Y P R t := by
  have m : Measurable (fun z : S × Q => (t,z.2)) :=
    measurable_const.prodMk measurable_snd
  exact collision ((hx.comp measurable_fst).add (hp.comp m))
    ((hy.comp measurable_fst).add (hr.comp m)) h

theorem combined_factors {X Y : S → ℝ} {P R : A → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R)) (t : A) (w : Frequencies) :
    square (μ.prod ν) (combined X Y P R t w) =
      base μ X Y w.1 w.2 * square ν (shiftedPhase P R w.1 w.2 t) := by
  have f : Measurable (phase X Y w.1 w.2) :=
    (hx.const_mul _).add (hy.const_mul _)
  have g : Measurable (shiftedPhase P R w.1 w.2 t) :=
    (moving_meas hp hr w.1 w.2).comp (measurable_const.prodMk measurable_id)
  unfold base
  rw [← convolution f g]
  congr 1
  funext z
  dsimp only [combined, shiftedPhase, phase]
  ring

theorem majorant_int {X Y : S → ℝ} {P R : A → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R)) :
    Integrable (majorant μ ν X Y P R) ρ := by
  have i := square_int (μ := μ.prod ν) (ρ := ρ.prod freqLaw) (combined_meas hx hy hp hr)
  exact i.integral_prod_left.const_mul 4

theorem energy_identity {X Y : S → ℝ} {P R : A → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R)) :
    (∫ t, majorant μ ν X Y P R t ∂ρ) =
      4 * ∫ u, ∫ v, base μ X Y u v * response ν ρ P R u v ∂samples ∂samples := by
  let f := fun t w => square (μ.prod ν) (combined X Y P R t w)
  have i : Integrable (uncurry f) (ρ.prod freqLaw) := square_int (combined_meas hx hy hp hr)
  change (∫ t, 4 * (∫ w, f t w ∂freqLaw) ∂ρ) = _
  have ib : Integrable (fun w => ∫ t, f t w ∂ρ) freqLaw := i.integral_prod_right
  rw [integral_const_mul, integral_integral_swap i, integral_prod _ ib]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with v
  rw [response, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  exact combined_factors hx hy hp hr t (u,v)

/-- X and Y have already been rescaled by their two mesh lengths.
If the small-frequency window is |u| ≤ s, the two costs are respectively
2*s*b from vertical mass and (e+c)*a from horizontal mass and oscillation.
The same majorant bounds every finite family of disjoint mesh rectangles. -/
theorem two_scale_energy {X Y : S → ℝ} {P R : A → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R))
    {a b s e c : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b) (sp : 0 ≤ s) (ep : 0 ≤ e) (cp : 0 ≤ c)
    (first : IntervalMass μ X a) (second : IntervalMass μ Y b)
    (hm : μ.real univ ≤ 1) (hn : ν.real univ ≤ 1) (hd : ρ.real univ ≤ 1)
    (escape : ∀ u ∉ lowBand s, ∀ v : Sample, ∀ y : Q, ∃ E : Set Q,
      MeasurableSet E ∧ ν.real E ≤ e ∧
      ∀ x ∉ E, kernel ρ (shiftedPhase P R u v) y x ≤ c) :
    (∫ t, majorant μ ν X Y P R t ∂ρ) ≤ 192 * (2*s*b + (e+c)*a) := by
  rw [energy_identity hx hy hp hr]
  linarith only [separated hx hy hp hr ap bp sp ep cp first second hm hn hd escape]

end FlagRecovery.Energy
