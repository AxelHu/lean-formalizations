import Coded.Forecast

/-! # Stationary differences and bounded probes -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section Coboundary

section Transfer

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y₁ : Ω → Y}
    {u : Y → ℝ} {Z : Ω → ℝ}

/-- The transfer function need not be integrable. Cut off at the
*second* endpoint, where the error from truncating has the right sign. -/
theorem stationary_difference (hX : Measurable X) (hY : Measurable Y₁)
    (hs : P.map X = P.map Y₁) (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (hi : Integrable Z P) (h : ∀ᵐ w ∂P, u (X w) - u (Y₁ w) ≤ Z w) :
    0 ≤ ∫ w, Z w ∂P := by
  let E (n : ℕ) := {w | u (Y₁ w) < n}
  have he (n) : MeasurableSet (E n) :=
    measurableSet_lt (hu.comp hY) measurable_const
  have ht : Tendsto (fun n => ∫ w, (E n).indicator Z w ∂P) atTop (𝓝 (∫ w, Z w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => ‖Z w‖)
      (fun n => (hi.indicator (he n)).aestronglyMeasurable) hi.norm
    · exact fun n => ae_of_all _ fun w => norm_indicator_le_norm_self _ _
    apply ae_of_all
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (u (Y₁ w)))] with n hw
    exact (indicator_of_mem (show w ∈ E n from hw) Z).symm
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  let v := fun y => min (u y) (n : ℝ)
  have hv : Measurable v := hu.min measurable_const
  have hb y : |v y| ≤ (n:ℝ) := by
    rw [abs_of_nonneg (le_min (hn _) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hx : Integrable (fun w => v (X w)) P := Probe.bounded P (hv.comp hX) (fun w => hb (X w))
  have hy : Integrable (fun w => v (Y₁ w)) P := Probe.bounded P (hv.comp hY) (fun w => hb (Y₁ w))
  have hid : (∫ w, v (X w) - v (Y₁ w) ∂P) = 0 := by
    rw [integral_sub hx hy, ← integral_map hX.aemeasurable hv.aestronglyMeasurable,
      ← integral_map hY.aemeasurable hv.aestronglyMeasurable, hs, sub_self]
  rw [← hid]
  apply integral_mono_ae (hx.sub hy) (hi.indicator (he n))
  filter_upwards [h] with w hw
  change v (X w) - v (Y₁ w) ≤ _
  by_cases h' : w ∈ E n
  · rw [indicator_of_mem h', show v (Y₁ w) = u (Y₁ w) from min_eq_left (le_of_lt h')]
    exact (sub_le_sub (min_le_left _ _) le_rfl).trans hw
  rw [indicator_of_notMem h', show v (Y₁ w) = n from min_eq_right (not_lt.mp h')]
  exact sub_nonpos.mpr (min_le_right _ _)

end Transfer

end Coboundary

section LogTransfer

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y₁ : Ω → Y}
    {u : Y → ℝ} {Z W : Ω → ℝ}

/-- An exponential comparison in which the coboundary is never
integrated on its own. The test on the right lives on the same space. -/
theorem stationary_exp (hX : Measurable X) (hY : Measurable Y₁)
    (hs : P.map X = P.map Y₁) (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (hi : Integrable Z P) (hw : Integrable W P) (hp : ∀ z, 0 ≤ W z)
    (h : (∫⁻ w, ENNReal.ofReal (exp (Z w + (u (X w) - u (Y₁ w)))) ∂P) ≤
      ∫⁻ w, ENNReal.ofReal (W w) ∂P) :
    (∫ w, Z w ∂P) + 1 ≤ ∫ w, W w ∂P := by
  let H := fun w => exp (Z w + (u (X w) - u (Y₁ w)))
  have hb : 0 ≤ᶠ[ae P] H := ae_of_all _ fun _ => (exp_pos _).le
  have hm : AEStronglyMeasurable H P :=
    (hi.aemeasurable.add ((hu.comp hX).sub (hu.comp hY)).aemeasurable).exp.aestronglyMeasurable
  have hiH : Integrable H P := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm hb).mp
    exact ne_top_of_le_ne_top ((lintegral_ofReal_ne_top_iff_integrable
      hw.aestronglyMeasurable (ae_of_all _ hp)).mpr hw) h
  have he : (∫ w, H w ∂P) ≤ ∫ w, W w ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae hb hm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hw.aestronglyMeasurable]
    exact ENNReal.toReal_mono ((lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable
      (ae_of_all _ hp)).mpr hw) h
  apply le_trans _ he
  have hc := stationary_difference hX hY hs hu hn
    ((hiH.sub hi).sub (integrable_const (1:ℝ))) (ae_of_all _ fun w => by
      change u (X w) - u (Y₁ w) ≤ H w - Z w - 1
      unfold H
      linarith only [Real.add_one_le_exp (Z w + (u (X w) - u (Y₁ w)))])
  simp only [Pi.sub_apply] at hc
  rw [integral_sub (f := fun w => H w - Z w) (hiH.sub hi) (integrable_const (1:ℝ)),integral_sub hiH hi,
    integral_const,probReal_univ,one_smul] at hc
  linarith

end LogTransfer

section Erosion

variable {S : Type*} [MetricSpace S] {f : S → ℝ} {K r : ℝ}

def lower (f : S → ℝ) (r : ℝ) (x : S) := sInf (f '' ball x r)

theorem low_bdd (hk : ∀ z, |f z| ≤ K) (x : S) (r : ℝ) : BddBelow (f '' ball x r) := by
  refine ⟨-K,?_⟩
  rintro _ ⟨z,_,rfl⟩
  exact (abs_le.mp (hk z)).1

theorem lower_le (hk : ∀ z, |f z| ≤ K) {x y : S} (h : dist y x < r) :
    lower f r x ≤ f y :=
  csInf_le (low_bdd hk _ _) ⟨y,h,rfl⟩

theorem lower_bounded (hk : ∀ z, |f z| ≤ K) (hr : 0 < r) (x : S) :
    |lower f r x| ≤ K := by
  apply abs_le.mpr
  refine ⟨le_csInf ((nonempty_ball.mpr hr).image f) ?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact (abs_le.mp (hk z)).1
  exact (lower_le hk (by simpa only [dist_self] using hr : dist x x < r)).trans (abs_le.mp (hk x)).2

/-- No measurability of the optimizer is needed. -/
theorem lower_measurable [MeasurableSpace S] [OpensMeasurableSpace S]
    (hk : ∀ z, |f z| ≤ K) (hr : 0 < r) : Measurable (lower f r) := by
  apply measurable_of_Iio
  intro b
  apply IsOpen.measurableSet
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨_,⟨z,hz,rfl⟩,ht⟩ := (csInf_lt_iff (low_bdd hk x r)
    ((nonempty_ball.mpr hr).image f)).mp hx
  refine ⟨ball z r,?_,isOpen_ball,mem_ball_comm.mp hz⟩
  intro w hw
  exact lt_of_le_of_lt (lower_le hk (mem_ball_comm.mp hw)) ht

theorem lower_tendsto (hf : Continuous f) (hk : ∀ z, |f z| ≤ K) (x : S)
    {ρ : ℕ → ℝ} (hp : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => lower f (ρ n) x) atTop (𝓝 (f x)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ((hf.tendsto x) (lt_mem_nhds ha'))
    filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with n hn
    refine lt_of_lt_of_le ha (le_csInf ((nonempty_ball.mpr (hp n)).image f) ?_)
    rintro _ ⟨z,hz,rfl⟩
    exact le_of_lt (show a < f z from h (ball_subset_ball hn.le hz))
  intro b hb
  exact Eventually.of_forall fun n =>
    lt_of_le_of_lt (lower_le hk (by simpa only [dist_self] using hp n : dist x x < ρ n)) hb

end Erosion

end LocalTest.Masked.Thickness
end
