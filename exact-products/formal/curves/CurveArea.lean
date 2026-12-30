import CurveShift

/-! The area bound needs length control in just one family of slices. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


def clock : Measure ℝ := volume.restrict time
instance : IsFiniteMeasure clock := by unfold clock time; infer_instance

theorem rectangle {A B : Set ℝ} [IsFiniteMeasure (volume.restrict A)]
    [IsFiniteMeasure (volume.restrict B)] (a : MeasurableSet A) (b : MeasurableSet B)
    {f : ℝ → ℝ → ℝ} (m : Measurable (Function.uncurry f)) {C : ℝ}
    (bound : ∀ s ∈ A, ∀ t ∈ B, |f s t| ≤ C) :
    Integrable (Function.uncurry f) ((volume.restrict A).prod (volume.restrict B)) := by
  apply Integrable.of_bound m.aestronglyMeasurable C
  have h : ∀ᵐ p ∂(volume.restrict A).prod (volume.restrict B), p ∈ A ×ˢ B := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (a.prod b)).mpr
    filter_upwards [ae_restrict_mem a] with s hs
    filter_upwards [ae_restrict_mem b] with t ht
    exact ⟨hs,ht⟩
  filter_upwards [h] with p hp
  exact bound _ hp.1 _ hp.2

def weight (g : Screen) (s t : ℝ) := |t-s| * g.f (t-s) (t^2-s^2)

variable (g : Screen)

theorem weight_int :
    Integrable (Function.uncurry (weight g)) (clock.prod clock) := by
  apply rectangle measurableSet_Icc measurableSet_Icc _ (C := 2)
  · intro s hs t ht
    dsimp [weight]
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (g.pos _ _))]
    refine (mul_le_of_le_one_right (abs_nonneg _) (g.le _ _)).trans (abs_le.mpr ?_)
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  · exact ((continuous_snd.sub continuous_fst).abs.measurable).mul
      (g.eval (by fun_prop) (by fun_prop))

theorem area_int :
    Integrable (Function.uncurry g.f) ((volume.restrict chord).prod (volume.restrict height)) :=
  bounded g.meas (fun x => g.pos x.1 x.2) (fun x => g.le x.1 x.2)

/-- A change of variables using two ordinary one-variable substitutions. -/
theorem weighted_chord :
    (∫ s in time, ∫ t in time, weight g s t) ≤ (1/2:ℝ)*g.area := by
  let F (s d : ℝ) := |d| * g.f d (2*d*s+d^2)
  have m : Measurable (Function.uncurry F) :=
    continuous_snd.abs.measurable.mul (g.eval measurable_snd (by fun_prop))
  have i : Integrable (Function.uncurry F)
      ((volume.restrict time).prod (volume.restrict chord)) := by
    apply rectangle measurableSet_Icc measurableSet_Icc m (C := 2)
    intro s _ d hd
    dsimp [F]
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (g.pos _ _))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (g.le _ _)).trans (abs_le.mpr hd)
  calc
    _ ≤ ∫ s in time, ∫ d in chord, F s d := by
      exact setIntegral_mono_on (weight_int g).integral_prod_left i.integral_prod_left
        measurableSet_Icc fun _ hs => move_time g hs
    _ = ∫ d in chord, ∫ s in time, F s d := integral_integral_swap i
    _ ≤ ∫ d in chord, (1/2:ℝ) * ∫ e in height, g.f d e :=
      setIntegral_mono_on i.integral_prod_right
        ((area_int g).integral_prod_left.const_mul _) measurableSet_Icc
        (fun _ hd => move_height g hd)
    _ = _ := integral_const_mul _ _

def Screen.Thin (u : ℝ) :=
    (∀ e ∈ height, (∫ d in chord, g.f d e) ≤ u) ∨
    (∀ d ∈ chord, (∫ e in height, g.f d e) ≤ u)

theorem thin_area {u : ℝ} (hu : 0 ≤ u) (h : g.Thin u) : g.area ≤ 24*u := by
  unfold Screen.area
  rcases h with cols | rows
  · rw [integral_integral_swap (area_int g)]
    calc
      _ ≤ ∫ _ in height, u := setIntegral_mono_on (area_int g).integral_prod_right
        (integrable_const _) measurableSet_Icc cols
      _ = _ := by rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]; norm_num
  · calc
      _ ≤ ∫ _ in chord, u := setIntegral_mono_on (area_int g).integral_prod_left
        (integrable_const _) measurableSet_Icc rows
      _ ≤ _ := by
        rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
        norm_num
        linarith

end FlagRecovery.Curve
