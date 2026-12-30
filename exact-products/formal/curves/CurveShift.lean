import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Two samples of a quadratic displacement. The factor |t-s| makes
the change of variables harmless, including on the diagonal. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter

abbrev time := Icc (0:ℝ) 2
abbrev chord := Icc (-2:ℝ) 2
abbrev height := Icc (-12:ℝ) 12

structure Screen where
  f : ℝ → ℝ → ℝ
  meas : Measurable (Function.uncurry f)
  pos : ∀ a b, 0 ≤ f a b
  le : ∀ a b, f a b ≤ 1

def Screen.area (g : Screen) :=
  ∫ d in chord, ∫ e in height, g.f d e

variable {Ω : Type*} [MeasurableSpace Ω]

theorem bounded {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (m : Measurable f) {C : ℝ} (lo : ∀ x, 0 ≤ f x)
    (hi : ∀ x, f x ≤ C) : Integrable f μ := by
  exact Integrable.of_bound m.aestronglyMeasurable C <| Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (lo x)]
    exact hi x

theorem Screen.eval (g : Screen) {x y : Ω → ℝ} (a : Measurable x)
    (b : Measurable y) : Measurable (fun w => g.f (x w) (y w)) :=
  g.meas.comp (a.prodMk b)

variable (g : Screen)

theorem move_time {s : ℝ} (hs : s ∈ time) :
    (∫ t in time, |t-s| * g.f (t-s) (t^2-s^2)) ≤
    ∫ d in chord, |d| * g.f d (2*d*s+d^2) := by
  let F (d : ℝ) := |d| * g.f d (2*d*s+d^2)
  have m : Measurable F :=
    (continuous_abs.measurable).mul (g.eval measurable_id (by fun_prop))
  have hi : IntegrableOn F chord := by
    apply (integrable_const (2:ℝ)).mono' m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
    dsimp [F]
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (g.pos _ _))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (g.le _ _)).trans (abs_le.mpr hd)
  have sub : Ioc (0-s) (2-s) ⊆ chord := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2,hs.1,hs.2]
  calc
    _ = ∫ t in time, F (t-s) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp [F]
      rw [show 2*(t-s)*s+(t-s)^2=t^2-s^2 by ring]
    _ = ∫ d in Ioc (0-s) (2-s), F d := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
          intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_of_le (by linarith)]
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun d =>
      mul_nonneg (abs_nonneg _) (g.pos _ _)) (Eventually.of_forall fun _ => @sub _)

theorem move_height {d : ℝ} (hd : d ∈ chord) :
    (∫ s in time, |d| * g.f d (2*d*s+d^2)) ≤
    (1/2:ℝ) * ∫ e in height, g.f d e := by
  have hi : IntegrableOn (g.f d) height :=
    bounded (g.eval measurable_const measurable_id) (g.pos d) (g.le d)
  have pos : 0 ≤ ∫ e in height, g.f d e := integral_nonneg (g.pos d)
  by_cases z : d = 0
  · simp [z] at pos ⊢
    exact pos
  have a : |d| ≤ 2 := abs_le.mpr hd
  have u : d^2 ≤ 4 := by nlinarith [sq_le_sq.mpr (show |d| ≤ |(2:ℝ)| by simpa using a)]
  have inc : uIoc (2*d*0+d^2) (2*d*2+d^2) ⊆ height := by
    intro x hx
    change x ∈ Ioc (min _ _) (max _ _) at hx
    exact ⟨(le_min (by nlinarith [hd.1]) (by nlinarith [hd.1])).trans hx.1.le,
      hx.2.trans (max_le (by linarith) (by linarith [hd.2]))⟩
  have e := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (μ := volume) (f := g.f d) (a := 2*d*0+d^2) (b := 2*d*2+d^2)
  simp only [Real.norm_eq_abs,abs_of_nonneg (g.pos d _)] at e
  have h := e.trans (setIntegral_mono_set hi (Eventually.of_forall (g.pos d))
    (Eventually.of_forall fun _ => @inc _))
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
    intervalIntegral.integral_comp_mul_add (g.f d) (by positivity : 2*d ≠ 0),smul_eq_mul]
  generalize (∫ x in (2*d*0+d^2)..(2*d*2+d^2), g.f d x) = H at h ⊢
  calc
    _ ≤ |d| * |(2*d)⁻¹ * H| := mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    _ = (1/2:ℝ) * |H| := by
      rw [abs_mul,abs_inv,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

end FlagRecovery.Curve
