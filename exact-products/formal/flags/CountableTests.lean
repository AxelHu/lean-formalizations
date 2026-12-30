import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
One path can choose its own countable record after seeing all the tests.
The penalty is the record weight. There is no independence hypothesis
and the tests at different depths need not agree.
-/

noncomputable section
namespace FlagRecovery.Test
open MeasureTheory Filter Function Real
open scoped ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform first moment gives a subexponential upper bound almost surely.
The bound need not be one. -/
theorem subexp {M : ℕ → Ω → ℝ≥0∞}
    (meas : ∀ n, Measurable (M n)) {C : ℝ≥0∞} (finite : C ≠ ∞)
    (bound : ∀ n, (∫⁻ x, M n x ∂μ) ≤ C) {a : ℝ} (ap : 0 < a) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, M n x < ENNReal.ofReal (exp (a * n)) := by
  let t := ENNReal.ofReal (exp a)
  have large : 1 < t := ENNReal.one_lt_ofReal.mpr (Real.one_lt_exp_iff.mpr ap)
  have pos : t ≠ 0 := (zero_lt_one.trans large).ne'
  let E (n : ℕ) := {x | t^n ≤ M n x}
  have major (n : ℕ) : μ (E n) ≤ (t⁻¹)^n * C := by
    have may := meas_ge_le_lintegral_div (μ := μ) ((meas n).aemeasurable)
      (pow_ne_zero n pos) (ENNReal.pow_ne_top (by simp [t]))
    rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow] at may
    exact may.trans (mul_le_mul_of_nonneg_left (bound n) (zero_le _))
  have sum : (∑' n, μ (E n)) < ∞ := by
    refine (ENNReal.tsum_le_tsum major).trans_lt ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr large)).ne') finite |>.lt_top
  filter_upwards [ae_eventually_notMem sum.ne] with x hx
  filter_upwards [hx] with n hn
  rw [mul_comm a, Real.exp_nat_mul, ENNReal.ofReal_pow (exp_pos a).le]
  exact lt_of_not_ge hn

variable [Countable I]

def mix (p : I → ℝ≥0∞) (L : I → Ω → ℝ≥0∞) (x : Ω) : ℝ≥0∞ :=
  ∑' i, p i * L i x

theorem integral_mix {p : I → ℝ≥0∞} {L : I → Ω → ℝ≥0∞}
    (hm : ∀ i, Measurable (L i)) (fair : ∀ i, (∫⁻ x, L i x ∂μ) ≤ 1)
    {C : ℝ≥0∞} (weights : ∑' i, p i ≤ C) :
    (∫⁻ x, mix p L x ∂μ) ≤ C := by
  let F (i : I) (x : Ω) := p i * L i x
  have hi (i : I) : Measurable (F i) := (hm i).const_mul _
  unfold mix
  rw [lintegral_tsum (f := F) (fun i => (hi i).aemeasurable)]
  refine (ENNReal.tsum_le_tsum ?_).trans weights
  intro i
  unfold F
  rw [lintegral_const_mul _ (hm i)]
  exact (mul_le_mul_of_nonneg_left (fair i) (zero_le _)).trans_eq (mul_one _)

/-- The bound is simultaneous over all choices of the label, even those
made with complete knowledge of the trajectory. -/
theorem all_labels {p : ℕ → I → ℝ≥0∞} {L : ℕ → I → Ω → ℝ≥0∞}
    (hm : ∀ n i, Measurable (L n i))
    (fair : ∀ n i, (∫⁻ x, L n i x ∂μ) ≤ 1)
    {C : ℝ≥0∞} (finite : C ≠ ∞) (weights : ∀ n, ∑' i, p n i ≤ C) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ i, p n i * L n i x < ENNReal.ofReal (exp (ε * n)) := by
  let M (n : ℕ) := mix (p n) (L n)
  have hm' (n : ℕ) : Measurable (M n) :=
    Measurable.ennreal_tsum fun i => (hm n i).const_mul _
  have hi (n : ℕ) : (∫⁻ x, M n x ∂μ) ≤ C := integral_mix (hm n) (fair n) (weights n)
  have all (k : ℕ) := subexp hm' finite hi
    (a := 1 / ((k:ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr all] with x hx
  intro ε pos
  obtain ⟨k, small⟩ := exists_nat_one_div_lt pos
  filter_upwards [hx k] with n hn
  intro i
  have h : p n i * L n i x ≤ M n x := ENNReal.le_tsum (f := fun j => p n j * L n j x) i
  exact (h.trans_lt hn).trans_le (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg _))))

end FlagRecovery.Test
