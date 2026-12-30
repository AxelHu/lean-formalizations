import Posterior
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
Posterior comparison on an arbitrary measurable space. Neither an atomic
word distribution nor a finite grid partition is needed. All logarithms
in this file are natural. The finite-entropy condition is explicit.
-/

noncomputable section
namespace FlagRecovery.Posterior
open Real MeasureTheory Set InformationTheory Filter
open scoped Topology ENNReal

variable {T : Type*} [MeasurableSpace T]
variable {μ ν : Measure T} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem event (finite : klDiv μ ν ≠ ∞) (A : Set T) (u : ℝ) :
    u * μ.real A ≤ (klDiv μ ν).toReal + exp u * ν.real A := by
  obtain ⟨ac, hi⟩ := klDiv_ne_top_iff.mp finite
  have ik := (integrable_klFun_rnDeriv_iff ac).mpr hi
  let r := fun x => (μ.rnDeriv ν x).toReal
  have ir : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have pos : ∀ x, 0 ≤ r x := fun _ => ENNReal.toReal_nonneg
  have test : (∫ x in A, u * r x ∂ν) ≤
      ∫ x in A, klFun (r x) + exp u ∂ν := by
    apply integral_mono ((ir.const_mul u).integrableOn)
      (ik.add (integrable_const (exp u))).integrableOn
    intro x
    have h := variational (pos x) zero_le_one (fun _ => one_pos) u
    simp only [rent, div_one, mul_one] at h
    change u * r x ≤ klFun (r x) + exp u
    rw [klFun_apply]
    linarith only [h]
  rw [integral_const_mul, integral_add ik.integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul, mul_comm _ (exp u)] at test
  have u1 := setIntegral_le_integral (s := A) ik
    (Eventually.of_forall fun x => klFun_nonneg (pos x))
  rw [toReal_klDiv_eq_integral_klFun ac, ← Measure.setIntegral_toReal_rnDeriv ac A]
  exact test.trans (add_le_add u1 le_rfl)

/-- A sublinear relative entropy precludes positive probability against
an exponentially rare rival event, even for changing sample spaces of
a common measurable type and without independence between observations. -/
theorem rare_event {P Q : ℕ → Measure T} [∀ n, IsFiniteMeasure (P n)]
    [∀ n, IsFiniteMeasure (Q n)] (E : ℕ → Set T) {a : ℝ} (ap : 0 < a)
    (finite : ∀ᶠ n in atTop, klDiv (P n) (Q n) ≠ ∞)
    (small : Tendsto (fun n : ℕ => (klDiv (P n) (Q n)).toReal / (n:ℝ)) atTop (𝓝 0))
    (rare : ∀ᶠ n in atTop, (Q n).real (E n) ≤ exp (-(a * n))) :
    Tendsto (fun n => (P n).real (E n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ((klDiv (P n) (Q n)).toReal / (n:ℝ) +
       1 / (n:ℝ)) / a) atTop (𝓝 0) := by
    simpa using (small.add tendsto_one_div_atTop_nhds_zero_nat).div_const a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [finite, rare, eventually_gt_atTop 0] with n hf hr hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have h := event hf (E n) (a * n)
  have b : exp (a * n) * (Q n).real (E n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, exp_zero]
  rw [le_div_iff₀ ap, ← add_div, le_div_iff₀ np]
  nlinarith only [h, b]

end FlagRecovery.Posterior
