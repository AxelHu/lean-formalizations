import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! ### CountClip -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! A Lipschitz truncation of x log x on the whole positive half line. -/

open Real

def clip (t v : ℝ) := max (min v t) (-t)

def cost (t x : ℝ) := x * clip t (log x)

variable {t x y : ℝ}

lemma clip_bound (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ t :=
  abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

lemma clip_stable (hx : |x| ≤ t) : clip t x = x := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  rw [clip, min_eq_left hb, max_eq_left ha]

lemma clip_small (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ |x| := by
  rcases le_total |x| t with h|h
  · rw [clip_stable h]
  · exact (clip_bound ht x).trans h

lemma clip_order (t : ℝ) (h : y ≤ x) :
    0 ≤ clip t x - clip t y ∧ clip t x - clip t y ≤ x - y := by
  refine ⟨sub_nonneg.mpr (max_le_max (min_le_min h le_rfl) le_rfl), ?_⟩
  have hm : min x t - min y t ≤ x - y := by
    rcases le_total y t with ha|ha
    · rw [min_eq_left ha]
      linarith [min_le_left x t]
    · rw [min_eq_right ha, min_eq_right (ha.trans h)]
      linarith
  unfold clip
  rw [sub_le_iff_le_add]
  have hv := le_max_left (min y t) (-t)
  have hw := le_max_right (min y t) (-t)
  exact max_le (by linarith) (by linarith)

lemma clip_step (ht : 0 ≤ t) (x : ℝ) :
    |clip (t+1) x - clip t x| ≤ 1 := by
  by_cases h : |x| ≤ t
  · rw [clip_stable h, clip_stable (show |x| ≤ t+1 by linarith)]
    simp
  rcases le_total 0 x with ha|ha
  · rw [abs_of_nonneg ha] at h
    have h1 : clip t x = t := by
      rw [clip, min_eq_right (by linarith : t ≤ x), max_eq_left (by linarith : -t ≤ t)]
    rw [h1]
    have h2 := (abs_le.mp (clip_bound (by linarith : 0 ≤ t+1) x)).2
    have h3 : t ≤ clip (t+1) x := le_max_of_le_left (le_min (by linarith) (by linarith))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos ha] at h
    have h1 : clip t x = -t := by
      rw [clip, max_eq_right ((min_le_left x t).trans (by linarith))]
    rw [h1]
    have h2 := (abs_le.mp (clip_bound (by linarith : 0 ≤ t+1) x)).1
    have h3 : clip (t+1) x ≤ -t := max_le ((min_le_left x _).trans (by linarith))
      (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma cost_bound (ht : 0 ≤ t) (hx : 0 ≤ x) : |cost t x| ≤ t*x := by
  rw [cost, abs_mul, abs_of_nonneg hx, mul_comm t]
  exact mul_le_mul_of_nonneg_left (clip_bound ht _) hx

lemma cost_order (ht : 0 ≤ t) (hy : 0 ≤ y) (h : y ≤ x) :
    |cost t x - cost t y| ≤ (t+1)*(x-y) := by
  have main : y * |clip t (log x) - clip t (log y)| ≤ x-y := by
    rcases hy.eq_or_lt with hh|hh
    · rw [← hh, zero_mul]
      exact sub_nonneg.mpr (hh.trans_le h)
    have hx := hh.trans_le h
    obtain ⟨ha,hb⟩ := clip_order t (log_le_log hh h)
    rw [abs_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left hb hy).trans ?_
    rw [← log_div hx.ne' hh.ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hh)) hy).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ hh.ne', mul_one]
  rw [show cost t x - cost t y =
    (x-y) * clip t (log x) + y * (clip t (log x) - clip t (log y)) by unfold cost; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h), abs_mul, abs_of_nonneg hy]
  nlinarith [mul_le_mul_of_nonneg_left (clip_bound ht (log x)) (sub_nonneg.mpr h)]

theorem cost_lipschitz (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |cost t x - cost t y| ≤ (t+1)*|x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact cost_order ht hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact cost_order ht hy h

end Histogram
end

/-! ### CountDrift -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! A density has approximations of bounded height and little mass
outside regions of controlled volume. Both the sampling space and
the reference measure can change with the observation scale. -/

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f : Ω → ℝ} {a C : ℝ}

structure Profile (μ : Measure Ω) (f : Ω → ℝ) (a C : ℝ) : Prop where
  rate : 0 < a
  bound : 0 ≤ C
  pos : ∀ x, 0 ≤ f x
  meas : Measurable f
  finite : Integrable f μ
  refresh : ∀ t : ℝ, 0 ≤ t → ∃ g : Ω → ℝ, Integrable g μ ∧
    (∀ x, g x ≤ exp t / 2) ∧
    (∫ x, |f x - g x| ∂μ) ≤ C * exp (-a*t)
  region : ∀ t : ℝ, 0 ≤ t → ∃ b m : Ω → ℝ, Integrable b μ ∧ Integrable m μ ∧
    (∀ x, 0 ≤ b x ∧ 0 ≤ m x ∧ (1 ≤ b x ∨ f x ≤ m x)) ∧
    (∫ x, b x ∂μ) ≤ C * exp (t-a*t) ∧ (∫ x, m x ∂μ) ≤ C * exp (-a*t)

def step (f : Ω → ℝ) (t : ℝ) (x : Ω) := cost (t+1) (f x) - cost t (f x)

lemma one_step {t x y b m : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : y ≤ exp t / 2)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hout : 1 ≤ b ∨ x ≤ m) :
    |cost (t+1) x - cost t x| ≤ 2 * |x-y| + (exp (-t)*b + m) := by
  have hh : 0 ≤ exp (-t)*b := mul_nonneg (exp_pos _).le hb
  have hn := abs_nonneg (x-y)
  have hs : |cost (t+1) x - cost t x| ≤ x := by
    unfold cost
    rw [← mul_sub, abs_mul, abs_of_nonneg hx]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (clip_step ht (log x)) hx
  rcases hx.eq_or_lt with he|hp
  · linarith
  by_cases h : |log x| ≤ t
  · unfold cost
    rw [clip_stable h, clip_stable (show |log x| ≤ t+1 by linarith), sub_self, abs_zero]
    linarith
  apply hs.trans
  rw [abs_le, not_and_or, not_le, not_le] at h
  rcases h with ha|ha
  · have h1 := Real.exp_lt_exp.mpr ha
    rw [exp_log hp] at h1
    rcases hout with h2|h2
    · linarith [mul_le_mul_of_nonneg_left h2 (exp_pos (-t)).le]
    · linarith
  · have h1 := Real.exp_lt_exp.mpr ha
    rw [exp_log hp] at h1
    linarith [le_abs_self (x-y)]

namespace Profile

theorem int_cost (p : Profile μ f a C) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => cost t (f x)) μ := by
  refine (p.finite.const_mul t).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (p.meas.mul ((p.meas.log.min measurable_const).max
      measurable_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact cost_bound ht (p.pos x)

lemma int_step (p : Profile μ f a C) {t : ℝ} (ht : 0 ≤ t) : Integrable (step f t) μ :=
  (p.int_cost (show 0 ≤ t+1 by linarith)).sub (p.int_cost ht)

theorem drift (p : Profile μ f a C) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ‖step f t x‖ ∂μ) ≤ 4*C*exp (-a*t) := by
  obtain ⟨g,hg,hy,h1⟩ := p.refresh t ht
  obtain ⟨b,m,hb,hm,hout,h2,h3⟩ := p.region t ht
  have hi := (p.finite.sub hg).abs.const_mul (2:ℝ)
  have hj := (hb.const_mul (exp (-t))).add hm
  refine (integral_mono (p.int_step ht).norm (hi.add hj) fun x => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact one_step ht (p.pos x) (hy x) (hout x).1 (hout x).2.1 (hout x).2.2
  · have hh' : Integrable (fun x => exp (-t) * b x + m x) μ := hj
    simp only [Pi.add_apply]
    rw [integral_add hi hh', integral_add (hb.const_mul _) hm, integral_const_mul,
        integral_const_mul]
    simp only [Pi.sub_apply]
    have hh := mul_le_mul_of_nonneg_left h2 (exp_pos (-t)).le
    rw [← mul_assoc, mul_comm (exp (-t)) C, mul_assoc, ← exp_add,
      show -t+(t-a*t) = -a*t by ring] at hh
    linarith

end Profile

end Histogram
end
