import LogLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-! ### CountScales -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! A geometric majorant for the full error, including arbitrarily
small densities. No integrability hypothesis on the logarithm. -/

open MeasureTheory Real Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f : Ω → ℝ} {a C t : ℝ}

def change (f : Ω → ℝ) (t : ℝ) (n : ℕ) (x : Ω) :=
  cost (t+n) (f x) - cost t (f x)

def remainder (a C t : ℝ) := (4*C / (1-exp (-a))) * exp (-a*t)

lemma one_level (ha : 0 < a) (C t : ℝ) :
    remainder a C t = 4*C*exp (-a*t) + remainder a C (t+1) := by
  have h : 1-exp (-a) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
  unfold remainder
  rw [mul_add, mul_one, exp_add]
  field_simp
  ring

lemma rem_pos (ha : 0 < a) (hC : 0 ≤ C) (t : ℝ) :
    0 ≤ remainder a C t := by
  have h : 0 < 1-exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact mul_nonneg (div_nonneg (by linarith) h.le) (exp_pos _).le

omit [MeasurableSpace Ω] in
lemma approx (f : Ω → ℝ) (t : ℝ) (x : Ω) :
    ∀ᶠ n : ℕ in atTop, change f t n x = f x * log (f x) - cost t (f x) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (|log (f x)|-t)
  filter_upwards [eventually_ge_atTop n] with m hm
  have h : |log (f x)| ≤ t + m := by
    linarith [show (n:ℝ) ≤ m from Nat.cast_le.mpr hm]
  unfold change cost
  rw [clip_stable h]

namespace Profile

lemma int_change (p : Profile μ f a C) (ht : 0 ≤ t) (n : ℕ) :
    Integrable (change f t n) μ :=
  (p.int_cost (add_nonneg ht (Nat.cast_nonneg n))).sub (p.int_cost ht)

lemma accumulated (p : Profile μ f a C) (ht : 0 ≤ t) (n : ℕ) :
    (∫ x, ‖change f t n x‖ ∂μ) + remainder a C (t+n) ≤ remainder a C t := by
  induction n with
  | zero => simp [change]
  | succ n ih =>
    have hn := add_nonneg ht (Nat.cast_nonneg (α := ℝ) n)
    have h : ∀ x, change f t (n+1) x = change f t n x + step f (t+n) x := by
      intro x
      unfold change step
      rw [Nat.cast_succ, ← add_assoc]
      ring
    have h1 := p.int_change ht n
    have h2 := p.int_step hn
    have h3 : (∫ x, ‖change f t (n+1) x‖ ∂μ) ≤
        ∫ x, ‖change f t n x‖ + ‖step f (t+n) x‖ ∂μ := by
      refine integral_mono (p.int_change ht (n+1)).norm (h1.norm.add h2.norm) ?_
      intro x
      simp only [h]
      exact norm_add_le _ _
    rw [integral_add h1.norm h2.norm] at h3
    rw [Nat.cast_succ, ← add_assoc]
    linarith [one_level p.rate C (t+n), p.drift hn]

theorem log_error (p : Profile μ f a C) (ht : 0 ≤ t) :
    Integrable (fun x => f x * log (f x) - cost t (f x)) μ ∧
    (∫ x, ‖f x * log (f x) - cost t (f x)‖ ∂μ) ≤ remainder a C t := by
  let g (x : Ω) := f x * log (f x) - cost t (f x)
  have hlim : ∀ x, liminf (fun n => ‖change f t n x‖ₑ) atTop = ‖g x‖ₑ := by
    intro x
    exact (tendsto_const_nhds.congr' ((approx f t x).mono fun n hn =>
      congrArg (fun y : ℝ => ‖y‖ₑ) hn.symm)).liminf_eq
  have h : (∫⁻ x, ‖g x‖ₑ ∂μ) ≤ ENNReal.ofReal (remainder a C t) := by
    simp_rw [← hlim]
    refine (lintegral_liminf_le' (fun n =>
      (p.int_change ht n).aestronglyMeasurable.enorm)).trans ?_
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    refine Eventually.of_forall fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (p.int_change ht n)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
      (rem_pos p.rate p.bound (t+n))).trans (p.accumulated ht n))
  have hi : Integrable g μ := ⟨((p.meas.mul p.meas.log).aestronglyMeasurable.sub
      (p.int_cost ht).aestronglyMeasurable), h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi] at h
  exact (ENNReal.ofReal_le_ofReal_iff (rem_pos p.rate p.bound t)).mp h

end Profile

end Histogram
end

/-! ### CountLimit -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! Convergence on clipped logarithms suffices, even for a sequence
of unrelated measure spaces. The positive rate and constant are
common. -/

open MeasureTheory Real Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f : Ω → ℝ} {a C t : ℝ}

def entropy (μ : Measure Ω) (f : Ω → ℝ) := -∫ x, f x * log (f x) ∂μ

def clipped (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) := -∫ x, cost t (f x) ∂μ

namespace Profile

theorem integrable_log (p : Profile μ f a C) :
    Integrable (fun x => f x * log (f x)) μ := by
  have h := (p.log_error (le_refl 0)).1.add (p.int_cost (le_refl 0))
  simpa only [Pi.add_def, sub_add_cancel] using h

theorem truncate (p : Profile μ f a C) (ht : 0 ≤ t) :
    |entropy μ f - clipped μ f t| ≤ remainder a C t := by
  unfold entropy clipped
  rw [neg_sub_neg, abs_sub_comm, ← integral_sub p.integrable_log (p.int_cost ht)]
  exact abs_integral_le_integral_abs.trans (by
    simpa only [Real.norm_eq_abs] using (p.log_error ht).2)

theorem compare {g : Ω → ℝ} {a' C' : ℝ}
    (p : Profile μ f a C) (q : Profile μ g a' C') (ht : 0 ≤ t) :
    |clipped μ f t - clipped μ g t| ≤ (t+1) * ∫ x, |f x - g x| ∂μ := by
  unfold clipped
  rw [neg_sub_neg, abs_sub_comm, ← integral_sub (p.int_cost ht) (q.int_cost ht),
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((p.int_cost ht).sub (q.int_cost ht)).abs
    ((p.finite.sub q.finite).abs.const_mul (t+1)) fun x => ?_)
  exact cost_lipschitz ht (p.pos x) (q.pos x)

end Profile

lemma tends_zero (ha : 0 < a) (C : ℝ) :
    Tendsto (remainder a C) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const ha)
  unfold remainder
  simpa only [Function.comp_def, id_eq, remainder, neg_mul, mul_comm a,
    mul_zero] using h.const_mul (4*C/(1-exp (-a)))

variable {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
  {ν : ∀ n, Measure (A n)} {F : ∀ n, A n → ℝ}

theorem entropy_limit (p : ∀ n, Profile (ν n) (F n) a C)
    (L : ℝ → ℝ) {h : ℝ}
    (hclip : ∀ t, 0 ≤ t → Tendsto (fun n => clipped (ν n) (F n) t) atTop (𝓝 (L t)))
    (hfinal : Tendsto L atTop (𝓝 h)) :
    Tendsto (fun n => entropy (ν n) (F n)) atTop (𝓝 h) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := Metric.tendsto_nhds.mp (tends_zero (p 0).rate C) (ε/3) (by linarith)
  have hs := Metric.tendsto_nhds.mp hfinal (ε/3) (by linarith)
  obtain ⟨t,⟨ht0,ht1⟩,ht2⟩ := (((eventually_ge_atTop 0).and ht).and hs).exists
  filter_upwards [Metric.tendsto_nhds.mp (hclip t ht0) (ε/3) (by linarith)] with n hn
  rw [Real.dist_eq, sub_zero] at ht1
  rw [Real.dist_eq] at hn ht2 ⊢
  have h1 := (p n).truncate ht0
  have h2 := abs_sub_le (entropy (ν n) (F n)) (clipped (ν n) (F n) t) (L t)
  have h3 := abs_sub_le (entropy (ν n) (F n)) (L t) h
  linarith [le_abs_self (remainder a C t)]

end Histogram
end
