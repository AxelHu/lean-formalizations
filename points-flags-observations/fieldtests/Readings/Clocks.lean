import Readings.Sampling

/-! # Between logarithmic sample times -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Depths

variable {d ε δ u v t : ℝ} {p q : ℝ≥0∞}

/-- Bounds for a mass at logarithmic depth t. -/
def Bounds (d ε t : ℝ) (p : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (exp (-(d+ε)*t)) ≤ p ∧ p ≤ ENNReal.ofReal (exp (-(d-ε)*t))

theorem Bounds.relax (h : Bounds d δ t p) (ht : 0 ≤ t) (he : δ ≤ ε) :
    Bounds d ε t p := by
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) h.1
    exact mul_le_mul_of_nonneg_right (by linarith) ht
  · refine h.2.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (by linarith) ht

lemma Bounds.change {c : ℝ} {n : ℕ} (h : Bounds d ε (c*n) p)
    (hl : amount (δ*c) n * p ≤ q) (hu : amount (δ*c) n * q ≤ p) :
    Bounds d (ε+δ) (c*n) q := by
  have aux (a : ℝ) : ENNReal.ofReal (exp (-a*(c*n))) = amount (a*c) n := by
    unfold amount
    ring_nf
  unfold Bounds at h ⊢
  simp only [aux] at h ⊢
  constructor
  · have ht := (mul_le_mul_right h.1 (amount (δ*c) n)).trans hl
    rw [amount_mul,show δ*c+(d+ε)*c = (d+(ε+δ))*c by ring] at ht
    exact ht
  · have hv := mul_le_mul_right (hu.trans h.2) (amount (-(δ*c)) n)
    rw [← mul_assoc,amount_mul,neg_add_cancel,show amount 0 n = 1 by simp [amount],one_mul,
      amount_mul,show -(δ*c)+(d-ε)*c = (d-(ε+δ))*c by ring] at hv
    exact hv

theorem Bounds.logs (h : Bounds d ε t p) (ht : 0 < t) :
    0 < p ∧ p ≠ ∞ ∧ dist (log p.toReal / -t) d ≤ ε := by
  have h₁ : 0 < p := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le h.1
  have h₂ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
  have hp := ENNReal.toReal_pos h₁.ne' h₂
  have hl := Real.log_le_log (exp_pos _) ((ENNReal.ofReal_le_iff_le_toReal h₂).mp h.1)
  have hu := Real.log_le_log hp (ENNReal.toReal_le_of_le_ofReal (exp_pos _).le h.2)
  rw [log_exp] at hl hu
  refine ⟨h₁,h₂,?_⟩
  rw [Real.dist_eq,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff_of_neg (neg_lt_zero.mpr ht),
    div_le_iff_of_neg (neg_lt_zero.mpr ht)]
  constructor <;> linarith

end Depths

section Clock

/-- A list of logarithmic depths tending to infinity with sublinear
forward gaps. Repetitions and backward steps are allowed. -/
structure Times (w : ℕ → ℝ) : Prop where
  grows : Tendsto w atTop atTop
  steps : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, w (n+1) ≤ w n + η * w n

variable {w : ℕ → ℝ} {c η : ℝ}

theorem Times.crossing (h : Times w) (P : ℕ → Prop) (hP : ∀ᶠ n in atTop, P n) :
    ∀ᶠ t in atTop, ∃ n, P n ∧ w n ≤ t ∧ t < w (n+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_ge_atTop (w N)] with t ht
  by_contra he
  have hh (n : ℕ) (hn : N ≤ n) : w n ≤ t := by
    induction n,hn using Nat.le_induction with
    | base => exact ht
    | succ i hi ih => exact le_of_not_gt fun hf ↦ he ⟨i,hN i hi,ih,hf⟩
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop N).and (h.grows.eventually
    (eventually_gt_atTop t))).exists
  exact (not_lt_of_ge (hh n hn)) hg

theorem Times.uniform (hc : 0 < c) : Times (fun n : ℕ ↦ c * n) where
  grows := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  steps η hη := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/η))] with n hn
    have hh := (div_le_iff₀ hη).mp hn
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hh hc.le]

def Frequent (m : ℕ → ℕ) : Prop :=
  Times (fun n ↦ (m n : ℝ))

lemma Times.stretch (h : Times w) (hc : 0 < c) : Times (fun n ↦ c*w n) where
  grows := h.grows.const_mul_atTop hc
  steps η hη := by
    filter_upwards [h.steps η hη] with n hn
    linarith only [mul_le_mul_of_nonneg_left hn hc.le]

theorem Frequent.tendsto {m : ℕ → ℕ} (h : Frequent m) : Tendsto m atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro N
  filter_upwards [(show Times (fun n ↦ (m n : ℝ)) from h).grows.eventually
    (eventually_ge_atTop (N:ℝ))] with n hn
  exact_mod_cast hn

end Clock

section InBetween

variable {d ε δ u v t : ℝ} {p q : ℝ≥0∞}

variable {p₁ p₂ : ℝ≥0∞}

lemma adjacent (hδ : 0 < δ)
    (hu : u ≤ t) (hv : t ≤ v)
    (he : v ≤ u + δ / (|d|+δ+1) * u) :
    (d+δ)*v ≤ (d+(δ+δ))*t ∧ (d-(δ+δ))*t ≤ (d-δ)*u := by
  have ha : 0 < |d|+δ+1 := by positivity
  have hh : v-u ≤ δ / (|d|+δ+1)*t := by
    exact (sub_le_iff_le_add'.mpr he).trans
      (mul_le_mul_of_nonneg_left hu (div_pos hδ ha).le)
  have he' := (le_div_iff₀ ha).mp
    (show v-u ≤ δ*t / (|d|+δ+1) by rwa [div_mul_eq_mul_div] at hh)
  have hl : d+δ ≤ |d|+δ+1 := by linarith [le_abs_self d]
  have hi : d-δ ≤ |d|+δ+1 := by linarith [le_abs_self d]
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hv)
  have h₂ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hu)
  have h₃ := mul_nonneg (sub_nonneg.mpr hv) ha.le
  have h₄ := mul_nonneg (sub_nonneg.mpr hu) ha.le
  constructor <;> linarith only [he',h₁,h₂,h₃,h₄]

theorem interpolate (hδ : 0 < δ)
    (hu : u ≤ t) (hv : t ≤ v)
    (he : v ≤ u + δ / (|d|+δ+1) * u)
    (h₁ : Bounds d δ u p₁) (h₂ : Bounds d δ v p₂)
    (hl : p₂ ≤ p) (hr : p ≤ p₁) : Bounds d (δ+δ) t p := by
  obtain ⟨ha,hb⟩ := adjacent hδ hu hv he
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) (h₂.1.trans hl)
    linarith only [ha]
  · refine (hr.trans h₁.2).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    linarith only [hb]

end InBetween

end Readings
end
