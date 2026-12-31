import Paired.Stationarity
import Paired.Tilt

/-! # One fixed block gives a power bound -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Truncate

variable {d β t D R S v y k : ℝ}

def cut (d β t r : ℝ) := (d/max t r)^β

lemma cut_nn (hd : 0 < d) (ht : 0 < t) (β R : ℝ) :
    0 ≤ cut d β t R := Real.rpow_nonneg (div_nonneg hd.le
      (le_trans ht.le (le_max_left t R))) β

lemma cut_le (hd : 0 < d) (ht : 0 < t) (hβ : 0 < β) (R : ℝ) :
    cut d β t R ≤ (d/t)^β :=
  Real.rpow_le_rpow (div_nonneg hd.le (ht.le.trans (le_max_left _ _)))
    (div_le_div_of_nonneg_left hd.le ht (le_max_left _ _)) hβ.le

lemma cut_pull (hd : 0 < d) (ht : 0 < t) (hβ : 0 < β)
    (hD : 1 ≤ D) (h : S ≤ D*R) :
    cut d β t R ^ 2 ≤ D^(2*β) * cut d β t S ^ 2 := by
  have h₁ := ht.trans_le (le_max_left t R)
  have h₂ := ht.trans_le (le_max_left t S)
  have h₃ := zero_lt_one.trans_le hD
  have hm : max t S ≤ D*max t R := max_le
    ((le_max_left t R).trans (le_mul_of_one_le_left h₁.le hD))
    (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h₃.le))
  have hu : d / max t R ≤ D * (d / max t S) := by
    rw [← mul_div_assoc,div_le_div_iff₀ h₁ h₂]
    linarith [mul_le_mul_of_nonneg_left hm hd.le]
  have hp := Real.rpow_le_rpow (div_nonneg hd.le h₁.le) hu hβ.le
  rw [Real.mul_rpow h₃.le (div_nonneg hd.le h₂.le)] at hp
  have hx := pow_le_pow_left₀ (cut_nn hd ht β R) hp 2
  rw [mul_pow,← Real.rpow_mul_natCast,mul_comm β] at hx
  · norm_num at hx
    exact hx
  · exact h₃.le

lemma cut_move {c : ℝ} (r : Rate c k) (hd : 0 < d) (ht : 0 < t) (hβ : 0 < β)
    (hD : 1 ≤ D) (h : S ≤ D*R) (hv : 0 < v) (hy : 0 < y)
    (G H : Prop) (pass : G → ¬H → d ≤ R) :
    y * cut d β t R ^ 2 ≤ (√y)^2 +
      (discount c k * (y / save k H) / v) *
      ((D^(2*β) * save k G / discount c k) * (v * cut d β t S ^ 2)) := by
  have hm := r.first
  have hH := r.save_pos H
  have hG := r.save_pos G
  have hpow := Real.rpow_nonneg (zero_le_one.trans hD) (2*β)
  rw [Real.sq_sqrt hy.le]
  by_cases hs : d ≤ R
  · have hx : cut d β t R ≤ 1 := by
      apply Real.rpow_le_one (div_nonneg hd.le (ht.le.trans (le_max_left _ _))) _ hβ.le
      exact (div_le_one (ht.trans_le (le_max_left _ _))).mpr (hs.trans (le_max_right _ _))
    refine le_add_of_le_of_nonneg (mul_le_of_le_one_right hy.le
      (pow_le_one₀ (cut_nn hd ht β R) hx)) (by positivity)
  have he : save k H ≤ save k G := by
    by_cases hg : G
    · have hh : H := by_contra fun hn ↦ hs (pass hg hn)
      simp [save,hg,hh]
    · rw [show save k G = 1 by simp [save,hg]]
      exact r.save_le H
  have hge : 1 ≤ save k G / save k H := (one_le_div hH).mpr he
  refine le_add_of_nonneg_of_le hy.le ((mul_le_mul_of_nonneg_left
    (cut_pull hd ht hβ hD h) hy.le).trans ?_)
  apply (le_mul_of_one_le_right (by positivity) hge).trans
  exact le_of_eq (by field_simp)

end Truncate

section Scale

variable {d β t : ℝ} {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    {μ : Measure X} {R : J × X → ℝ}

structure Scale (μ : Measure X) where
  V : X → ℝ
  big : ∀ x, 1 ≤ V x
  meas : Measurable V
  finite : Integrable V μ

namespace Scale
variable (σ : Scale μ)

lemma pos (x : X) : 0 < σ.V x := zero_lt_one.trans_le (σ.big x)

lemma integrable_root : Integrable (fun x ↦ √(σ.V x)) μ := by
  refine σ.finite.mono' (Real.continuous_sqrt.measurable.comp σ.meas).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_left (σ.pos x).le,sq]
  exact le_mul_of_one_le_right (σ.pos x).le (σ.big x)

def truncated (hm : Measurable R) (hd : 0 < d) (ht : 0 < t) (hβ : 0 < β) :
    Profile μ J where
  value jx := σ.V jx.2 * cut d β t (R jx)^2
  size x := √(σ.V x) * (d/t)^β
  meas := (σ.meas.comp measurable_snd).mul
    (((measurable_const.div (measurable_const.max hm)).pow_const β).pow_const (2:ℕ))
  pos j x := mul_nonneg (σ.pos x).le (sq_nonneg _)
  nn x := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_nonneg hd.le ht.le) _)
  guard j x := by
    dsimp only
    rw [mul_pow,Real.sq_sqrt (σ.pos _).le]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cut_nn hd ht _ _) (cut_le hd ht hβ _) _) (σ.pos x).le
  finite := σ.integrable_root.mul_const _

theorem small [IsProbabilityMeasure μ] (hm : Measurable R)
    (hd : 0 < d) (ht : 0 < t) (hβ : 0 < β) (j : J) {K : ℝ}
    (h : (∫ x, √((σ.truncated hm hd ht hβ).value (j,x)) ∂μ) ≤ K) :
    μ.real {x | R (j,x) ≤ t} ≤ K * (t/d)^β := by
  let U := σ.truncated hm hd ht hβ
  let E := {x | R (j,x) ≤ t}
  have he : MeasurableSet E := measurableSet_le
    (hm.comp (measurable_const.prodMk measurable_id)) measurable_const
  have hg : Integrable (fun x ↦ √(U.value (j,x))) μ := by
    have hh := U.gauge_finite (Family.single μ j)
    have h₁ : U.gauge (Family.single μ j) = fun x ↦ √(U.value (j,x)) := by
      funext x
      simp [Profile.gauge,Profile.avg,Profile.cell,Family.single]
    rwa [h₁] at hh
  have hb : μ.real E * (d/t)^β ≤ K := by
    rw [← smul_eq_mul,← integral_indicator_const _ he]
    refine (integral_mono ((integrable_const _).indicator he) hg ?_).trans h
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      change (d/t)^β ≤ √(σ.V x * cut d β t (R (j,x))^2)
      rw [Real.sqrt_mul (σ.pos x).le,Real.sqrt_sq (cut_nn hd ht _ _),
        cut,max_eq_left (show R (j,x) ≤ t from hx)]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (σ.big x))
    · rw [Set.indicator_of_notMem hx]
      exact Real.sqrt_nonneg _
  have hc : 0 < (d/t)^β := by positivity
  rw [show t/d = (d/t)⁻¹ by rw [inv_div],Real.inv_rpow (div_pos hd ht).le,
    ← div_eq_mul_inv,le_div_iff₀ hc]
  exact hb

end Scale

end Scale

section Control

variable {W : Type u} {X J : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace J]
    {p : Measure W} {μ : Measure X}
    {c k e L a C β t : ℝ} {R : J × X → ℝ} {Y : X → ℝ}

/-- Input information that is fixed before choosing the block. -/
structure Drift (μ : Measure X) (Y : X → ℝ) : Prop where
  meas : Measurable Y
  nn : ∀ x, 0 ≤ Y x
  finite : Integrable Y μ

/-- Information from one block, which may depend on the radius L.
Approximation is required only on the bounded input region. -/
structure Block (p : Measure W) (μ : Measure X) (R : J × X → ℝ) (Y : X → ℝ)
    (a C c L : ℝ) where
  step : W × X → X
  law : MeasurePreserving step (p.prod μ) μ
  input : ∀ x, Integrable (fun w ↦ Y (step (w,x))) p
  drift : ∀ x, (∫ w, Y (step (w,x)) ∂p) ≤ C + a*Y x
  read : Reading p J c
  cost : W → ℝ
  meas : Measurable cost
  one : ∀ w, 1 ≤ cost w
  moment : ∃ s : ℝ, 0 < s ∧ Integrable (fun w ↦ cost w ^ s) p
  pull : ∀ j w x, R (read.update (j,w),x) ≤ cost w * R (j,step (w,x))
  err : X → Set W
  event : ∀ x, MeasurableSet (err x)
  rare : ∀ x, Y x ≤ L → p.real (err x) ≤ c/8
  d : ℝ
  pos : 0 < d
  hit : ∀ j w x, (j,w) ∈ read.good → w ∉ err x → d ≤ R (j,step (w,x))

def Drift.scale [IsProbabilityMeasure μ] (s : Drift μ Y) (he : 0 < e) : Scale μ where
  V x := 1 + e*Y x
  big x := le_add_of_nonneg_right (mul_nonneg he.le (s.nn x))
  meas := measurable_const.add (measurable_const.mul s.meas)
  finite := (integrable_const _).add (s.finite.const_mul e)

namespace Block
variable (h : Block p μ R Y a C c L)

def back (k e : ℝ) (u : W × X) :=
  discount c k * burden (fun w ↦ Y (h.step (w,u.2))) (h.err u.2) k e u.1 /
    (1 + e*Y u.2)

variable (s : Drift μ Y) (r : Tune a C c k e L)
include s r
lemma back_nn (w : W) (x : X) : 0 ≤ h.back k e (w,x) := by
  have hp := burden_nn r (h.err x) (Y := fun w ↦ Y (h.step (w,x))) (fun _ ↦ s.nn _) w
  exact div_nonneg (mul_nonneg r.toRate.first.le hp)
    (add_nonneg zero_le_one (mul_nonneg r.size.le (s.nn x)))

variable [IsProbabilityMeasure p]

lemma back_finite (x : X) : Integrable (fun w ↦ h.back k e (w,x)) p :=
  ((burden_finite r (h.event x) (fun _ ↦ s.nn _) (h.input x)).const_mul (discount c k)).div_const
    (1 + e*Y x)

lemma back_bound (hC : 0 ≤ C) (x : X) :
    (∫ w, h.back k e (w,x) ∂p) ≤ ratio c k ^ 2 := by
  simp only [back,integral_div,integral_const_mul,r.toRate.rate_sq]
  have hv : 0 < 1 + e*Y x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.size.le (s.nn _))
  rw [div_le_iff₀ hv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (burden_bound r hC (h.event x) (s.nn _)
    (fun w ↦ s.nn _) (h.input x) (h.drift x) (h.rare x)) r.toRate.first.le

end Block

end Control

section BlockLaw

variable {W : Type u} {X J : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace J]
    {p : Measure W} {μ : Measure X}
    {c k e L a C β t : ℝ} {R : J × X → ℝ} {Y : X → ℝ}

    [IsProbabilityMeasure μ] [IsProbabilityMeasure p]

/-- Power nonconcentration on every scale, uniformly over the given probes. -/
def Power (μ : Measure X) (R : J × X → ℝ) : Prop :=
  ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ j t, 0 < t → μ.real {x | R (j,x) ≤ t} ≤ K * t^β

namespace Block
variable (h : Block p μ R Y a C c L) (s : Drift μ Y) (r : Tune a C c k e L)

def rule (hC : 0 ≤ C) (hm : Measurable R) (ht : 0 < t) (hβ : 0 < β)
    (hi : Integrable (fun w ↦ h.cost w ^ (2*β)) p)
    (hu : (∫ w, h.cost w ^ (2*β) ∂p) ≤ 1 + k*c/2) :
    Rule p ((s.scale r.size).truncated hm h.pos ht hβ) (ratio c k) where
  step := h.step
  law := h.law
  f := h.read.front r.toRate _ (h.meas.pow_const _) hi (fun w ↦
    Real.one_le_rpow (h.one w) (by positivity)) hu
  base x := √((s.scale r.size).V x)
  base_nn _ := Real.sqrt_nonneg _
  base_fin := (s.scale r.size).integrable_root
  B := h.back k e
  nn := h.back_nn s r
  finite := h.back_finite s r
  budget := h.back_bound s r hC
  move j w x := cut_move r.toRate h.pos ht hβ (h.one w) (h.pull j w x)
    ((s.scale r.size).pos x) ((s.scale r.size).pos (h.step (w,x)))
    ((j,w) ∈ h.read.good) (w ∈ h.err x) (h.hit j w x)

include h s r in
theorem power (hC : 0 ≤ C) (hm : Measurable R) : Power μ R := by
  obtain ⟨b,hb,hb'⟩ := h.moment
  have hc : 0 < k*c/2 := half_pos (mul_pos r.pos r.cpos)
  obtain ⟨β,hβ,hi,hu⟩ := fractional h.meas h.one hb hb' hc
  let σ := s.scale r.size
  let K := (∫ x, √(σ.V x) ∂μ)/(1-ratio c k)
  have hK : 0 ≤ K := div_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
    (sub_nonneg.mpr r.toRate.better.le)
  have hd : 0 < h.d ^ β := Real.rpow_pos_of_pos h.pos _
  refine ⟨β,1+K/h.d^β,hβ,by positivity,fun j t ht ↦ ?_⟩
  have hg := (h.rule s r hC hm ht hβ hi hu).paired_bound r.toRate.ratio_pos r.toRate.better j
  have hx : μ.real {x | R (j,x) ≤ t} ≤ K * (t/h.d)^β :=
    σ.small hm h.pos ht hβ j hg
  rw [Real.div_rpow ht.le h.pos.le] at hx
  apply hx.trans
  calc
    _ = K / h.d^β * t^β := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg ht.le _)

end Block

end BlockLaw

end Paired
end
