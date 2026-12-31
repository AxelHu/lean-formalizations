import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Squared profiles and weighted probe families -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Square

variable {W : Type*} [MeasurableSpace W] {p : Measure W}

lemma roots {r a b x : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ r^2 + a * b) : √x - r ≤ √a * √b := by
  apply sub_le_iff_le_add.mpr
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [add_sq,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  linarith [show 0 ≤ 2*(√a*√b)*r by positivity]

lemma cross {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*u*v*(√a*√b) ≤ u^2*a+v^2*b := by
  have h := sq_nonneg (u * √a - v * √b)
  rw [sub_sq,mul_pow,mul_pow v,Real.sq_sqrt ha,Real.sq_sqrt hb] at h
  linarith

/-- Only the residual has to contract. The mean of the first term is
preserved when integrated against a stationary law. -/
theorem step_mean {F G B H : W → ℝ} {q : ℝ}
    (hq : 0 < q) (hf : Integrable F p) (hg : Integrable G p)
    (hb : Integrable B p) (hh : Integrable H p) (hB : ∀ w, 0 ≤ B w)
    (hH : ∀ w, 0 ≤ H w) (h : (∫ w, B w ∂p) ≤ q^2)
    (hu : ∀ᵐ w ∂p, F w - G w ≤ √(B w) * √(H w)) :
    (∫ w, F w ∂p) ≤ (∫ w, G w ∂p) + q * √(∫ w, H w ∂p) := by
  let t := ∫ w, (F w - G w) ∂p
  apply sub_le_iff_le_add'.mp
  rw [← integral_sub hf hg]
  change t ≤ _
  by_cases ht : t ≤ 0
  · exact ht.trans (by positivity)
  have ht' : 0 < t := not_le.mp ht
  have hr : 2*t*q^2*t ≤ t^2*(∫ w, B w ∂p)+(q^2)^2*(∫ w, H w ∂p) := by
    conv_lhs => rhs; unfold t
    rw [← integral_const_mul (2*t*q^2),← integral_const_mul (t^2) B,
      ← integral_const_mul ((q^2)^2) H,
      ← integral_add (hb.const_mul _) (hh.const_mul _)]
    apply integral_mono_ae ((hf.sub hg).const_mul _)
      ((hb.const_mul _).add (hh.const_mul _))
    filter_upwards [hu] with w hw
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans (cross (hB w) (hH w))
  have hv : q^2*t^2 ≤ q^2*(q^2*(∫ w, H w ∂p)) := by
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  have hh₀ : 0 ≤ ∫ w, H w ∂p := integral_nonneg hH
  apply (sq_le_sq₀ ht'.le (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hh₀]
  exact le_of_mul_le_mul_left hv (sq_pos_of_pos hq)

end Square

section Family

variable {W S : Type u} {J : Type*} [MeasurableSpace W] [MeasurableSpace S] [MeasurableSpace J]
    {p : Measure W} {τ : Measure S}

/-- Weighted probes on an arbitrary probability space. -/
structure Family (τ : Measure S) (J : Type*) [MeasurableSpace J] where
  probe : S → J
  wt : S → ℝ
  meas : Measurable probe
  weight : Measurable wt
  nn : ∀ s, 0 ≤ wt s
  finite : Integrable wt τ
  budget : (∫ s, wt s ∂τ) ≤ 1

/-- A normalized multiplier for the forward reading of a block. -/
structure Front (p : Measure W) (J : Type*) [MeasurableSpace J] where
  pull : J × W → J
  A : J × W → ℝ
  meas : Measurable pull
  tilt : Measurable A
  nn : ∀ j w, 0 ≤ A (j,w)
  finite : ∀ j, Integrable (fun w ↦ A (j,w)) p
  budget : ∀ j, (∫ w, A (j,w) ∂p) ≤ 1

namespace Family
variable (r : Family τ J) (f : Front p J)

def evolve (sw : S × W) := r.wt sw.1 * f.A (r.probe sw.1,sw.2)

lemma evolve_nn (sw : S × W) : 0 ≤ r.evolve f sw := mul_nonneg (r.nn _) (f.nn _ _)

lemma evolve_meas : Measurable (r.evolve f) :=
  (r.weight.comp measurable_fst).mul
    (f.tilt.comp ((r.meas.comp measurable_fst).prodMk measurable_snd))

lemma evolve_row (s : S) : Integrable (fun w ↦ r.evolve f (s,w)) p :=
  (f.finite (r.probe s)).const_mul (r.wt s)

lemma evolve_le (s : S) : (∫ w, r.evolve f (s,w) ∂p) ≤ r.wt s := by
  simp only [evolve,integral_const_mul]
  exact mul_le_of_le_one_right (r.nn _) (f.budget _)

variable [IsProbabilityMeasure p]

lemma evolve_finite : Integrable (r.evolve f) (τ.prod p) := by
  apply (integrable_prod_iff (r.evolve_meas f).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (r.evolve_row f),r.finite.mono'
    ((r.evolve_meas f).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_⟩
  filter_upwards with s
  simp only [Real.norm_eq_abs,abs_of_nonneg (r.evolve_nn f _)]
  rw [abs_of_nonneg (integral_nonneg fun w ↦ r.evolve_nn f (s,w))]
  exact r.evolve_le f s

def expand [SFinite τ] : Family (τ.prod p) J where
  probe sw := f.pull (r.probe sw.1,sw.2)
  wt := r.evolve f
  meas := f.meas.comp ((r.meas.comp measurable_fst).prodMk measurable_snd)
  weight := r.evolve_meas f
  nn := r.evolve_nn f
  finite := r.evolve_finite f
  budget := by
    rw [integral_prod _ (r.evolve_finite f)]
    exact (integral_mono (r.evolve_finite f).integral_prod_left
      r.finite (r.evolve_le f)).trans r.budget

def single (τ : Measure S) [IsProbabilityMeasure τ] (j : J) : Family τ J where
  probe _ := j
  wt _ := 1
  meas := measurable_const
  weight := measurable_const
  nn _ := zero_le_one
  finite := integrable_const _
  budget := by simp

end Family

end Family

section Energy

variable {S : Type u} {J X : Type*} [MeasurableSpace S] [MeasurableSpace J] [MeasurableSpace X]
    {τ : Measure S} {μ : Measure X}

structure Profile (μ : Measure X) (J : Type*) [MeasurableSpace J] where
  value : J × X → ℝ
  size : X → ℝ
  meas : Measurable value
  pos : ∀ j x, 0 ≤ value (j,x)
  nn : ∀ x, 0 ≤ size x
  guard : ∀ j x, value (j,x) ≤ (size x)^2
  finite : Integrable size μ

namespace Profile
variable (U : Profile μ J) (r : Family τ J)

def cell (x : X) (s : S) := r.wt s * U.value (r.probe s,x)

def avg (x : X) := ∫ s, U.cell r x s ∂τ

def gauge (x : X) := √(U.avg r x)

lemma cell_nn (x : X) (s : S) : 0 ≤ U.cell r x s := mul_nonneg (r.nn _) (U.pos _ _)

lemma cell_meas : Measurable (fun t : S × X ↦ U.cell r t.2 t.1) :=
  (r.weight.comp measurable_fst).mul
    (U.meas.comp ((r.meas.comp measurable_fst).prodMk measurable_snd))

lemma cell_finite (x : X) : Integrable (U.cell r x) τ := by
  have hm : Measurable (U.cell r x) :=
    (U.cell_meas r).comp (measurable_id.prodMk measurable_const)
  refine (r.finite.mul_const (U.size x ^ 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (U.cell_nn r x s)]
  exact mul_le_mul_of_nonneg_left (U.guard _ x) (r.nn s)

lemma avg_nn (x : X) : 0 ≤ U.avg r x := integral_nonneg (U.cell_nn r x)

lemma avg_bound (x : X) : U.avg r x ≤ U.size x ^ 2 := by
  calc
    _ ≤ ∫ s, r.wt s * U.size x ^ 2 ∂τ :=
      integral_mono (U.cell_finite r x) (r.finite.mul_const _) fun s ↦
        mul_le_mul_of_nonneg_left (U.guard _ x) (r.nn s)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_of_le_one_left (sq_nonneg _) r.budget

lemma gauge_le (x : X) : U.gauge r x ≤ U.size x :=
  (Real.sqrt_le_left (U.nn _)).mpr (U.avg_bound r x)

variable [SFinite τ]

lemma gauge_meas : Measurable (U.gauge r) :=
  Real.continuous_sqrt.measurable.comp
    ((U.cell_meas r).stronglyMeasurable.integral_prod_left' (μ := τ)).measurable

lemma gauge_finite : Integrable (U.gauge r) μ :=
  U.finite.mono' (U.gauge_meas r).aestronglyMeasurable (ae_of_all _ fun x ↦
    by rw [Real.norm_of_nonneg (show 0 ≤ U.gauge r x from Real.sqrt_nonneg _)]
       exact U.gauge_le r x)

end Profile

end Energy

end Paired
end
