import DivergenceProbes
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Continuous KL probes and passage to a limit of two laws -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.PositionTail
namespace LocalTest.Masked

section Clamp

namespace Probe

def clip (K x : ℝ) := max (-K) (min K x)

theorem clip_le {K : ℝ} (hk : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_nonpos.mpr hk |>.trans hk) (min_le_left _ _)⟩

theorem clip_error {K x : ℝ} (hx : |x| ≤ K) (y : ℝ) :
    |x - clip K y| ≤ |x - y| := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  apply abs_sub_le_iff.mpr
  constructor
  · by_cases e : K ≤ y
    · have h : clip K y = K := by
        rw [clip,min_eq_left e,max_eq_right (by linarith)]
      rw [h]
      exact (sub_nonpos.mpr h2).trans (abs_nonneg _)
    apply le_trans _ (le_abs_self _)
    rw [clip,min_eq_right (le_of_not_ge e)]
    exact sub_le_sub_left (le_max_right _ _) _
  by_cases e : y ≤ -K
  · have h : clip K y = -K := max_eq_left ((min_le_right _ _).trans e)
    rw [h]
    exact (sub_nonpos.mpr h1).trans (abs_nonneg _)
  apply le_trans _ (abs_sub_le_iff.mp (le_refl |x-y|)).2
  exact sub_le_sub_right (max_le (le_of_not_ge e) (min_le_right _ _)) _

theorem exp_error {K x y : ℝ} (hy : |y| ≤ K) :
    exp y - exp x ≤ exp K * |x-y| := by
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,show y + (x-y) = x by ring] at ht
  calc
    _ ≤ exp y * (-(x-y)) := by linarith
    _ ≤ exp y * |x-y| := mul_le_mul_of_nonneg_left (neg_le_abs _) (exp_pos y).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_abs_self y |>.trans hy)) (abs_nonneg _)

variable {S : Type*} [MeasurableSpace S] {f : S → ℝ}
    (P : Measure S) [IsFiniteMeasure P] {K : ℝ}

lemma bounded (hf : Measurable f) (hb : ∀ x, |f x| ≤ K) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun x => by simpa using hb x)

lemma bounded_exp (hf : Measurable f) (hb : ∀ x, |f x| ≤ K) :
    Integrable (fun x => exp (f x)) P :=
  bounded _ hf.exp fun x => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hb x))

end Probe

end Clamp

section Dual

namespace Probe
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {P Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {b : ℝ}

def Upper (P Q : Measure S) (b : ℝ) : Prop :=
  ∀ f : S → ℝ, Continuous f → ∀ K : ℝ, (∀ x, |f x| ≤ K) →
    (∫ x, f x ∂P) + 1 ≤ b + ∫ x, exp (f x) ∂Q

/-- A single bounded continuous test can approximate the variational
cost under both laws. Clipping the continuous approximation avoids
any integrability assumption on exponentials of the likelihood. -/
theorem Upper.div_le (h : Upper P Q b) : klDiv P Q ≤ ENNReal.ofReal b := by
  apply KLTest.Bounds.div_le
  intro f hf K hk
  obtain ⟨x0,_⟩ := (ae_of_all P fun _ => True.intro).exists
  have hK := (abs_nonneg _).trans (hk x0)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (1 + exp K)
  have hp : 0 < 1 + exp K := by positivity
  obtain ⟨u,hu,hu'⟩ := (bounded (P+Q) hf hk).exists_boundedContinuous_integral_sub_le
    (show 0 < δ from div_pos hε hp)
  let g := fun x => clip K (u x)
  have hg : Continuous g := continuous_const.max (continuous_const.min u.continuous)
  have hb (x) : |g x| ≤ K := clip_le hK _
  let e := fun x => ‖f x - u x‖
  have hi : Integrable e (P+Q) := ((bounded _ hf hk).sub hu').norm
  have he : 0 ≤ᶠ[ae (P+Q)] e := ae_of_all _ fun _ => norm_nonneg _
  have h1 := (integral_mono_measure (Measure.le_add_right (le_refl P)) he hi).trans hu
  have h2 := (integral_mono_measure (Measure.le_add_left (le_refl Q)) he hi).trans hu
  have hx : (∫ x, f x ∂P) - (∫ x, g x ∂P) ≤ δ := by
    have a := bounded P hf hk
    have c := bounded P hg.measurable hb
    rw [← integral_sub a c]
    apply le_trans _ h1
    apply integral_mono (a.sub c) (hi.mono_measure (Measure.le_add_right le_rfl))
    intro x
    exact (le_abs_self _).trans (clip_error (hk x) (u x))
  have hy : (∫ x, exp (g x) ∂Q) - (∫ x, exp (f x) ∂Q) ≤ exp K * δ := by
    have a := bounded_exp Q hg.measurable hb
    have c := bounded_exp Q hf hk
    rw [← integral_sub a c]
    apply le_trans _ (mul_le_mul_of_nonneg_left h2 (exp_pos K).le)
    rw [← integral_const_mul]
    apply integral_mono (a.sub c) ((hi.mono_measure (Measure.le_add_left le_rfl)).const_mul (exp K))
    intro x
    exact (exp_error (x := f x) (hb x)).trans
      (mul_le_mul_of_nonneg_left (clip_error (hk x) (u x)) (exp_pos _).le)
  have H : (1+exp K) * δ = ε := mul_div_cancel₀ _ hp.ne'
  linarith only [h g hg K hb,hx,hy,H]

end Probe

end Dual

section Weak

namespace Probe

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {u : Ω → S} {v : Ω' → S} {U : ℕ → Ω → S} {V : ℕ → Ω' → S}

omit [SecondCountableTopology S] in
lemma integral_converges (hu : Measurable u) (hU : ∀ n, Measurable (U n))
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => U n w) atTop (𝓝 (u w)))
    {f : S → ℝ} (hf : Continuous f) {K : ℝ} (hk : ∀ x, |f x| ≤ K) :
    Tendsto (fun n => ∫ x, f x ∂μ.map (U n)) atTop (𝓝 (∫ x, f x ∂μ.map u)) := by
  simp only [integral_map (hU _).aemeasurable hf.aestronglyMeasurable,
    integral_map hu.aemeasurable hf.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (hf.measurable.comp (hU n)).aestronglyMeasurable) (integrable_const _)
  · exact fun n => ae_of_all _ fun w => by simpa using hk (U n w)
  filter_upwards [h] with w hw
  exact (hf.tendsto _).comp hw

/-- An upper bound on divergence is closed under two separate a.s. couplings.
In particular the two limiting laws need not be mutually absolutely continuous. -/
theorem closed {b : ℝ} (hb : 0 ≤ b)
    (hu : Measurable u) (hU : ∀ n, Measurable (U n))
    (hv : Measurable v) (hV : ∀ n, Measurable (V n))
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => U n w) atTop (𝓝 (u w)))
    (k : ∀ᵐ w ∂ν, Tendsto (fun n => V n w) atTop (𝓝 (v w)))
    (hd : ∀ n, klDiv (μ.map (U n)) (ν.map (V n)) ≤ ENNReal.ofReal b) :
    klDiv (μ.map u) (ν.map v) ≤ ENNReal.ofReal b := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hu.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) hv.aemeasurable
  apply Upper.div_le
  intro f hf K hk
  have h1 := integral_converges hu hU h hf hk
  have h2 := integral_converges hv hV k (f := fun x => exp (f x)) (Real.continuous_exp.comp hf) (K := exp K) fun x => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hk x))
  apply le_of_tendsto_of_tendsto (h1.add_const 1) (h2.const_add b)
  refine Eventually.of_forall fun n => ?_
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hU n).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) (hV n).aemeasurable
  exact KLTest.upper hb (hd n) f hf.measurable K hk

end Probe

end Weak

end LocalTest.Masked
end
