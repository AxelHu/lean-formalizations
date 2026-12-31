import Tempo.Endpoint

/-! # Pair correlations and arbitrary measurable weights -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Wave

variable {t a b : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def wave (t a : ℝ) : ℂ := Complex.exp (↑(t*a) * Complex.I)

lemma wave_unit (t a : ℝ) : ‖wave t a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_add (t a b : ℝ) : wave t (a+b) = wave t a * wave t b := by
  simp only [wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_diff (t a b : ℝ) : ‖wave t a - wave t b‖ ≤ 2 := by
  simpa [wave_unit,one_add_one_eq_two] using norm_sub_le (wave t a) (wave t b)

lemma wave_lip (t a b : ℝ) : ‖wave t a-wave t b‖ ≤ 2 * |t| * |a-b| := by
  let z := (↑(t*(a-b)) : ℂ) * Complex.I
  have hz : ‖z‖ = |t| * |a-b| := by
    unfold z
    rw [norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,Complex.norm_I,mul_one]
  rw [mul_assoc,← hz]
  by_cases h : ‖z‖ ≤ 1
  · have he : wave t a-wave t b = (Complex.exp z - 1) * wave t b := by
      change _ = (wave t (a-b) - 1) * _
      rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
    rw [he,norm_mul,wave_unit,mul_one]
    exact Complex.norm_exp_sub_one_le h
  exact (wave_diff t a b).trans (le_mul_of_one_le_right two_pos.le (le_of_not_ge h))

@[fun_prop] lemma wave_meas (t : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x ↦ wave t (f x) := by
  unfold wave
  fun_prop

lemma const_int {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : X → F} (hf : Measurable f) (h : ∀ x, ‖f x‖ ≤ a) :
    Integrable f μ :=
  (integrable_const a).mono' hf.aestronglyMeasurable (ae_of_all _ h)

lemma norm_mean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (μ : Measure X) [IsProbabilityMeasure μ] (h : ∀ x, ‖f x‖ ≤ a) :
    ‖∫ x, f x ∂μ‖ ≤ a := by
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := μ) (f := f) (ae_of_all _ h)

lemma wave_average {f : X → ℝ} (hf : Measurable f) (t : ℝ) :
    |∫ w, Real.cos (t*f w) ∂μ| + |∫ w, Real.sin (t*f w) ∂μ| ≤
      2*‖∫ w, wave t (f w) ∂μ‖ := by
  have hi : Integrable (fun w ↦ wave t (f w)) μ :=
    const_int (wave_meas t hf) (fun _ ↦ (wave_unit ..).le)
  let z := ∫ w, wave t (f w) ∂μ
  have h₁ : (∫ w, (wave t (f w)).re ∂μ) = z.re := integral_re hi
  have h₂ : (∫ w, (wave t (f w)).im ∂μ) = z.im := integral_im hi
  simp only [wave,Complex.exp_ofReal_mul_I_re] at h₁
  simp only [wave,Complex.exp_ofReal_mul_I_im] at h₂
  rw [h₁,h₂,two_mul]
  exact add_le_add (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

end Wave

section Variance

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {p : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {K : W → X → ℂ} {u r : ℝ} {b : W → ℂ}

lemma mean_square {f : X → ℝ} (hi : Integrable f μ)
    (hj : Integrable (fun x ↦ (f x)^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have h₁ : Integrable (fun x ↦ 2*a*f x) μ := hi.const_mul (2*a)
  have h₂ := integrable_const (μ := μ) (a^2)
  have he : (∫ x, 2*a*f x ∂μ) ≤ ∫ x, (f x)^2 + a^2 ∂μ :=
    integral_mono h₁ (hj.add h₂) (fun x ↦ by nlinarith [sq_nonneg (f x - a)])
  rw [integral_add hj h₂,integral_const,probReal_univ,one_smul,integral_const_mul] at he
  change _ * a ≤ _ at he
  change a^2 ≤ _
  nlinarith

def corr (K : W → X → ℂ) (x : X) (v : W × W) : ℂ := K v.1 x * conj (K v.2 x)

def response (p : Measure W) (K : W → X → ℂ) (b : W → ℂ) (x : X) :=
  ∫ w, K w x * b w ∂p

def weighted (K : W → X → ℂ) (b : W → ℂ) (x : X) (v : W × W) :=
  corr K x v * (b v.1 * conj (b v.2))

omit [MeasurableSpace X] [IsProbabilityMeasure p] in
lemma square_response (p : Measure W) [SFinite p] (K : W → X → ℂ) (b : W → ℂ) (x : X) :
    (↑(‖response p K b x‖^2) : ℂ) =
      ∫ v, weighted K b x v ∂p.prod p := by
  let f (w : W) := K w x * b w
  rw [Complex.sq_norm,← Complex.mul_conj]
  change (∫ w, f w ∂p) * conj (∫ w, f w ∂p) = _
  have he : (∫ w, conj (f w) ∂p) = conj (∫ w, f w ∂p) := integral_conj (μ := p) (f := f)
  rw [← he]
  refine (integral_prod_mul (μ := p) (ν := p) f (fun w ↦ conj (f w))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with v
  simp only [weighted,corr,f,map_mul]
  ring

end Variance

section Terms

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {p : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {K : W → X → ℂ} {u r : ℝ} {b : W → ℂ}

def pairSize (p : Measure W) (μ : Measure X) (K : W → X → ℂ) :=
  ∫ v, ‖∫ x, corr K x v ∂μ‖ ∂p.prod p

structure Kernel (K : W → X → ℂ) : Prop where
  meas : Measurable (Function.uncurry K)
  unit : ∀ w x, ‖K w x‖ = 1

lemma Kernel.response_meas (h : Kernel K) (hb : Measurable b) :
    Measurable (response p K b) := by
  let f (x : X) (w : W) := K w x * b w
  have hf : Measurable (Function.uncurry f) :=
    (h.meas.comp measurable_swap).mul (hb.comp measurable_snd)
  exact (hf.stronglyMeasurable.integral_prod_right (ν := p)).measurable

lemma Kernel.response_bound (h : Kernel K) (hu : ∀ w, ‖b w‖ ≤ u) (x : X) :
    ‖response p K b x‖ ≤ u := by
  apply norm_mean
  intro w
  rw [norm_mul,h.unit,one_mul]
  exact hu w

lemma Kernel.weighted_int (h : Kernel K) (hb : Measurable b) (hu : ∀ w, ‖b w‖ ≤ u) :
    Integrable (Function.uncurry (weighted K b)) (μ.prod (p.prod p)) := by
  have h₁ : Measurable fun v : X × (W × W) ↦ K v.2.1 v.1 :=
    h.meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have h₂ : Measurable fun v : X × (W × W) ↦ K v.2.2 v.1 :=
    h.meas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  apply const_int (a := u*u)
  · have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
    exact (h₁.mul (hc.comp h₂)).mul
      ((hb.comp (measurable_fst.comp measurable_snd)).mul
        (hc.comp (hb.comp (measurable_snd.comp measurable_snd))))
  intro v
  rcases v with ⟨x,v,w⟩
  simp only [Function.uncurry_apply_pair,weighted,corr,norm_mul,Complex.norm_conj,h.unit,one_mul]
  exact mul_le_mul (hu v) (hu w) (norm_nonneg _) ((norm_nonneg _).trans (hu v))

end Terms

section Squared

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {p : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {K : W → X → ℂ} {u r : ℝ} {b : W → ℂ}

lemma Kernel.response_int (h : Kernel K) (hb : Measurable b) (hu : ∀ w, ‖b w‖ ≤ u) :
    Integrable (response p K b) μ :=
  const_int (h.response_meas hb) (h.response_bound hu)

lemma Kernel.square_int (h : Kernel K) (hb : Measurable b) (hu : ∀ w, ‖b w‖ ≤ u) :
    Integrable (fun x ↦ ‖response p K b x‖^2) μ := by
  apply const_int ((h.response_meas hb).norm.pow_const 2) (a := u^2)
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.response_bound hu x) _

lemma Kernel.pair_int (h : Kernel K) :
    Integrable (fun v ↦ ‖∫ x, corr K x v ∂μ‖) (p.prod p) := by
  have hh : Integrable (Function.uncurry (weighted K (fun _ ↦ 1))) (μ.prod (p.prod p)) :=
    h.weighted_int measurable_const (fun _ ↦ (norm_one (α := ℂ)).le)
  simpa only [Function.uncurry_apply_pair,weighted,map_one,mul_one] using
    hh.integral_prod_right.norm

lemma Kernel.square_bound (h : Kernel K) (hb : Measurable b) (hu : ∀ w, ‖b w‖ ≤ u) :
    (∫ x, ‖response p K b x‖^2 ∂μ) ≤ pairSize p μ K * u^2 := by
  have he : (↑(∫ x, ‖response p K b x‖^2 ∂μ) : ℂ) =
      ∫ v, ∫ x, weighted K b x v ∂μ ∂p.prod p := by
    have h₀ : (∫ x, (↑(‖response p K b x‖^2) : ℂ) ∂μ) =
        ↑(∫ x, ‖response p K b x‖^2 ∂μ) :=
      integral_ofReal (𝕜 := ℂ) (f := fun x ↦ ‖response p K b x‖^2) (μ := μ)
    rw [← h₀,← integral_integral_swap (h.weighted_int hb hu)]
    exact integral_congr_ae (ae_of_all _ (square_response p K b))
  have h₁ : 0 ≤ ∫ x, ‖response p K b x‖^2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  rw [← Real.norm_of_nonneg h₁,← Complex.norm_real,he,pairSize,← integral_mul_const]
  refine norm_integral_le_of_norm_le (h.pair_int.mul_const (u^2)) (ae_of_all _ fun v ↦ ?_)
  unfold weighted
  erw [integral_mul_const (b v.1 * conj (b v.2)) (fun x ↦ corr K x v)]
  rw [norm_mul,norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hu _) (hu _) (norm_nonneg _) ((norm_nonneg _).trans (hu v.1))) (norm_nonneg _)

theorem Kernel.weighted_bound (h : Kernel K) (hb : Measurable b)
    (hu : ∀ w, ‖b w‖ ≤ u) (h₀ : 0 ≤ u) (hr : 0 ≤ r) (hp : pairSize p μ K ≤ r^2) :
    (∫ x, ‖response p K b x‖ ∂μ) ≤ r*u := by
  apply le_of_sq_le_sq _ (mul_nonneg hr h₀)
  rw [mul_pow]
  apply (mean_square (h.response_int hb hu).norm (h.square_int hb hu)).trans
  exact (h.square_bound hb hu).trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))

end Squared

end Band
end
