import Band.Means

/-! # One-scale comparisons with a terminal operator -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Terminal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T B : Endo E} {J u v t a b c ε : ℝ} {x y : E}

structure Terminal (T : Endo E) (J : ℝ) : Prop where
  size : 1 ≤ J
  upper : ∀ x, ‖T x‖ ≤ J * ‖x‖
  lower : ∀ x, ‖x‖ ≤ J * ‖T x‖

lemma Terminal.pos (h : Terminal T J) : 0 < J := zero_lt_one.trans_le h.size

lemma Terminal.identity : Terminal (ContinuousLinearMap.id ℝ E) 1 :=
  ⟨le_rfl, fun x ↦ by simp, fun x ↦ by simp⟩

lemma Terminal.nonzero (h : Terminal T J) (hx : x ≠ 0) : T x ≠ 0 := by
  intro he
  have hi := h.lower x
  rw [he,norm_zero,mul_zero] at hi
  exact not_le.mpr (norm_pos_iff.mpr hx) hi

lemma diff_log (ha : 0 < a) (hb : 0 < b) :
    (Real.log a - Real.log b) * b ≤ a-b := by
  rw [← Real.log_div ha.ne' hb.ne']
  apply (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le).trans
  rw [sub_mul,div_mul_cancel₀ _ hb.ne',one_mul]

lemma diff_input (h : Terminal T J) (B : Endo E) (x y : E) :
    ‖T (B x)‖ - ‖T (B y)‖ ≤ J * (‖B‖ * nearLine x y) := by
  have hp := h.pos
  rw [nearLine,mul_min_of_nonneg _ _ (norm_nonneg _),mul_min_of_nonneg _ _ hp.le]
  apply le_min
  · refine (norm_sub_norm_le ..).trans ?_
    rw [← map_sub,← map_sub]
    exact (h.upper _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) hp.le)
  · have hu := norm_sub_norm_le (T (B x)) (-(T (B y)))
    rw [norm_neg,sub_neg_eq_add,← map_add,← map_add] at hu
    exact hu.trans ((h.upper _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) hp.le))

lemma log_input (h : Terminal T J) (ht : 0 < t) (hb : 0 < ‖B‖)
    (hx : t*‖B‖ < ‖B x‖) (hy : t*‖B‖ < ‖B y‖) :
    Real.log ‖T (B x)‖ - Real.log ‖T (B y)‖ ≤ J^2 * nearLine x y / t := by
  have hp := h.pos
  have hn : 0 ≤ nearLine x y := le_min (norm_nonneg _) (norm_nonneg _)
  have hu := diff_log
    (norm_pos_iff.mpr (h.nonzero (norm_pos_iff.mp ((mul_pos ht hb).trans hx))))
    (norm_pos_iff.mpr (h.nonzero (norm_pos_iff.mp ((mul_pos ht hb).trans hy))))
  rcases le_total (Real.log ‖T (B x)‖ - Real.log ‖T (B y)‖) 0 with he|he
  · exact he.trans (by positivity)
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ hb
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (hy.le.trans (h.lower _)) he).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (hu.trans (diff_input h B x y)) hp.le).trans_eq
  ring

lemma log_abs (h : Terminal T J) (ht : 0 < t) (hb : 0 < ‖B‖)
    (hx : t*‖B‖ < ‖B x‖) (hy : t*‖B‖ < ‖B y‖) :
    |Real.log ‖T (B x)‖ - Real.log ‖T (B y)‖| ≤ J^2 * nearLine x y / t := by
  have hs : nearLine y x = nearLine x y := by rw [nearLine,nearLine,norm_sub_rev,add_comm]
  apply abs_sub_le_iff.mpr
  exact ⟨log_input h ht hb hx hy,hs ▸ log_input h ht hb hy hx⟩

end Terminal

section Errors

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {p : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {K : W → X → ℂ} {u r : ℝ} {b : W → ℂ}

/-- The exceptional set need not come with a measurable choice of witnesses. -/
lemma discard {f : X → ℝ} {E : Set X} {a M δ : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (he : μ.real E ≤ δ)
    (cap : ∀ x, f x ≤ M) (small : ∀ x, x ∉ E → f x ≤ a) :
    (∫ x, f x ∂μ) ≤ a + M*δ := by
  let S := toMeasurable μ E
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  by_cases hi : Integrable f μ
  · have hj : Integrable (S.indicator (fun _ ↦ M)) μ := (integrable_const _).indicator hs
    have hc : ∀ x, f x ≤ a + S.indicator (fun _ ↦ M) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        exact (cap _).trans (le_add_of_nonneg_left ha)
      rw [Set.indicator_of_notMem hx,add_zero]
      exact small _ (fun hu ↦ hx (subset_toMeasurable _ _ hu))
    apply (integral_mono hi ((integrable_const _).add hj) hc).trans
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const a) hj,integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hs,smul_eq_mul,mul_comm _ M]
    have he' : μ.real S = μ.real E := by rw [measureReal_def,measureReal_def,measure_toMeasurable]
    rw [he']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hM)
  have hd := measureReal_nonneg.trans he
  rw [integral_undef hi]
  positivity

omit [IsProbabilityMeasure μ] in
lemma mean_cost {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ‖∫ x, f x ∂μ‖ ≤ ‖∫ x, g x ∂μ‖ + ∫ x, ‖f x-g x‖ ∂μ := by
  have hh := norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x - g x)
  rw [integral_sub hf hg] at hh
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le ..).trans hh)

end Errors

section Image

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k j i : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {T : Endo E} {J C β u h η : ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν]

lemma Kernel.at_input {K : W → X → ℂ} (h : Kernel K) (x : X) :
    Integrable (fun w ↦ K w x) p := by
  have hw := h.meas.comp (show Measurable (fun w : W ↦ (w,x)) from
    measurable_id.prodMk measurable_const)
  exact const_int hw (fun w ↦ (h.unit w x).le)

def phase (m : Paired.Action p μ z n) (T : Endo E) (t : ℝ) (w : W) (x : E) :=
  wave t (Real.log ‖T (m.B w x)‖)

def sample (m : Paired.Action p μ z n) (T : Endo E) (t : ℝ) (x : E) :=
  ∫ w, phase m T t w x ∂p

abbrev unmarked (m : Paired.Action p μ z n) (t : ℝ) :=
  phase m (ContinuousLinearMap.id ℝ E) t

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma phase_unit (m : Paired.Action p μ z n) (T : Endo E) (t : ℝ) (w : W) (x : E) :
    ‖phase m T t w x‖ = 1 := wave_unit ..

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma image_meas (hm : Measurable m.B) :
    Measurable fun v : W × E ↦ m.B v.1 v.2 := by
  letI := FiniteDimensional.proper ℝ E
  have hc : Continuous (fun v : Endo E × E ↦ v.1 v.2) := by fun_prop
  exact hc.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma rays_meas (hm : Measurable m.B) :
    Measurable (Function.uncurry (ray m)) := by
  letI := FiniteDimensional.proper ℝ E
  have hi := image_meas hm
  exact hi.norm.inv.smul hi

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma phase_kernel (hm : Measurable m.B) (T : Endo E) (t : ℝ) : Kernel (phase m T t) := by
  have ht := T.continuous.measurable.comp (image_meas hm)
  exact ⟨wave_meas t ht.norm.log, phase_unit m T t⟩

omit [IsProbabilityMeasure μ] in
lemma sample_meas (hm : Measurable m.B) (T : Endo E) (t : ℝ) :
    Measurable (sample m T t) :=
  ((phase_kernel hm T t).meas.stronglyMeasurable.integral_prod_left (μ := p)).measurable

omit [IsProbabilityMeasure μ] in
lemma phase_int (hm : Measurable m.B) (T : Endo E) (t : ℝ) (x : E) :
    Integrable (fun w ↦ phase m T t w x) p := (phase_kernel hm T t).at_input x

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma sample_one (m : Paired.Action p μ z n) (T : Endo E) (t : ℝ) (x : E) :
    ‖sample m T t x‖ ≤ 1 := norm_mean p (fun _ ↦ (phase_unit ..).le)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma image_ne (m : Paired.Action p μ z n) (w : W) (hx : x ≠ 0) : m.B w x ≠ 0 := by
  intro he
  exact hx (by rw [← m.left w x,he,map_zero])

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma expand (m : Paired.Action p μ z n) (l : Paired.Action q μ z n)
    (hT : Terminal T J) (t : ℝ) (w : W) (v : V) (hx : x ≠ 0) :
    wave t (Real.log ‖T (l.B v (m.B w x))‖) =
      unmarked m t w x * phase l T t v (ray m w x) := by
  have hy : ray m w x ≠ 0 := norm_ne_zero_iff.mp ((ray_unit m w hx).trans_ne one_ne_zero)
  have he : T (l.B v (m.B w x)) = ‖m.B w x‖ • T (l.B v (ray m w x)) := by
    rw [← map_smul,← map_smul,ray,scale_axis]
  unfold unmarked phase
  rw [he,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.log_mul (norm_ne_zero_iff.mpr (image_ne m w hx))
      (norm_ne_zero_iff.mpr (hT.nonzero (image_ne l v hy))),wave_add]
  rfl

end Image

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {f : E → ℂ} {h ε : ℝ} {x y : E}

/-- A single expected comparison is sufficient. No derivative or Hölder norm
is passed from one application to the next. -/
structure Smooth (f : E → ℂ) (h ε : ℝ) : Prop where
  meas : Measurable f
  cap : ∀ x, ‖f x‖ ≤ 1
  compare : ∀ {x y : E}, ‖x‖ = 1 → ‖y‖ = 1 → nearLine x y ≤ h → ‖f x-f y‖ ≤ ε

variable {W : Type*} [MeasurableSpace W]
    {p : Measure W} [IsProbabilityMeasure p] {D : ℝ}

lemma Smooth.coupled (hf : Smooth f h ε) (he : 0 ≤ ε) {Z : W → E → E}
    (hu : ∀ w x, x ≠ 0 → ‖Z w x‖ = 1)
    (hz : p.real {w | h < nearLine (Z w x) (Z w y)} ≤ D)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (∫ w, ‖f (Z w x) - f (Z w y)‖ ∂p) ≤ ε + 2*D := by
  refine discard he two_pos.le hz (fun w ↦ ?_) (fun w hw ↦ ?_)
  · exact (norm_sub_le ..).trans (by linarith [hf.cap (Z w x),hf.cap (Z w y)])
  exact hf.compare (hu w x hx) (hu w y hy) (le_of_not_gt hw)

lemma Smooth.transfer (hf : Smooth f h ε) (he : 0 ≤ ε)
    {Z : W → E → E} (hm : Measurable (Function.uncurry Z))
    (hu : ∀ w x, x ≠ 0 → ‖Z w x‖ = 1)
    (hz : ∀ x y, x ≠ 0 → y ≠ 0 → p.real {w | h < nearLine (Z w x) (Z w y)} ≤ D)
    {ν : Measure E} [IsProbabilityMeasure ν] (hn : ∀ᵐ y ∂ν, y ≠ 0)
    (hs : MeasurePreserving (Function.uncurry Z) (p.prod ν) ν) (hx : x ≠ 0) :
    (∫ w, ‖f (Z w x)‖ ∂p) ≤ (∫ y, ‖f y‖ ∂ν) + (ε + 2*D) := by
  let L (w : W) (y : E) := ‖f (Z w y)‖
  have hi : Integrable (Function.uncurry L) (p.prod ν) := by
    apply const_int (a := 1) (hf.meas.comp hm).norm
    intro v
    change ‖‖f _‖‖ ≤ _
    rw [norm_norm]
    exact hf.cap _
  have hp (y : E) : Integrable (fun w ↦ L w y) p := by
    have hh := (hf.meas.comp hm).norm.comp
      (show Measurable fun w : W ↦ (w,y) from measurable_id.prodMk measurable_const)
    exact const_int hh (a := 1) (by
      intro w
      change ‖‖f _‖‖ ≤ _
      rw [norm_norm]
      exact hf.cap _)
  have hl : (∫ y, ∫ w, L w y ∂p ∂ν) = ∫ y, ‖f y‖ ∂ν := by
    refine (integral_prod_symm _ hi).symm.trans ?_
    exact (integral_map hm.aemeasurable
      (hf.meas.norm.aestronglyMeasurable (μ := (p.prod ν).map (Function.uncurry Z)))).symm.trans
      (congrArg (fun ρ ↦ ∫ y, ‖f y‖ ∂ρ) hs.map_eq)
  have le : (∫ w, L w x ∂p) - (ε+2*D) ≤ ∫ y, ∫ w, L w y ∂p ∂ν := by
    let a := (∫ w, L w x ∂p) - (ε+2*D)
    have eq : a = ∫ _ : E, a ∂ν := by simp
    refine eq.le.trans (integral_mono_ae (integrable_const _) hi.integral_prod_right ?_)
    filter_upwards [hn] with y hy
    change (∫ w, L w x ∂p) - (ε+2*D) ≤ ∫ w, L w y ∂p
    rw [sub_le_comm,← integral_sub (hp _) (hp _)]
    have hu' (v) := (norm_sub_le (f (Z v x)) (f (Z v y))).trans
      (add_le_add (hf.cap _) (hf.cap _))
    have hm' (y) : Measurable fun w ↦ f (Z w y) :=
      (hf.meas.comp hm).comp (show Measurable fun w : W ↦ (w,y)
        from measurable_id.prodMk measurable_const)
    have hj : Integrable (fun w ↦ ‖f (Z w x)-f (Z w y)‖) p :=
      (const_int ((hm' x).sub (hm' y)) hu').norm
    refine (integral_mono ?_ hj (fun _ ↦ norm_sub_norm_le ..)).trans
      (hf.coupled he hu (hz _ _ hx hy) hx hy)
    exact (hp _).sub (hp _)
  rw [hl] at le
  exact sub_le_iff_le_add.mp le

end Smooth

end Band
end
