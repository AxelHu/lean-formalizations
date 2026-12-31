import Paired.Family

/-! # Two discounts and the drift outside a bounded region -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Rates

variable {k c : ℝ}

def save (k : ℝ) (event : Prop) : ℝ := if event then 1-k else 1

structure Rate (c k : ℝ) : Prop where
  cpos : 0 < c
  cle : c ≤ 1
  pos : 0 < k
  small : k ≤ 1/2

def discount (c k : ℝ) := 1 - k*c/2
def penalty (c k : ℝ) := 1 + 3*k*c/8
def ratio (c k : ℝ) := √(discount c k * penalty c k)

namespace Rate
variable (r : Rate c k)
include r

lemma gap : 0 < 1-k := by linarith [r.small]

lemma save_pos (b : Prop) : 0 < save k b := by
  unfold save
  split
  · exact r.gap
  · exact zero_lt_one

lemma save_le (b : Prop) : save k b ≤ 1 := by
  unfold save
  split <;> linarith [r.pos]

lemma save_lower (b : Prop) : 1-k ≤ save k b := by
  unfold save
  split <;> linarith [r.pos]

lemma pay : 1/(1-k) ≤ 1+2*k := by
  rw [div_le_iff₀ r.gap]
  nlinarith [mul_nonneg r.pos.le (sub_nonneg.mpr r.small)]

lemma first : 0 < discount c k := by
  unfold discount
  linarith [mul_le_of_le_one_right r.pos.le r.cle,r.small]

lemma last : 1 ≤ penalty c k := by
  unfold penalty
  linarith [mul_pos r.pos r.cpos]

lemma ratio_pos : 0 < ratio c k := Real.sqrt_pos.mpr
  (mul_pos r.first (zero_lt_one.trans_le r.last))

lemma rate_sq : ratio c k ^ 2 = discount c k * penalty c k :=
  Real.sq_sqrt (mul_nonneg r.first.le (zero_le_one.trans r.last))

lemma better : ratio c k < 1 := by
  apply (sq_lt_sq₀ r.ratio_pos.le zero_le_one).mp
  rw [r.rate_sq,discount,penalty]
  nlinarith [mul_pos r.pos r.cpos,sq_nonneg (k*c)]

end Rate

end Rates

section Tilt

variable {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {c k : ℝ} {E : Set W}

lemma meas_save (k : ℝ) (hE : MeasurableSet E) : Measurable (fun w ↦ save k (w ∈ E)) :=
  Measurable.ite hE measurable_const measurable_const

omit [IsProbabilityMeasure p] in
lemma tilt_finite (r : Rate c k) (hE : MeasurableSet E)
    {K : W → ℝ} (hf : Integrable K p) (hK : ∀ w, 1 ≤ K w) :
    Integrable (fun w ↦ K w * save k (w ∈ E)) p := by
  apply hf.mono' (hf.aestronglyMeasurable.mul (meas_save k hE).aestronglyMeasurable)
  filter_upwards with w
  have h₀ := zero_le_one.trans (hK w)
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg h₀ (r.save_pos _).le)]
  exact mul_le_of_le_one_right h₀ (r.save_le _)

lemma tilt_mean (r : Rate c k) (hE : MeasurableSet E) (hc : c ≤ p.real E)
    {K : W → ℝ} (hf : Integrable K p) (hK : ∀ w, 1 ≤ K w)
    (hm : (∫ w, K w ∂p) ≤ 1 + k*c/2) :
    (∫ w, K w * save k (w ∈ E) ∂p) ≤ discount c k := by
  have hu : Integrable (E.indicator (fun _ ↦ k)) p := (integrable_const k).indicator hE
  calc
    _ ≤ ∫ w, (K w - E.indicator (fun _ ↦ k) w) ∂p := by
      apply integral_mono (tilt_finite r hE hf hK) (hf.sub hu)
      intro w
      change K w * save k (w ∈ E) ≤ K w - E.indicator (fun _ ↦ k) w
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw,save,if_pos hw]
        nlinarith [mul_nonneg r.pos.le (sub_nonneg.mpr (hK w))]
      · rw [Set.indicator_of_notMem hw,save,if_neg hw,mul_one,sub_zero]
    _ ≤ _ := by
      rw [integral_sub hf hu,integral_indicator_const k hE,smul_eq_mul,discount]
      linarith [mul_le_mul_of_nonneg_right hc r.pos.le]

variable {J : Type*} [MeasurableSpace J]

structure Reading (p : Measure W) (J : Type*) [MeasurableSpace J] (c : ℝ) where
  update : J × W → J
  meas : Measurable update
  good : Set (J × W)
  event : MeasurableSet good
  prob : ∀ j, c ≤ p.real {w | (j,w) ∈ good}

omit [IsProbabilityMeasure p] in
lemma Reading.slice (f : Reading p J c) (j : J) : MeasurableSet {w | (j,w) ∈ f.good} :=
  f.event.preimage (measurable_const.prodMk measurable_id)

def Reading.front (f : Reading p J c) (r : Rate c k) (K : W → ℝ)
    (hm : Measurable K) (hf : Integrable K p) (hK : ∀ w, 1 ≤ K w)
    (hu : (∫ w, K w ∂p) ≤ 1 + k*c/2) : Front p J where
  pull := f.update
  A jw := K jw.2 * save k (jw ∈ f.good) / discount c k
  meas := f.meas
  tilt := ((hm.comp measurable_snd).mul (meas_save k f.event)).div_const _
  nn j w := div_nonneg (mul_nonneg (zero_le_one.trans (hK w)) (r.save_pos _).le) r.first.le
  finite j := (tilt_finite r (f.slice j) hf hK).div_const _
  budget j := by
    simp only [integral_div]
    exact (div_le_one r.first).mpr (tilt_mean r (f.slice j) (f.prob j) hf hK hu)

end Tilt

section Tuning

variable {a C c k e L : ℝ}

structure Tune (a C c k e L : ℝ) : Prop extends Rate c k where
  drift : a < 1-k
  size : 0 < e
  place : 0 ≤ L
  cheap : 2*(e*C) ≤ k*c/8
  far : k + e*C ≤ (1-k-a)*(e*L)

theorem tune (ha : a < 1) (hC : 0 ≤ C) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ k e L, Tune a C c k e L := by
  let k := min (1/2) ((1-a)/2)
  have hk : 0 < k := lt_min (by norm_num) (by linarith)
  have hg : 0 < 1-k-a := by linarith [show k ≤ (1-a)/2 from min_le_right ..]
  let e := (k*c/16)/(1+C)
  have he : 0 < e := by unfold e; positivity
  let L := (k+e*C)/((1-k-a)*e)
  refine ⟨k,e,L,⟨⟨hc,hc',hk,min_le_left ..⟩,by linarith,he,
    by unfold L; positivity,?_,?_⟩⟩
  · have hh : e*(1+C) = k*c/16 := div_mul_cancel₀ _ (by positivity)
    linarith
  · rw [← mul_assoc]
    exact (mul_div_cancel₀ _ (mul_pos hg he).ne').symm.le

namespace Tune
variable (r : Tune a C c k e L)
include r

lemma near {I y u : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y) (hm : I ≤ C+a*y) (hu : u ≤ c/8) :
    1 + u*(2*k) + e*I/(1-k) ≤ penalty c k * (1+e*y) := by
  have hg : 0 < 1-k := r.toRate.gap
  have h₁ : e*I/(1-k) ≤ 2*(e*C)+e*y := by
    have h₂ : e*I ≤ e*C+(1-k)*(e*y) := by
      linarith [mul_le_mul_of_nonneg_left hm r.size.le,
        mul_le_mul_of_nonneg_right r.drift.le (mul_nonneg r.size.le hy)]
    rw [div_le_iff₀ hg]
    linarith [mul_le_mul_of_nonneg_right r.small (mul_nonneg r.size.le hC)]
  unfold penalty
  linarith [r.cheap,mul_le_mul_of_nonneg_right hu r.pos.le,
    mul_nonneg (mul_nonneg r.pos.le r.cpos.le) (mul_nonneg r.size.le hy)]

lemma outside {I y : ℝ} (hy : L < y) (hm : I ≤ C+a*y) :
    (1+e*I)/(1-k) ≤ 1+e*y := by
  rw [div_le_iff₀ r.toRate.gap]
  linarith [r.far,mul_le_mul_of_nonneg_left hm r.size.le,
    mul_le_mul_of_nonneg_left hy.le (mul_nonneg (sub_nonneg.mpr r.drift.le) r.size.le)]

end Tune

end Tuning

section Backward

variable {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {c k : ℝ} {E : Set W}
    {a C e L : ℝ} {Y : W → ℝ}

def burden (Y : W → ℝ) (E : Set W) (k e : ℝ) (w : W) :=
  (1+e*Y w) / save k (w ∈ E)

omit [MeasurableSpace W] in
lemma burden_nn (r : Tune a C c k e L) (E : Set W) (hY : ∀ w, 0 ≤ Y w) (w : W) :
    0 ≤ burden Y E k e w := div_nonneg
  (add_nonneg zero_le_one (mul_nonneg r.size.le (hY w))) (r.toRate.save_pos _).le

omit [MeasurableSpace W] in
lemma burden_max (r : Tune a C c k e L) (E : Set W) (hY : ∀ w, 0 ≤ Y w) (w : W) :
    burden Y E k e w ≤ (1+e*Y w)/(1-k) :=
  div_le_div_of_nonneg_left (add_nonneg zero_le_one (mul_nonneg r.size.le (hY w)))
    r.toRate.gap (r.toRate.save_lower _)

lemma burden_finite (r : Tune a C c k e L) (hE : MeasurableSet E)
    (hY : ∀ w, 0 ≤ Y w) (hy : Integrable Y p) : Integrable (burden Y E k e) p := by
  have hi := (integrable_const (1:ℝ)).add (hy.const_mul e)
  have hm : AEStronglyMeasurable (burden Y E k e) p :=
    (hi.aemeasurable.div (meas_save k hE).aemeasurable).aestronglyMeasurable
  refine (hi.div_const (1-k)).mono' hm (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (burden_nn r E hY w)]
  exact burden_max r E hY w

omit [MeasurableSpace W] in
lemma burden_split (r : Tune a C c k e L) (E : Set W)
    (hY : ∀ w, 0 ≤ Y w) (w : W) :
    burden Y E k e w ≤ 1 + E.indicator (fun _ ↦ 2*k) w + e*Y w/(1-k) := by
  rw [burden,add_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_left (mul_nonneg r.size.le (hY w))
    r.toRate.gap (r.toRate.save_lower _))
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw,save,if_pos hw]
    exact r.toRate.pay
  · rw [Set.indicator_of_notMem hw,save,if_neg hw,div_one,add_zero]

/-- Only the constant part of the drift function is charged using the
probability of an error. We never condition the input moment on this event. -/
theorem burden_bound (r : Tune a C c k e L) (hC : 0 ≤ C) (hE : MeasurableSet E)
    {y : ℝ} (hy : 0 ≤ y) (hY : ∀ w, 0 ≤ Y w) (hi : Integrable Y p)
    (hm : (∫ w, Y w ∂p) ≤ C+a*y) (he : y ≤ L → p.real E ≤ c/8) :
    (∫ w, burden Y E k e w ∂p) ≤ penalty c k * (1+e*y) := by
  have hb := burden_finite r hE hY hi
  have hu : Integrable (fun _ : W ↦ (1:ℝ)) p := integrable_const _
  by_cases hs : y ≤ L
  · have hv := (integrable_const (μ := p) (2*k)).indicator hE
    have hh := integral_mono hb ((hu.add hv).add ((hi.const_mul e).div_const (1-k)))
      (burden_split r E hY)
    rw [integral_add' (hu.add hv) ((hi.const_mul e).div_const _),integral_add' hu hv,
      integral_const,probReal_univ,one_smul,integral_indicator_const _ hE,smul_eq_mul,
      integral_div,integral_const_mul] at hh
    exact hh.trans (r.near hC hy hm (he hs))
  · have hh := integral_mono hb ((hu.add (hi.const_mul e)).div_const (1-k))
      (burden_max r E hY)
    rw [integral_div,integral_add' hu (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul] at hh
    exact (hh.trans (r.outside (lt_of_not_ge hs) hm)).trans
      (le_mul_of_one_le_left (add_nonneg zero_le_one (mul_nonneg r.size.le hy)) r.toRate.last)

end Backward

section Moment

variable {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {c k : ℝ} {E : Set W}

/-- The exponent may be chosen after selecting the block. -/
theorem fractional {D : W → ℝ} (hm : Measurable D) (hn : ∀ w, 1 ≤ D w)
    {s : ℝ} (hs : 0 < s) (hi : Integrable (fun w ↦ D w ^ s) p)
    {ε : ℝ} (he : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ Integrable (fun w ↦ D w ^ (2*β)) p ∧
      (∫ w, D w ^ (2*β) ∂p) ≤ 1+ε := by
  let F (t : ℝ) (w : W) := D w ^ (2*t)
  have meas (t : ℝ) : Measurable (F t) :=
    hm.pow_const (2*t)
  have major (t : ℝ) (ht : t ∈ Ioc 0 (s/2)) (w : W) : ‖F t w‖ ≤ D w ^ s := by
    unfold F
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hn w)) _)]
    exact Real.rpow_le_rpow_of_exponent_le (hn w) (by linarith [ht.2])
  have hct : ∀ w, Continuous (fun t ↦ F t w) := fun w ↦
    (Real.continuous_const_rpow (zero_lt_one.trans_le (hn w)).ne').comp
      (continuous_const.mul continuous_id)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := p)
    (F := F) (f := F 0) (l := 𝓝[>] (0:ℝ)) (fun w ↦ D w ^ s)
    (Eventually.of_forall fun t ↦ (meas t).aestronglyMeasurable)
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (half_pos hs))).mono
      fun t ht ↦ ae_of_all _ (major t ht)) hi
    (ae_of_all _ fun w ↦ (hct w).continuousWithinAt)
  have ho : (∫ w, F 0 w ∂p) = 1 := by simp [F]
  rw [ho] at ht
  obtain ⟨β,hβ,h⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (half_pos hs))).and
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right (1:ℝ) he)))).exists
  exact ⟨β,hβ.1,hi.mono' (meas β).aestronglyMeasurable (ae_of_all _ (major β hβ)),h.le⟩

end Moment

end Paired
end
