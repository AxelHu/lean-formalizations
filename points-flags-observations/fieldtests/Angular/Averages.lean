import Readings.Menu
import Mathlib.Dynamics.Ergodic.Ergodic

/-! # Pointwise average theorem from the likelihood supplement -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section PrefixLimit

/- Generic part of Likelihood.Averages from the volume A supplement.
We do not need to import its Bernoulli address models here. -/
namespace Orbit

section Maximum

variable {Ω : Type*} {T : Ω → Ω} {f : Ω → ℝ}
    {x : Ω} {n : ℕ}

def score (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range n, f (T^[i] x)

lemma score_succ (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    score T f (n+1) x = f x + score T f n (T x) := by
  rw [score,Finset.sum_range_succ',score,add_comm]
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]

def peak (T : Ω → Ω) (f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 0
  | n+1 => fun x ↦ max 0 (f x + peak T f n (T x))

lemma peak_nn (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : 0 ≤ peak T f n x := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

lemma peak_step (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    peak T f n x ≤ peak T f (n+1) x := by
  induction n generalizing x with
  | zero => exact peak_nn ..
  | succ n ih =>
    change max 0 (f x + peak T f n (T x)) ≤ max 0 (f x + peak T f (n+1) (T x))
    exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

lemma score_le (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    score T f n x ≤ peak T f n x := by
  induction n generalizing x with
  | zero => simp [score,peak]
  | succ n ih =>
    rw [score_succ,peak]
    exact le_max_of_le_right (add_le_add_right (ih (T x)) _)

variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma peak_m (ht : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (peak T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp ht))

lemma peak_finite (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (peak T f n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact (integrable_zero _ _ _).sup (hf.add (ht.integrable_comp_of_integrable ih))

lemma maximal (ht : MeasurePreserving T μ μ) (hf : Measurable f)
    (hi : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ x, {y | 0 < peak T f (n+1) y}.indicator f x ∂μ := by
  let Z := peak T f (n+1)
  have hm : Measurable Z := peak_m ht.measurable hf _
  have hZ : Integrable Z μ := peak_finite ht hi _
  have he : (∫ x, Z (T x) ∂μ) = ∫ x, Z x ∂μ := by
    rw [← integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable,ht.map_eq]
  have hq : Integrable (fun x ↦ Z (T x)) μ := ht.integrable_comp_of_integrable hZ
  calc
    0 = ∫ x, (Z x - Z (T x)) ∂μ := by rw [integral_sub hZ hq,he,sub_self]
    _ ≤ _ := by
      apply integral_mono (hZ.sub hq) (hi.indicator (measurableSet_lt measurable_const hm))
      intro x
      change Z x - Z (T x) ≤ {y | 0 < Z y}.indicator f x
      by_cases hx : 0 < Z x
      · rw [indicator_of_mem (show x ∈ {y | 0 < Z y} from hx)]
        have he' : Z x = f x + peak T f n (T x) := by
          change 0 < max 0 (f x + peak T f n (T x)) at hx
          exact max_eq_right (lt_of_not_ge fun h ↦ (not_le_of_gt hx) (max_le le_rfl h)).le
        rw [he',sub_le_iff_le_add]
        exact add_le_add_right (peak_step T f n (T x)) _
      rw [indicator_of_notMem (show x ∉ {y | 0 < Z y} from hx)]
      exact sub_nonpos.mpr ((not_lt.mp hx).trans (peak_nn ..))

end Maximum

section Excursion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}
    {x : Ω} {n : ℕ}

def escapes (T : Ω → Ω) (f : Ω → ℝ) : Set Ω :=
  {x | ∀ r : ℝ, ∃ n : ℕ, r < score T f n x}

omit [MeasurableSpace Ω] in
lemma invariant (T : Ω → Ω) (f : Ω → ℝ) :
    T ⁻¹' escapes T f = escapes T f := by
  ext x
  constructor
  · intro h r
    obtain ⟨n,hn⟩ := h (r - f x)
    exact ⟨n+1,by rw [score_succ]; linarith only [hn]⟩
  intro h r
  obtain ⟨n,hn⟩ := h (max 0 (f x + r))
  cases n with
  | zero => simp [score] at hn
  | succ n =>
    rw [score_succ] at hn
    exact ⟨n,lt_of_add_lt_add_left ((le_max_right _ _).trans_lt hn)⟩

lemma escapes_m (ht : Measurable T) (hf : Measurable f) :
    MeasurableSet (escapes T f) := by
  have he : escapes T f = ⋂ m : ℕ, ⋃ n : ℕ, {x | (m:ℝ) < score T f n x} := by
    ext x
    simp only [escapes,mem_setOf_eq,mem_iInter,mem_iUnion]
    refine ⟨fun h m ↦ h m,fun h r ↦ ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_gt r
    obtain ⟨n,hn⟩ := h m
    exact ⟨n,hm.trans hn⟩
  rw [he]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ hf.comp (ht.iterate i))

theorem bounded (ht : Ergodic T μ) (hf : Measurable f)
    (hi : Integrable f μ) (h : (∫ x, f x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ M : ℝ, ∀ n, score T f n x ≤ M := by
  have hm (n : ℕ) := measurableSet_lt (measurable_const (a := (0:ℝ)))
    (peak_m ht.measurable hf (n+1))
  rcases ht.toPreErgodic.ae_mem_or_ae_notMem (escapes_m ht.measurable hf)
    (invariant T f) with h1|h1
  · let F := fun n ↦ {y | 0 < peak T f (n+1) y}.indicator f
    have hp : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun n ↦ (hf.indicator (hm n)).aestronglyMeasurable) hi.norm
      · intro n
        exact ae_of_all _ (fun x ↦ norm_indicator_le_norm_self _ _)
      filter_upwards [h1] with x hx
      obtain ⟨k,hk⟩ := hx 0
      have hmono := monotone_nat_of_le_succ (fun n ↦ peak_step T f n x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (indicator_of_mem (show x ∈ {y | 0 < peak T f (n+1) y} from
        (hk.trans_le (score_le ..)).trans_le (hmono (hn.trans (Nat.le_succ _)))) f).symm
    exact (h.not_ge (ge_of_tendsto hp (Eventually.of_forall
      (maximal ht.toMeasurePreserving hf hi)))).elim
  filter_upwards [h1] with x hx
  change ¬∀ r : ℝ, ∃ n, r < score T f n x at hx
  push Not at hx
  exact hx

end Excursion

section Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}
    {x : Ω} {n : ℕ}

variable [IsProbabilityMeasure μ] {r : ℝ}

/-- One strict bound suffices. No a priori almost sure theorem is used. -/
theorem upper (ht : Ergodic T μ) (hf : Measurable f)
    (hi : Integrable f μ) (hr : (∫ x, f x ∂μ) < r) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, score T f n x ≤ r * n := by
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  have h : (∫ x, (f x - q) ∂μ) < 0 := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_neg.mpr hq
  filter_upwards [bounded ht (hf.sub measurable_const)
    (hi.sub (integrable_const _)) h] with x hx
  obtain ⟨M,hM⟩ := hx
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (M / (r-q)))
  filter_upwards [hh] with n hn
  have h' := hM n
  simp only [score,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h'
  unfold score
  linarith only [h', (div_le_iff₀ (sub_pos.mpr hq')).mp hn]

theorem lower (ht : Ergodic T μ) (hf : Measurable f)
    (hi : Integrable f μ) (hr : r < ∫ x, f x ∂μ) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, r * n ≤ score T f n x := by
  have h : (∫ x, -f x ∂μ) < -r := by rw [integral_neg]; exact neg_lt_neg hr
  filter_upwards [upper ht hf.neg hi.neg h] with x hx
  filter_upwards [hx] with n hn
  simpa only [score,Finset.sum_neg_distrib,neg_mul,neg_le_neg_iff] using hn

end Pointwise

section AverageLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}
    {x : Ω} {n : ℕ}

theorem limit [IsProbabilityMeasure μ] (ht : Ergodic T μ) (hf : Measurable f)
    (hi : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ score T f n x / n) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let s := ∫ y, f y ∂μ
  let a := fun k : ℕ ↦ 1/((k:ℝ)+1)
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have h (k : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, dist (score T f n x / n) s ≤ a k := by
    filter_upwards [upper ht hf hi (lt_add_of_pos_right s (ha k)),
      lower ht hf hi (sub_lt_self s (ha k))] with x hu hl
    filter_upwards [hu,hl,eventually_gt_atTop 0] with n h₁ h₂ hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Real.dist_eq,abs_sub_le_iff]
    have ht₁ := (div_le_iff₀ hn').mpr h₁
    have ht₂ := (le_div_iff₀ hn').mpr h₂
    constructor <;> linarith only [ht₁,ht₂]
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx k] with n hn
  exact hn.trans_lt hk

end AverageLimit

end Orbit

end PrefixLimit

end Angular
end
