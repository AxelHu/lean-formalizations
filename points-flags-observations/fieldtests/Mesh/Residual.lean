import Mesh.Reports

/-! # Residual information at arbitrary depths -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section Spare

open Likelihood
variable {Z : Type*} [MeasurableSpace Z] {P Q : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {H : Set Z}
    {n : ℕ} {a s η e : ℝ} {R : ℝ≥0∞}

/-- The signed slack a can exceed the available information. If it does,
this estimate forces a contradiction for small exceptional probabilities. -/
lemma remaining_bound (hH : MeasurableSet H) (hs : 0 ≤ s)
    (hη : 0 ≤ η) (hP : P.real Hᶜ ≤ e)
    (hQ : Q H ≤ mass (-((a-3*η)*n))) (hr : klDiv P Q + R = n • ENNReal.ofReal s) :
    R ≠ ⊤ ∧ R.toReal ≤ ((s-a)+e*|a|+3*η)*n + log 2 := by
  have ht : klDiv P Q + R ≠ ⊤ := by
    rw [hr,nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp ht
  refine ⟨h₂,?_⟩
  have he := congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_add h₁ h₂,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hs] at he
  have hv : P.real Hᶜ * a ≤ e * |a| :=
    (mul_le_mul_of_nonneg_left (le_abs_self a) measureReal_nonneg).trans
      (mul_le_mul_of_nonneg_right hP (abs_nonneg _))
  have hx := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) n)
  rw [probReal_compl_eq_one_sub hH] at hx
  have hc : P.real H ≤ 1 := by simpa using measureReal_mono (μ := P) (subset_univ H)
  linarith only [he,prior_cost h₁ hH hQ,hx,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ 3 * η * n by positivity)]

end Spare

section Bill

open Likelihood

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ξ Ω B C W : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W}
    {r : Ξ × Ω → C} {f : Ξ × B → C} {S : Set (Ξ × Ω)} {K β l : ℝ≥0∞}

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace C] {s η t a : ℝ} {n : ℕ}

/-- No equality of the two exponents is presumed. -/
theorem excess_bill (hb : Measurable b) (hw : Measurable w) (hf : Measurable f)
    (hS : MeasurableSet S) (H : ∀ᵐ z ∂ν,
      Cells μ (fun x ↦ f (z,b x)) w (Prod.mk z ⁻¹' S)
        (mass ((t+η)*n)) (mass ((η-(a+t))*n)))
    (h : klDiv (μ.map (fun x ↦ (b x,w x))) ((μ.map b).prod (μ.map w)) =
      n • ENNReal.ofReal s)
    (hs : 0 ≤ s) (hη : 0 ≤ η) :
    remaining ν μ b w f ≠ ⊤ ∧
    (remaining ν μ b w f).toReal ≤
      (s-a + ((ν.prod μ).real Sᶜ + exp (-η*n))*|a| + 3*η)*n + log 2 := by
  letI := upgradeStandardBorel C
  let g := f ∘ observation (Ξ := Ξ) b
  have hg : Measurable g := hf.comp (observed hb)
  haveI := Measure.isProbabilityMeasure_map (μ := ν.prod μ) (marked_m hg).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  haveI : IsProbabilityMeasure ((ν.prod μ).map (fun x ↦ (Likelihood.marked g x,w x.2))) :=
    Measure.isProbabilityMeasure_map ((marked_m hg).prodMk (hw.comp measurable_snd)).aemeasurable
  have he := (reference_split ν hb hw hf).trans h
  have hk := reference_prior (μ := μ) ν hg hw (mass ((t+2*η)*n)) (mass ((η-(a+t))*n))
  rw [mass_mul,show (t+2*η)*n + (η-(a+t))*n = -((a-3*η)*n) by ring] at hk
  have hu := reference_failure (μ := μ) hg hw hS H (mass ((t+2*η)*n))
    (by rw [cancel_list]; exact ENNReal.ofReal_ne_top)
  rw [cancel_list,show (mass (-η*n)).toReal = exp (-η*n) from
    ENNReal.toReal_ofReal (exp_pos _).le] at hu
  exact remaining_bound (covers_m hg) hs hη hu hk he

end Bill

section SlackLimit

variable {s a : ℝ} {H : ℕ → ℝ≥0∞}

/-- A limsup statement without a finiteness convention for the real part. -/
def AtMost (H : ℕ → ℝ≥0∞) (v : ℝ) :=
  (∀ n, H n ≠ ⊤) ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (H n).toReal / n < v + ε

lemma AtMost.nonneg (h : AtMost H a) : 0 ≤ a := by
  by_contra! he
  obtain ⟨n,hn⟩ := (h.2 (-a) (neg_pos.mpr he)).exists
  have hh : 0 ≤ (H n).toReal / n := by positivity
  linarith

lemma AtMost.vanish (h : AtMost H 0) :
    Tendsto (fun n ↦ (H n).toReal / n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun z hz ↦ Eventually.of_forall (fun n ↦ hz.trans_le (by positivity)),?_⟩
  intro z hz
  simpa only [zero_add] using h.2 z hz

theorem limit_bound (hf : ∀ n, H n ≠ ⊤) (he : ∀ η : ℝ, 0 < η →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (H n).toReal ≤ (s-a + (e n + exp (-η*n))*|a| + 3*η)*n + log 2) :
    AtMost H (s-a) := by
  refine ⟨hf,?_⟩
  intro ε hε
  let η := ε / 6
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨e,h₁,h₂⟩ := he η hη
  have hh := tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hη))
  have hx : Tendsto (fun n : ℕ ↦ log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ ↦ s-a + (e n + exp (-η*n))*|a| + 3*η + log 2 / n)
      atTop (𝓝 (s-a + 3*η)) := by
    simpa only [Function.comp_def,zero_add,zero_mul,add_zero] using
      ((((h₁.add hh).mul_const |a|).const_add (s-a)).add_const (3*η)).add hx
  have hlt : s-a + 3*η < s-a + ε := by unfold η; linarith
  filter_upwards [h₂,hL.eventually (gt_mem_nhds hlt),eventually_gt_atTop 0] with n hn ht hp
  apply lt_of_le_of_lt _ ht
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact hn

end SlackLimit

section Saturation

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Likelihood LocalTest.Masked.CutRecovery
variable {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] [∀ n, StandardBorelSpace (W n)]
    [∀ n, Nonempty (W n)] {w : ∀ n, Ω → W n}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [PseudoMetricSpace Y] [StandardBorelSpace Y] [Nonempty Y] {s : ℝ}

/-- The information not captured by an actual grid is at most the
difference between the exact information and the geometric lower bound. -/
theorem Patches.rate (H : Patches ν μ b f w c t)
    (hf : Measurable f) (hb : Measurable b) (hw : ∀ n, Measurable (w n))
    (hz : ∀ᵐ z ∂ν, ControlsDistance f z) (hl : ∀ᵐ x ∂μ, Lower μ b D x)
    (ht : 0 < t) (hs : 0 ≤ s)
    (hi : ∀ n, klDiv (μ.map (fun x ↦ (b x,w n x))) ((μ.map b).prod (μ.map (w n))) =
      n • ENNReal.ofReal s) :
    AtMost (fun n ↦ remaining ν μ b (w n) (report f t n)) (s - available D t c) := by
  apply limit_bound
  · intro n
    have h := (reference_split ν hb (hw n) (report_m hf t n)).trans (hi n)
    apply ne_top_of_le_ne_top _ ((le_add_self).trans_eq h)
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  intro η hη
  obtain ⟨S,hS,hg⟩ := H.probabilities hf hb hz hl ht hη
  refine ⟨_,hS,?_⟩
  filter_upwards [hg] with n hn
  exact (excess_bill hb (hw n) (report_m hf t n) hn.1 hn.2 (hi n) hs hη.le).2

theorem saturation {E : ℕ → ℝ≥0∞} (h : AtMost E (s - available D t c)) :
    D*t ≤ s + payment c t ∧
    (s + payment c t ≤ D*t → Tendsto (fun n ↦ (E n).toReal / n) atTop (𝓝 0)) := by
  have he : available D t c ≤ s := sub_nonneg.mp h.nonneg
  refine ⟨sub_le_iff_le_add.mp he,?_⟩
  intro ha
  have hh : s = available D t c := le_antisymm (le_sub_iff_add_le.mpr ha) he
  rw [hh,sub_self] at h
  exact h.vanish

end Saturation

section IndexCost

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

/-- At a repeated speed any portion of the tied axes may be put on the left. -/
lemma price_at_cut {S : Finset (Fin m)}
    (h₁ : ∀ i ∈ S, c i ≤ t) (h₂ : ∀ i ∉ S, t ≤ c i) :
    payment c t = S.card*t - ∑ i ∈ S, c i := by
  have he : payment c t = ∑ i ∈ S, gaps c t i := by
    apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    exact fun i _ hi ↦ max_eq_right (sub_nonpos.mpr (h₂ i hi))
  rw [he,show ∑ i ∈ S, gaps c t i = ∑ i ∈ S, (t-c i) from
    Finset.sum_congr rfl fun i hi ↦ max_eq_left (sub_nonneg.mpr (h₁ i hi)),
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]

lemma price_at_index (hc : Monotone c) (i : Fin m) :
    payment c (c i) = i.val*c i - ∑ j ∈ Finset.Iio i, c j := by
  rw [price_at_cut (S := Finset.Iio i)
    (fun j hj ↦ hc (Finset.mem_Iio.mp hj).le)
    (fun j hj ↦ hc (le_of_not_gt fun h ↦ hj (Finset.mem_Iio.mpr h)))]
  simp

variable {D s : ℝ}

theorem at_index {H : ℕ → ℝ≥0∞} (hc : Monotone c) (i : Fin m)
    (h : AtMost H (s - available D (c i) c)) :
    (∑ j ∈ Finset.Iio i, c j) + (D-i.val)*c i ≤ s ∧
    (s ≤ (∑ j ∈ Finset.Iio i, c j) + (D-i.val)*c i →
      Tendsto (fun n ↦ (H n).toReal / n) atTop (𝓝 0)) := by
  obtain ⟨hu,hv⟩ := saturation h
  rw [price_at_index hc i] at hu hv
  exact ⟨by linarith,fun h ↦ hv (by linarith)⟩

end IndexCost

end Mesh
end
