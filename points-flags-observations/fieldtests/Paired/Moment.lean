import Paired.Homogeneous

/-! # Stationary moments by clipping and a common compact cutoff -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Clip

variable {W : Type u} {X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    {p : Measure W} {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {Y : X → ℝ} {a C : ℝ}

theorem Motion.partial (b : Motion p μ Y a C) (ha : a < 1) (hC : 0 ≤ C)
    (hm : Measurable Y) (hn : ∀ x, 0 ≤ Y x) {M : ℝ} (hM : 0 ≤ M) :
    Integrable ({x | Y x ≤ M}.indicator Y) μ ∧
    (∫ x, ({x | Y x ≤ M}.indicator Y) x ∂μ) ≤ C / (1-a) := by
  let s := {x | Y x ≤ M}
  let f : X → ℝ := fun x ↦ min M (Y x)
  have hs : MeasurableSet s := measurableSet_le hm measurable_const
  have hi : Integrable (s.indicator Y) μ := by
    apply (integrable_const M).mono' (hm.indicator hs).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hn x)]
      exact hx
    rw [indicator_of_notMem hx,norm_zero]
    exact hM
  have hf : Integrable f μ := by
    apply (integrable_const M).mono' (measurable_const.min hm).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_min hM (hn x))]
    exact min_le_left ..
  have ht := b.law.integrable_comp_of_integrable hf
  have hp : (∫ x, (∫ w, (f ∘ b.step) (w,x) ∂p) ∂μ) ≤
      ∫ x, C + (f x - (1-a)*s.indicator Y x) ∂μ := by
    apply integral_mono_ae ht.integral_prod_right
      ((integrable_const C).add (hf.sub (hi.const_mul (1-a))))
    filter_upwards [ht.prod_left_ae] with x hx
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases hy : Y x ≤ M
    · have hu := (integral_mono hx (b.input x) (fun w ↦ min_le_right M _)).trans (b.drift x)
      rw [indicator_of_mem (show x ∈ s from hy),show f x = Y x from min_eq_right hy]
      linarith
    · have hu := integral_mono hx (integrable_const M) fun w ↦ min_le_left M _
      rw [integral_const,probReal_univ,one_smul] at hu
      rw [indicator_of_notMem (show x ∉ s from hy),show f x = M from min_eq_left (le_of_not_ge hy)]
      linarith
  have hj : Integrable (fun x ↦ f x - (1-a)*s.indicator Y x) μ := hf.sub (hi.const_mul _)
  rw [read_stationary b.law hf,integral_add (integrable_const C) hj,
    integral_sub hf (hi.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul] at hp
  refine ⟨hi,(le_div_iff₀ (sub_pos.mpr ha)).mpr ?_⟩
  change (∫ x, s.indicator Y x ∂μ) * (1-a) ≤ C
  linarith

end Clip

section Automatic

variable {W : Type u} {X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    {p : Measure W} {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {Y : X → ℝ} {a C : ℝ}

theorem Motion.stationary_moment (b : Motion p μ Y a C) (ha : a < 1) (hC : 0 ≤ C)
    (hm : Measurable Y) (hn : ∀ x, 0 ≤ Y x) : Integrable Y μ ∧
    (∫ x, Y x ∂μ) ≤ C/(1-a) := by
  let f : ℕ → X → ℝ := fun n ↦ {x | Y x ≤ (n:ℝ)}.indicator Y
  have hh (n : ℕ) : Integrable (f n) μ ∧ (∫ x, f n x ∂μ) ≤ C/(1-a) :=
    b.partial ha hC hm hn (by positivity)
  let F := fun n x ↦ ENNReal.ofReal (f n x)
  have hF : ∀ n, Measurable (F n) := fun n ↦
    (hm.indicator (measurableSet_le hm measurable_const)).ennreal_ofReal
  have hmono : Monotone F := by
    intro n m h x
    apply ENNReal.ofReal_le_ofReal
    unfold f
    by_cases hx : Y x ≤ (n:ℝ)
    · have hy := hx.trans (Nat.cast_le.mpr h)
      simp [hx,hy]
    · rw [indicator_of_notMem (show x ∉ {x | Y x ≤ (n:ℝ)} from hx)]
      exact Set.indicator_nonneg (fun y _ ↦ hn y) x
  have hu : (∫⁻ x, ENNReal.ofReal (Y x) ∂μ) ≤ ENNReal.ofReal (C/(1-a)) := by
    calc
      _ ≤ ∫⁻ x, ⨆ n, F n x ∂μ := by
        apply lintegral_mono
        intro x
        obtain ⟨n,hn'⟩ := exists_nat_gt (Y x)
        exact le_iSup_of_le n (by simp [F,f,hn'.le])
      _ ≤ _ := by
        rw [lintegral_iSup hF hmono]
        refine iSup_le fun n ↦ ?_
        have hn' : 0 ≤ᶠ[ae μ] f n := ae_of_all _ (Set.indicator_nonneg (fun y _ ↦ hn y))
        exact (ofReal_integral_eq_lintegral_ofReal (hh n).1 hn').symm.trans_le
          (ENNReal.ofReal_le_ofReal (hh n).2)
  have hnn := ae_of_all μ hn
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr
    (hu.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hC (sub_nonneg.mpr ha.le)))

end Automatic

section Tails

variable {W : Type*} [MeasurableSpace W] {p : Measure W}
    [IsProbabilityMeasure p] {ε : ℝ}

lemma tail_threshold {Y : W → ℝ} (s : Drift p Y) {L : ℝ} (hL : 0 ≤ L)
    (he : 0 < ε) : ∃ K, L ≤ K ∧ p.real {x | K < Y x} ≤ ε := by
  let K := L + (1 + ∫ x, Y x ∂p)/ε
  have hi : 0 ≤ ∫ x, Y x ∂p := integral_nonneg s.nn
  have hp : 0 < (1 + ∫ x, Y x ∂p)/ε := div_pos (add_pos_of_pos_of_nonneg zero_lt_one hi) he
  have hk : 0 < K := add_pos_of_nonneg_of_pos hL hp
  refine ⟨K,le_add_of_nonneg_right hp.le,?_⟩
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all p s.nn) s.finite K
  apply (measureReal_mono (show {x | K < Y x} ⊆ {x | K ≤ Y x} from fun x (h : K < Y x) ↦ show K ≤ Y x from h.le)).trans
  apply le_of_mul_le_mul_left (hh.trans ?_) hk
  unfold K
  rw [add_mul,div_mul_cancel₀ _ he.ne']
  linarith [mul_nonneg hL he.le]

omit [IsProbabilityMeasure p] in
lemma four_errors (A B C D : Set W)
    (hA : p.real A ≤ ε/32) (hB : p.real B ≤ ε/32)
    (hC : p.real C ≤ ε/32) (hD : p.real D ≤ ε/32) :
    p.real (A ∪ B ∪ C ∪ D) ≤ ε/8 := by
  linarith [measureReal_union_le (μ := p) A B,measureReal_union_le (μ := p) (A ∪ B) C,
    measureReal_union_le (μ := p) (A ∪ B ∪ C) D]

lemma accuracy {M : ℝ} (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ*(M+M)+δ*(1+M) ≤ ε := by
  let δ := ε/(1+3*M)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  have hh : δ*(1+3*M) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end Tails

end Paired
end
