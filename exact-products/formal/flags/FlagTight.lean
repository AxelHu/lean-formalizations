import FlagMoments

/-! An unbounded measurable transfer function cannot generate a nonzero
bounded stationary martingale difference sequence by telescoping. -/

noncomputable section
namespace FlagRecovery.Slope
open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Tight (μ : Measure Ω) (M : ℕ → Ω → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n, μ.real {x | K < |M n x|} < ε

theorem coboundary_tight {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Measurable f) :
    Tight μ (fun n x => f x - f (T^[n] x)) := by
  intro ε he
  let E (n : ℕ) := {x | (n:ℝ) < |f x|}
  have ms (n) : MeasurableSet (E n) := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have anti : Antitone E := by
    intro i j hij x hx
    exact lt_of_le_of_lt (Nat.cast_le.mpr hij : (i:ℝ) ≤ (j:ℝ)) hx
  have empty : ⋂ n, E n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |f x|
    exact hn.not_gt (mem_iInter.mp hx n)
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (ms i).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at h
  have h' : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp h
  obtain ⟨k,hk⟩ := (h'.eventually (gt_mem_nhds (half_pos he))).exists
  refine ⟨2*(k:ℝ), fun n => ?_⟩
  have sub : {x | 2*(k:ℝ) < |f x - f (T^[n] x)|} ⊆ E k ∪ (T^[n] ⁻¹' E k) := by
    intro x hx
    change 2*(k:ℝ) < |f x - f (T^[n] x)| at hx
    change (k:ℝ) < |f x| ∨ (k:ℝ) < |f (T^[n] x)|
    by_contra! h0
    linarith [abs_sub (f x) (f (T^[n] x))]
  refine lt_of_le_of_lt ((measureReal_mono sub).trans (measureReal_union_le _ _)) ?_
  rw [(hT.iterate n).measureReal_preimage (ms k).nullMeasurableSet]
  linarith

/-- A truncation estimate, valid at each time n. -/
theorem truncate {X : Ω → ℝ} (hx : Measurable X)
    (h2 : Integrable (fun x => X x ^ 2) μ)
    (h4 : Integrable (fun x => X x ^ 4) μ)
    {t : ℝ} (ht : 0 ≤ t) (K : ℝ) :
    2*t*(∫ x, X x ^ 2 ∂μ) ≤
      (∫ x, X x ^ 4 ∂μ) + 2*t*K^2 + μ.real {x | K < |X x|} * t^2 := by
  let F := {x | K < |X x|}
  have mf : MeasurableSet F := measurableSet_lt measurable_const (continuous_abs.measurable.comp hx)
  have i : Integrable (fun _ : Ω => 2*t*K^2) μ := integrable_const _
  have j := (integrable_const (μ := μ) (t^2)).indicator mf
  have a : (∫ x, 2*t*X x ^ 2 ∂μ) ≤
      ∫ x, X x ^ 4 + 2*t*K^2 + F.indicator (fun _ => t^2) x ∂μ := by
    refine integral_mono (h2.const_mul _) ((h4.add i).add j) ?_
    intro x
    dsimp only
    by_cases h : x ∈ F
    · rw [indicator_of_mem h]
      nlinarith only [sq_nonneg (X x ^ 2-t), mul_nonneg ht (sq_nonneg K)]
    · rw [indicator_of_notMem h]
      have hz : |X x| ≤ K := le_of_not_gt h
      have hs : X x ^ 2 ≤ K^2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
      nlinarith only [mul_le_mul_of_nonneg_left hs ht, sq_nonneg (X x ^ 2)]
  erw [integral_const_mul, integral_add (h4.add i) j, integral_add h4 i,
      integral_const, probReal_univ, one_smul, integral_indicator_const _ mf,
      smul_eq_mul] at a
  exact a

variable {d : ℕ → Ω → ℝ} {B v : ℝ}

/-- No integrability assumption on the transfer function is needed. -/
theorem Differences.rigid (h : Differences μ d B v) (tight : Tight μ (partialSum d)) :
    v = 0 := by
  have hv := h.nonneg
  by_contra hne
  have vp : 0 < v := lt_of_le_of_ne hv (Ne.symm hne)
  let C := 8*B^2*v+3*B^4
  have hc : 0 ≤ C := by unfold C; positivity
  let R := (C+1)/v
  have hr : 0 < R := by unfold R; positivity
  have hr' : R*v = C+1 := div_mul_cancel₀ _ vp.ne'
  obtain ⟨K, hk⟩ := tight (1/R^2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (2*R*K^2)
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have e := truncate (h.measSum n) (h.intPow n 2) (h.intPow n 4)
    (mul_nonneg hr.le np.le) K
  rw [h.secondSum] at e
  have b := (lt_div_iff₀ (show 0 < R^2 by positivity)).mp (hk n)
  have c : (∫ x, partialSum d n x ^ 4 ∂μ) ≤ C*(n:ℝ)^2 := h.fourthSum n
  nlinarith only [e, c, mul_lt_mul_of_pos_right b (pow_pos np 2),
    mul_lt_mul_of_pos_right hn np, congrArg (fun x => x * (n:ℝ)^2) hr',
    mul_nonneg hc (sq_nonneg (n:ℝ))]

theorem coboundary_vanishes (h : Differences μ d B v)
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (tel : ∀ n, ∀ᵐ x ∂μ, partialSum d n x = f x - f (T^[n] x)) (n : ℕ) :
    ∀ᵐ x ∂μ, d n x = 0 := by
  have ht : Tight μ (partialSum d) := by
    intro ε he
    obtain ⟨K, hk⟩ := coboundary_tight hT hf ε he
    refine ⟨K, fun i => ?_⟩
    have e : {x | K < |partialSum d i x|} =ᵐ[μ] {x | K < |f x - f (T^[i] x)|} := by
      filter_upwards [tel i] with x hx
      change (K < |partialSum d i x|) = (K < |f x - f (T^[i] x)|)
      rw [hx]
    rw [measureReal_congr e]
    exact hk i
  have a := (integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg (d n x)) (h.intSecond n)).mp ((h.second n).trans (h.rigid ht))
  filter_upwards [a] with x hx
  exact sq_eq_zero_iff.mp hx

/-- In particular it suffices to have the telescoping identity one step at
a time. The real transfer f may include the continuous centering term. -/
theorem one_step (h : Differences μ d B v)
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (diff : ∀ n, ∀ᵐ x ∂μ, d n x = f (T^[n] x) - f (T^[n+1] x)) (n : ℕ) :
    ∀ᵐ x ∂μ, d n x = 0 := by
  refine coboundary_vanishes h hT hf ?_ n
  intro i
  induction i with
  | zero => exact Eventually.of_forall (fun x => by simp [partialSum])
  | succ i ih =>
    filter_upwards [ih, diff i] with x hi hd
    change partialSum d i x + d i x = _
    rw [hi, hd]
    ring

end FlagRecovery.Slope
