import Jets.Finite

/-! # Zero displacements and the order on a scalar ray -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Jets
open LocalTest.Masked.Atlas

section Taylor

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ} {y : E} {n : ℕ}

lemma outside_estimate (p : FormalMultilinearSeries ℝ E ℝ) (n : ℕ)
    {r : ℝ} (hr : 0 < r) {v : E} (hv : r ≤ ‖v‖) :
    ‖p.partialSum n v‖ ≤ (∑ k ∈ range n, ‖p k‖ / r^(n-k)) * ‖v‖^n := by
  rw [Finset.sum_mul]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro k hk
  apply ((p k).le_opNorm _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le hv (n-k)) (pow_nonneg (norm_nonneg v) k)).trans
  rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hk).le]

lemma taylor_bound (h : HasFPowerSeriesAt f p y) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 (0:E), ‖f (y+v)-p.partialSum n v‖ ≤ C * ‖v‖^n := by
  obtain ⟨C,hc,hb⟩ := (h.isBigO_sub_partialSum_pow n).exists_pos
  refine ⟨C,hc,?_⟩
  simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hb.bound

/-- A bound on all displacements ending in a zero, including those
that leave the ball of convergence. -/
theorem zeros_bound (h : HasFPowerSeriesAt f p y) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, f (y+v) = 0 → ‖p.partialSum n v‖ ≤ C * ‖v‖^n := by
  obtain ⟨C,hc,hb⟩ := taylor_bound h n
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨max C (∑ k ∈ range n, ‖p k‖ / r^(n-k)),lt_of_lt_of_le hc (le_max_left _ _),?_⟩
  intro v hv
  rcases lt_or_ge ‖v‖ r with h₁|h₁
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hh := hf (y := v) (by simpa using h₁)
    simpa only [hv,zero_sub,norm_neg] using hh
  exact (outside_estimate p n hr h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Taylor

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ} {y : E} {n : ℕ}

/-- A direction with a nonzero scalar germ exists at every point
of the connected domain, including higher order zeros. -/
theorem has_ray {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U) (hy : y ∈ U)
    (hf : AnalyticOnNhd ℝ f U) (hn : ∃ z ∈ U, f z ≠ 0) :
    ∃ v : E, AnalyticAt ℝ (fun t : ℝ ↦ f (y+t • v)) 0 ∧
      ¬ ∀ᶠ t : ℝ in 𝓝 0, f (y+t • v) = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU y hy
  have hex : ∃ z ∈ ball y r, f z ≠ 0 := by
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := hn
    have hl : f =ᶠ[𝓝 y] (fun _ ↦ (0:ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds y hr] with u hu
      exact h u hu
    exact hz' (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hy hl hz)
  obtain ⟨z,hz,hz'⟩ := hex
  let T := fun t : ℝ ↦ y+t • (z-y)
  have ha : AnalyticOnNhd ℝ (f ∘ T) (Icc (0:ℝ) 1) := by
    intro t ht
    have he : T t ∈ ball y r := by
      rw [mem_ball,dist_eq_norm] at hz
      rw [mem_ball,dist_eq_norm]
      unfold T
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
    have hm : AnalyticAt ℝ T t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hf (T t) (hs he)).comp hm
  have h₀ := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨z-y,ha 0 h₀,?_⟩
  intro he
  have he' : f ∘ T =ᶠ[𝓝 0] (fun _ ↦ (0:ℝ)) := he
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Icc h₀ he' (right_mem_Icc.mpr zero_le_one)
  apply hz'
  simpa [T] using hh

end Line

section Ray

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ} {y : E} {n : ℕ}

variable {t : ℕ → ℝ} {e : ℕ}

lemma small_powers (ht : ∀ i, 0 < t i) (ht' : Tendsto t atTop (𝓝 0)) (he : e < n) :
    Tendsto (fun i ↦ (t i)^n / (t i)^e) atTop (𝓝 0) := by
  have h := ht'.pow (n-e)
  rw [zero_pow (Nat.sub_ne_zero_of_lt he)] at h
  apply h.congr'
  filter_upwards with i
  rw [pow_sub₀ _ (ht i).ne' he.le,div_eq_mul_inv]

lemma remainder_ray (hf : HasFPowerSeriesAt f p y)
    (ht : ∀ i, 0 < t i) (ht' : Tendsto t atTop (𝓝 0)) (he : e < n) (v : E) :
    Tendsto (fun i ↦ (f (y+t i • v)-p.partialSum n (t i • v)) / (t i)^e) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := taylor_bound hf n
  have hl := (small_powers ht ht' he).const_mul (C * ‖v‖^n)
  rw [mul_zero] at hl
  have hv := ht'.smul (tendsto_const_nhds (x := v))
  rw [zero_smul] at hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hl
  filter_upwards [hv.eventually hC] with i hi
  rw [norm_div,norm_pow,Real.norm_of_nonneg (ht i).le]
  refine (div_le_div_of_nonneg_right hi (pow_nonneg (ht i).le _)).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (ht i).le,mul_pow]
  ring

/-- A nonzero scalar analytic germ has
a finite order at which testing a positive sequence suffices. -/
theorem germ_order {G : ℝ → ℝ} (hg : AnalyticAt ℝ G 0)
    (h : ¬ ∀ᶠ z in 𝓝 (0:ℝ), G z = 0) :
    ∃ e : ℕ, ∃ c : ℝ, c ≠ 0 ∧ ∀ t : ℕ → ℝ, (∀ i, 0 < t i) →
      Tendsto t atTop (𝓝 0) → Tendsto (fun i ↦ G (t i) / (t i)^e) atTop (𝓝 c) := by
  obtain ⟨e,g,ha,hb,hn⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  refine ⟨e,g 0,hb,?_⟩
  intro t ht ht'
  apply (ha.continuousAt.tendsto.comp ht').congr'
  filter_upwards [ht'.eventually hn] with i hi
  rw [hi,sub_zero,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero e (ht i).ne')]
  rfl

end Ray

end LocalTest.Masked.Jets
end
