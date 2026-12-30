import PosteriorDensities
import LossyObservations
import BinaryExperiments

/-! ### PosteriorBound -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

variable {Y S X : Type*} [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] {μ : Measure Y} [IsProbabilityMeasure μ]
    {K : Kernel Y S} {P : Kernel (Y × S) X} {Q : Kernel Y X}
    [IsMarkovKernel K] [IsMarkovKernel P] [IsMarkovKernel Q]

def withData (K : Kernel Y S) (P : Kernel (Y × S) X) (Q : Kernel Y X) (y : Y) :=
  ∫⁻ s, sliceInfo P Q (y,s) ∂K y

omit [Nonempty X] in
lemma information_eq (ha : (μ ⊗ₘ K ⊗ₘ P) ≪ (μ ⊗ₘ K ⊗ₘ coarse Q S)) :
    klDiv (μ ⊗ₘ K ⊗ₘ P) (μ ⊗ₘ K ⊗ₘ coarse Q S) =
      ∫⁻ y, withData K P Q y ∂μ := by
  unfold withData
  rw [PairCost.conditional_kl ha, ← Measure.lintegral_compProd (measurable_sliceInfo P Q)]
  apply lintegral_congr_ae
  filter_upwards [ha.kernel_of_compProd] with z hz
  rw [klDiv_eq_lintegral_klFun_of_ac hz]
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := coarse Q S)
    (a := z)] with x hx
  unfold PairCost.loss
  rw [hx]

open PairCost

def miss (c : Y × (X × X) → ℝ≥0∞) (z : (Y × S) × (X × X)) := 1 - c (z.1.1,z.2)

theorem posterior_bound (h : (μ ⊗ₘ K ⊗ₘ P).map (fun z ↦ (z.1.1,z.2)) = μ ⊗ₘ Q)
    {c : Y × (X × X) → ℝ≥0∞} (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (T : Plane) (N : ℕ) (hn : 0 < N) :
    ENNReal.ofReal T.A ≤ bound T N
      (klDiv (μ ⊗ₘ K ⊗ₘ P) (μ ⊗ₘ K ⊗ₘ coarse Q S))
      (compare μ Q Q c) (compare (μ ⊗ₘ K) P P (miss c)) := by
  by_cases ha : (μ ⊗ₘ K ⊗ₘ P) ≪ (μ ⊗ₘ K ⊗ₘ coarse Q S)
  · have hf : Measurable (miss c : (Y × S) × (X × X) → ℝ≥0∞) :=
      (measurable_const (a := (1 : ℝ≥0∞))).sub (measurable_liftCost measurable_fst hc)
    have he := measurable_atCost (P := P) (Q := P) hf
    unfold PairCost.compare
    rw [information_eq ha, Measure.lintegral_compProd he]
    apply average_bound T N (measurable_atCost hc) (he.lintegral_kernel_prod_right' (κ := K))
    filter_upwards [tower_channel h ha] with y hy
    exact hy.estimate (c := fun z ↦ c (y,z)) (hc.comp measurable_prodMk_left)
      (fun z ↦ hl (y,z)) T N hn
  simp [klDiv_of_not_ac ha, bound]

end FlagRecovery.Polygon
end

/-! ### PosteriorExperiment -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {c : Y × (Z × Z) → ℝ≥0∞}

/-- Any test of two samples, with and without extra information.
The same test may depend measurably on the original observation. -/
theorem polygon (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (T : Plane) (N : ℕ) (hn : 0 < N) :
    ENNReal.ofReal T.A ≤ bound T N (excess μ v a g) (dispersion μ v g c)
      (dispersion μ (fun x ↦ (v x,a x)) g (miss c)) := by
  let w := fun x ↦ (v x,a x)
  let K := posterior μ v a
  let Q := posterior μ v g
  let P := posterior μ w g
  have hw := hv.prodMk ha
  haveI := Measure.isProbabilityMeasure_map hv.aemeasurable (μ := μ)
  have h : (μ.map v ⊗ₘ K ⊗ₘ P).map (fun z ↦ (z.1.1,z.2)) = μ.map v ⊗ₘ Q := by
    unfold K P Q w
    rw [← joint_posterior ha,← joint_posterior hg,← joint_posterior hg,
      Measure.map_map (by fun_prop) (hw.prodMk hg)]
    rfl
  have h' := posterior_bound h hc hl T N hn
  unfold K P Q w at h'
  rw [← joint_posterior ha,← joint_posterior hg] at h'
  exact h'

variable [StandardBorelSpace Y] [Nonempty Y] {T : Ω → Ω} {H : (Y × A) × Z → Z}

/-- Give the observer the actual first n letters. Even a forward-only
target obeys the polygon with the one-step budget multiplied by n. -/
theorem prefix_polygon (D : Record μ v T a) (hg : Measurable g)
    (hH : Measurable H) (he : ∀ᵐ x ∂μ, H ((v (T x),a x),g (T x)) = g x)
    (hc : Measurable c) (hl : ∀ z, c z ≤ 1) (n : ℕ)
    (L : Plane) (N : ℕ) (hn : 0 < N) :
    ENNReal.ofReal L.A ≤ bound L N (n • excess μ v a g) (dispersion μ v g c)
      (dispersion μ (fun x ↦ (v x,takeWord n (tape T a x))) g (miss c)) := by
  have ha := (measurable_takeWord n).comp (measurable_tape D.shift D.letter)
  exact (polygon D.observable ha hg hc hl L N hn (μ := μ)).trans <|
    add_le_add_left (add_le_add_left (prefix_upper D hg hH he n) _) _

end FlagRecovery.Polygon
end

/-! ### PolygonLimits -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

theorem real_bound (P : Plane) (N : ℕ) {I q e : ℝ≥0∞}
    (hI : I ≠ ∞) (hq : q ≠ ∞) (he : e ≠ ∞)
    (h : ENNReal.ofReal P.A ≤ bound P N I q e) :
    P.A ≤ I.toReal + (P.B*q.toReal + P.L N * e.toReal) + (P.B+2)/N := by
  have hb := P.nonneg
  have hp := P.slope_nonneg (N : ℝ)
  unfold bound at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul] at hr
  rw [ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal
    (show 0 ≤ (P.B+2)/N by positivity)] at hr
  rw [ENNReal.toReal_ofReal' ] at hr
  exact (le_max_left _ _).trans hr

/-- All the supporting lines, with no common rate of convergence
required between the error probability and the information. -/
theorem lower_limit {I q e : ℕ → ℝ≥0∞} (hI : ∀ j, I j ≠ ∞)
    (hq : ∀ j, q j ≤ 1) (he : ∀ j, e j ≤ 1)
    (h : ∀ j (P : Plane) (N : ℕ), 0 < N →
      ENNReal.ofReal P.A ≤ bound P N (I j) (q j) (e j))
    {H : ℝ} (hbudget : ∀ u : ℝ, H < u → ∀ᶠ j in atTop, (I j).toReal ≤ u)
    (herr : Tendsto (fun j ↦ (e j).toReal) atTop (𝓝 0))
    (k : ℕ) (hk : 0 < k) :
    log k + tariff k / k ≤ H + tariff k * liminf (fun j ↦ (q j).toReal) atTop := by
  have hp : 0 < tariff k := (Nat.cast_pos.mpr hk).trans (tariff_bounds hk).1
  apply sub_le_iff_le_add'.mp
  rw [mul_comm (tariff k) (liminf _ _), ← div_le_iff₀ hp]
  have hge : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ (q j).toReal) := by
    refine ⟨0,?_⟩
    rw [eventually_map]
    exact Eventually.of_forall (fun _ ↦ ENNReal.toReal_nonneg)
  apply (le_liminf_iff (isCoboundedUnder_ge_of_le _ (x := (1 : ℝ))
    (fun j ↦ (ENNReal.toReal_mono ENNReal.one_ne_top (hq j)).trans ENNReal.toReal_one.le))
    hge).mpr
  intro y hy
  rw [lt_div_iff₀ hp] at hy
  let b := (log k + tariff k / k - H - y * tariff k)/3
  have hb : 0 < b := by unfold b; linarith only [hy]
  obtain ⟨N,hN,hsmall⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (tariff k+2)).eventually
      (gt_mem_nhds hb))).exists
  have hnoise : Tendsto (fun j ↦ penalty ↑N * (e j).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using herr.const_mul (penalty ↑N)
  filter_upwards [hbudget (H+b) (by linarith), hnoise.eventually (gt_mem_nhds hb)]
    with j hj he'
  have hh := real_bound (empirical (line k hk)) N (hI j)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hq j))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (he j)) (h j _ _ hN)
  simp only [empirical,line] at hh
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold b at *
  linarith only [hh,hj,he',hsmall]

end FlagRecovery.Polygon
end

/-! ### PosteriorFailure -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {c : Y × (Z × Z) → ℝ≥0∞}


lemma trial_cap {W : Type*} (E : Set W) (z : W) : event E z ≤ 1 := by
  by_cases h : z ∈ E <;> simp [event,h]

omit [StandardBorelSpace A] [Nonempty A] in
lemma fail_le (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    {G : Set ((Y × A) × Z)} (hG : MeasurableSet G)
    {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    (h : ∀ y u z z', ((y,u),z) ∈ G → ((y,u),z') ∈ G → (y,z,z') ∈ E) :
    let w := fun x ↦ (v x,a x)
    let e := (μ.map fun x ↦ (w x, g x)) Gᶜ
    dispersion μ w g (miss (event E)) ≤ e + e := by
  let w := fun x ↦ (v x,a x)
  have hw : Measurable w := hv.prodMk ha
  haveI := Measure.isProbabilityMeasure_map hw.aemeasurable (μ := μ)
  let E' := (fun z : (Y × A) × (Z × Z) ↦ (z.1.1,z.2)) ⁻¹' E
  have hE' : MeasurableSet E' := (measurable_fst.fst.prodMk measurable_snd) hE
  have hp := pair_success μ hw hg hG hE' (fun y z z' ↦ h y.1 y.2 z z')
  have he : dispersion μ w g (event E') + dispersion μ w g (miss (event E)) = 1 := by
    apply compare_complement (measurable_event hE')
    intro z
    have hz : event E' z = event E (z.1.1,z.2) := by
      by_cases e : (z.1.1,z.2) ∈ E <;> simp [event,E',e]
    rw [hz,miss]
    exact add_tsub_cancel_of_le (trial_cap E _)
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top (dispersion_le hw (trial_cap E') μ g)
  exact ENNReal.le_of_add_le_add_left hf (he.trans_le hp)

theorem certain (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (ht : dispersion μ (fun x ↦ (v x,a x)) g (miss c) = 0)
    (hi : excess μ v a g ≠ ∞) (P : Plane) :
    P.A ≤ (excess μ v a g).toReal + P.B * (dispersion μ v g c).toReal := by
  have hq := ne_top_of_le_ne_top ENNReal.one_ne_top (dispersion_le hv hl μ g)
  have hb := tendsto_const_div_atTop_nhds_zero_nat (P.B + 2)
  have hm : Tendsto (fun N : ℕ ↦ (excess μ v a g).toReal +
      P.B * (dispersion μ v g c).toReal + (P.B+2)/N) atTop
      (𝓝 ((excess μ v a g).toReal + P.B * (dispersion μ v g c).toReal)) := by
    simpa only [add_zero] using hb.const_add
      ((excess μ v a g).toReal + P.B * (dispersion μ v g c).toReal)
  apply ge_of_tendsto hm
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := polygon hv ha hg hc hl P N hN (μ := μ)
  rw [ht] at h
  simpa only [ENNReal.toReal_zero,mul_zero,add_zero] using
    real_bound P N hi hq ENNReal.zero_ne_top h

end FlagRecovery.Polygon
end
