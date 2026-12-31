import Signal.Path

/-! # Comparison kernels and exponential masses at a typical point -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section Mixture

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y}

def mixture (κ : Kernel Y ℝ) (v : Ω → Y) (H : Ω → ℝ → ℝ≥0∞) (x : Ω) :=
  ∫⁻ u, H x u ∂κ (v x)

lemma mixture_m (κ : Kernel Y ℝ) [IsMarkovKernel κ] (hv : Measurable v)
    {H : Ω → ℝ → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    Measurable (mixture κ v H) := by
  simpa only [Kernel.comap_apply, mixture] using
    (hH.lintegral_kernel_prod_right (κ := κ.comap v hv))

/-- The proposal distribution can be any probability kernel on the record,
including the original conditional law of the unseen point. -/
theorem mixture_budget [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    (κ : Kernel Y ℝ) [IsMarkovKernel κ] (hv : Measurable v)
    {H : Ω → ℝ → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    (hh : ∀ᵐ y ∂μ.map v, ∀ u, (∫⁻ x, H x u ∂posterior μ v id y) ≤ 1) :
    (∫⁻ x, mixture κ v H x ∂μ) ≤ 1 := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hv.aemeasurable
  let F : Y × Ω → ℝ≥0∞ := fun z ↦ mixture κ v H z.2
  have hF : Measurable F := (mixture_m κ hv hH).comp measurable_snd
  calc
    _ = ∫⁻ z, F z ∂μ.map (fun x ↦ (v x, id x)) :=
      (lintegral_map hF (hv.prodMk measurable_id)).symm
    _ = ∫⁻ y, ∫⁻ x, F (y,x) ∂posterior μ v id y ∂μ.map v := by
      rw [joint_posterior measurable_id, Measure.lintegral_compProd hF]
    _ ≤ ∫⁻ _y, 1 ∂μ.map v := by
      apply lintegral_mono_ae
      filter_upwards [hh,posterior_fibre μ hv] with y hy hf
      calc
        _ = ∫⁻ x, ∫⁻ u, H x u ∂κ y ∂posterior μ v id y := by
          apply lintegral_congr_ae
          filter_upwards [hf] with x hx
          simp only [F, mixture, hx]
        _ = ∫⁻ u, ∫⁻ x, H x u ∂posterior μ v id y ∂κ y :=
          lintegral_lintegral_swap hH.aemeasurable
        _ ≤ ∫⁻ _u, 1 ∂κ y := lintegral_mono hy
        _ = 1 := by simp
    _ = 1 := by simp

end Mixture

section Exceptions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma cancel_exp {a b : ℝ} {m : ℝ≥0∞} (h : mass a * m ≤ mass b) :
    m ≤ mass (b-a) := by
  apply (ENNReal.mul_le_mul_iff_right (a := mass a)
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top).mp
  rwa [mass_mul, show a + (b-a) = b by ring]

theorem sparse {H : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (H n))
    (hf : ∀ n, (∫⁻ x, H n x ∂μ) ≤ 1) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, H n x ≤ mass (a*n) := by
  let E := fun n : ℕ ↦ {x | mass (a*n) ≤ H n x}
  have hE (n : ℕ) : μ (E n) ≤ mass (-a) ^ n := by
    have hg : mass (a*n) * μ (E n) ≤ mass 0 := by
      simpa only [mass,exp_zero,ENNReal.ofReal_one] using
        ((mul_meas_ge_le_lintegral (μ := μ) (hm n) (mass (a*n))).trans (hf n))
    refine (cancel_exp hg).trans_eq ?_
    rw [mass, mass, ← ENNReal.ofReal_pow (exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have h : mass (-a) < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hs : (∑' n : ℕ, mass (-a)^n) ≠ ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr h).ne'
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum hE))]
    with x hx
  filter_upwards [hx] with n hn
  exact (lt_of_not_ge hn).le

theorem from_mixture (κ : Kernel Ω ℝ) {x : Ω}
    {H : ℝ → ℝ≥0∞} (hm : Measurable H) {a b R z : ℝ}
    (hp : ∀ u, |z-u| < R → mass a ≤ H u)
    (hb : (∫⁻ u, H u ∂κ x) ≤ mass b) :
    κ x {u | dist u z < R} ≤ mass (b-a) := by
  apply cancel_exp
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) (zero_le _)) ((mul_meas_ge_le_lintegral hm _).trans hb)
  intro u hu
  change dist u z < R at hu
  rw [dist_comm,Real.dist_eq] at hu
  exact hp u hu

end Exceptions

section Centres

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}

variable {Z c : Ω → ℝ} {m F : (Y × A) × ℝ → ℝ} {ε r J : ℝ}

/-- At the true location even an alternative distribution chosen from
the record has exponentially little mass. The exceptional set may
depend on the choice of the comparison kernel. -/
theorem thin (D : Record μ v T a) (W : Witness (posterior μ v a))
    (ht : Ergodic T μ) (hz : Measurable Z) (hm : Measurable m)
    (hc : Measurable c) (hi : Integrable c μ)
    (h : ∀ᵐ x ∂μ, Tracks v a T Z c m x)
    (hε : 0 < ε) (he : ε ≤ 1/2)
    (hp : 4*ε < ∫ x, reading W v a Z x ∂μ) (hr : max 0 (∫ x, c x ∂μ) < r)
    (hJ : J < ε^2) (κ : Kernel Y ℝ) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      κ (v x) {u | dist u (Z x) < Mesh.depth r n} ≤ mass (-J*n) := by
  let B := W.bet ε hm
  let H := capital B v a T
  have hf : ∀ n, Measurable (Function.uncurry (H n)) := capital_pair_m B D
  have hb : ∀ n, (∫⁻ x, mixture κ v (H n) x ∂μ) ≤ 1 := by
    intro n
    apply mixture_budget κ D.observable (hf n)
    apply budget D B
    exact ae_of_all _ fun y ↦ W.fair (by rw [abs_of_pos hε]; linarith) hm y
  have hs := sparse (fun n ↦ mixture_m κ D.observable (hf n)) hb (sub_pos.mpr hJ)
  have hh := return_estimate W ht D.observable D.letter hz hm hc hi h hε he hp hr
  filter_upwards [hs,hh] with x hx hy
  filter_upwards [hx,hy] with n hn hg
  have hM : Measurable (H n x) := (hf n).comp (measurable_const.prodMk measurable_id)
  have hu := from_mixture κ (x := v x) hM hg hn
  rwa [show (ε^2-J)*n-ε^2*n = -J*n by ring] at hu

end Centres

end Signal
end
