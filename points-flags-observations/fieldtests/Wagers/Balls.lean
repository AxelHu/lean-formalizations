import Wagers.Budget

/-! # Testing a whole ball against an arbitrary comparison law -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Mixture

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
section Mixture

variable {Ω Y V : Type*} [MeasurableSpace V] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y}

def mixture (κ : Kernel Y V) (v : Ω → Y) (H : Ω → V → ℝ≥0∞) (x : Ω) :=
  ∫⁻ u, H x u ∂κ (v x)

lemma mixture_m (κ : Kernel Y V) [IsMarkovKernel κ] (hv : Measurable v)
    {H : Ω → V → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    Measurable (mixture κ v H) := by
  simpa only [Kernel.comap_apply, mixture] using
    (hH.lintegral_kernel_prod_right (κ := κ.comap v hv))

/-- The proposal distribution can be any probability kernel on the record,
including the original conditional law of the unseen point. -/
theorem mixture_budget [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    (κ : Kernel Y V) [IsMarkovKernel κ] (hv : Measurable v)
    {H : Ω → V → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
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

section Radii

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MetricSpace V]

theorem from_mixture (κ : Kernel Ω V) {x : Ω}
    {H : V → ℝ≥0∞} (hm : Measurable H) {a b R : ℝ} {z : V}
    (hp : ∀ u, dist u z < R → mass a ≤ H u)
    (hb : (∫⁻ u, H u ∂κ x) ≤ mass b) :
    κ x {u | dist u z < R} ≤ mass (b-a) := by
  apply Signal.cancel_exp
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) (zero_le _)) ((mul_meas_ge_le_lintegral hm _).trans hb)
  intro u hu
  change dist u z < R at hu
  exact hp u hu

/-- No differentiability of the conditional distribution is required. -/
theorem between_scales {ρ : Measure V} [IsProbabilityMeasure ρ]
    {z : V} {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, ρ {u | dist u z < Mesh.depth r n} ≤ mass (-a*n)) :
    Mesh.Lower ρ id (a/r) z := by
  intro s hs
  have hgap : 0 < a-s*r := sub_pos.mpr ((lt_div_iff₀ hr).mp hs)
  have hpay := tendsto_natCast_atTop_atTop.const_mul_atTop hgap
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (hpay.eventually (eventually_ge_atTop (s*r))))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Mesh.depth_pos r N))] with δ hδ hd
  change 0 < δ at hδ
  change δ < exp (-r*N) at hd
  have hl := Real.log_lt_log hδ hd
  rw [Real.log_exp] at hl
  let n := ⌊-log δ / r⌋₊
  have h₁ : (N : ℝ) ≤ -log δ / r := (le_div_iff₀ hr).mpr (by linarith)
  have hn : N ≤ n := Nat.le_floor h₁
  obtain ⟨hm,hq⟩ := hN n hn
  have h₂ := Nat.floor_le (le_trans (Nat.cast_nonneg N) h₁)
  have h₃ : (n : ℝ) * r ≤ -log δ := (le_div_iff₀ hr).mp h₂
  have h₄ : -log δ < ((n : ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have he : δ ≤ Mesh.depth r n := by
    rw [Mesh.depth, ← Real.log_le_log_iff hδ (exp_pos _), Real.log_exp]
    linarith
  refine (measure_mono (show {u | dist (id u) (id z) < δ} ⊆
    {u | dist u z < Mesh.depth r n} from fun _ hu ↦ lt_of_lt_of_le hu he)).trans
    (hm.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [Real.rpow_def_of_pos hδ, Real.exp_le_exp]
  rcases le_total 0 s with hp|hp
  · linarith only [hq,mul_le_mul_of_nonneg_left h₄.le hp]
  · have hδ' : log δ ≤ 0 := by linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (Nat.cast_nonneg n)).trans (mul_nonneg_of_nonpos_of_nonpos hδ' hp)

end Radii

end Mixture

section Ball

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A]
variable [MetricSpace V] {α γ : ℝ}

theorem payment_bound (D : Record μ v T a) (hm : Measurable M)
    {H : ℕ → ℕ → (Y × V) × A → ℝ} (hg : ∀ n t, Measurable (H n t))
    (hb : ∀ n t, Fair (posterior μ v a) (H n t)) {N : ℕ → ℕ}
    (ha : 0 < α) (hc : α < γ)
    (hs : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ z, dist z (Z x) < Mesh.depth 1 n →
      mass (γ*n) ≤ paid v a T M (H n) 0 (N n) x z)
    (κ : Kernel Y V) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id α (Z x) := by
  let B := fun n ↦ paid v a T M (H n) 0 (N n)
  have hB (n) : Measurable (Function.uncurry (B n)) := paid_m D hm (hg n) 0 (N n)
  have hi (n) : (∫⁻ x, mixture κ v (B n) x ∂μ) ≤ 1 :=
    mixture_budget κ D.observable (hB n) (budget D hm (hg n) (hb n) 0 (N n))
  have h' := Signal.sparse (fun n ↦ mixture_m κ D.observable (hB n)) hi (sub_pos.mpr hc)
  filter_upwards [hs,h'] with x hx hx'
  rw [← div_one α]
  apply between_scales ha zero_lt_one
  filter_upwards [hx,hx'] with n hn hn'
  have hp : Measurable (B n x) := (hB n).comp (measurable_const.prodMk measurable_id)
  exact (from_mixture κ hp hn hn').trans_eq
    (congrArg mass (show (γ-α)*n-γ*n = -α*n by ring))

end Ball

end Wagers
end
