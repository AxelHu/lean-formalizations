import Signal.Information
import Signal.Mixtures

/-! # A positive conditional dimension or exact recovery -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section AllRadii

/-- No differentiability of the conditional distribution is required. -/
theorem between_scales {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {z a r : ℝ} (ha : 0 < a) (hr : 0 < r)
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

end AllRadii

section LowerLaw

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}

variable {Z c : Ω → ℝ} {m F : (Y × A) × ℝ → ℝ} {r : ℝ}

/-- The same positive exponent works for every comparison kernel.
For each fixed kernel, the conclusion holds almost everywhere. -/
theorem dimension (D : Record μ v T a) (ht : Ergodic T μ) (hz : Measurable Z)
    (hF : Measurable F) (he : ∀ᵐ x ∂μ, Z x = F ((v (T x),a x),Z (T x)))
    (hm : Measurable m) (hc : Measurable c) (hi : Integrable c μ)
    (h : ∀ᵐ x ∂μ, Tracks v a T Z c m x)
    (htape : ∃ G : Y × (ℕ → A) → ℝ, Measurable G ∧ ∀ᵐ x ∂μ, G (v x,tape T a x) = Z x)
    (hnd : ¬∃ d : Y → ℝ, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = Z x) :
    ∃ J : ℝ, 0 < J ∧ ∀ r : ℝ, max 0 (∫ x, c x ∂μ) < r →
      ∀ κ : Kernel Y ℝ, IsMarkovKernel κ →
        ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id (J/r) (Z x) := by
  obtain ⟨W,hp⟩ := positive (refineRecord D hz hF he) htape hnd
  let b := ∫ x, reading W v a Z x ∂μ
  change 0 < b at hp
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2)
    (div_pos hp (by norm_num : (0:ℝ) < 4)))
  have he' := (lt_min_iff.mp hε').1.le
  have hp' : 4 * ε < b := by linarith only [(lt_min_iff.mp hε').2]
  refine ⟨ε^2,by positivity,?_⟩
  intro r hr κ hκ
  have hr' : 0 < r := (max_lt_iff.mp hr).1
  have hs (j : ℚ) : ∀ᵐ x ∂μ, 0 < (j : ℝ) → (j : ℝ) < ε^2 →
      Mesh.Lower (κ (v x)) id ((j : ℝ)/r) (Z x) := by
    by_cases hj : (j : ℝ) < ε^2
    · filter_upwards [thin D W ht hz hm hc hi h hε he' hp' hr hj κ] with x hx
      exact fun hj' _ ↦ between_scales hj' hr' hx
    · exact ae_of_all _ (fun _ _ hj' ↦ (hj hj').elim)
  filter_upwards [ae_all_iff.mpr hs] with x hx
  intro s hsr
  obtain ⟨j,hj,hj'⟩ := exists_rat_btwn (max_lt (by positivity : 0 < ε^2)
    ((lt_div_iff₀ hr').mp hsr))
  exact hx j (lt_of_le_of_lt (le_max_left _ _) hj) hj' s
    ((lt_div_iff₀ hr').mpr (lt_of_le_of_lt (le_max_right _ _) hj))

end LowerLaw

section Ambient

/-- Unit intervals with rational left endpoints give a countable system
of comparison laws whose interior ball mass is exactly twice the radius. -/
theorem ambient {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {Z : Ω → ℝ} {β : ℝ}
    (h : ∀ κ : Kernel Y ℝ, IsMarkovKernel κ →
      ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id β (Z x)) : β ≤ 1 := by
  let I := fun q : ℚ ↦ Ioo (q:ℝ) (q+1:ℝ)
  let ρ := fun q ↦ (volume : Measure ℝ).restrict (I q)
  have hq (q : ℚ) : ∀ᵐ x ∂μ, Mesh.Lower (ρ q) id β (Z x) := by
    haveI : IsProbabilityMeasure (ρ q) := by
      constructor
      simp [ρ,I,Real.volume_Ioo]
    simpa only [Kernel.const_apply] using h (Kernel.const Y (ρ q)) inferInstance
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr hq).exists
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (sub_lt_self (Z x) zero_lt_one)
  have hz : Z x ∈ I q := ⟨hq₂,by linarith⟩
  obtain ⟨δ,hδ,hi⟩ := Metric.isOpen_iff.mp isOpen_Ioo (Z x) hz
  by_contra! hb
  have ep : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
      with r h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨r,hr,hr₀,hr'⟩ := ((hx q 1 hb).and ep).exists
  change 0 < r at hr₀
  change r < δ at hr'
  change (volume.restrict (I q)) (ball (Z x) r) ≤ ENNReal.ofReal (r^(1:ℝ)) at hr
  rw [Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr
    ((ball_subset_ball hr'.le).trans hi),Real.volume_ball, Real.rpow_one] at hr
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr₀.le |>.mpr (by linarith : r < 2*r)).not_ge hr

theorem drift {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {Z : Ω → ℝ} {J c : ℝ}
    (hp : 0 < J)
    (h : ∀ r : ℝ, max 0 c < r → ∀ κ : Kernel Y ℝ, IsMarkovKernel κ →
      ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id (J/r) (Z x)) : J ≤ c := by
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hp hlt)
  have hq := (div_le_iff₀ (max_lt_iff.mp hr).1).mp (ambient (h r hr))
  linarith only [hq,hr']

end Ambient

section Sign

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}

variable {Z c : Ω → ℝ} {m F : (Y × A) × ℝ → ℝ} {r : ℝ}

/-- At zero or negative mean inverse amplification every tracked scalar
which is read from the record and the tape is already read from the record. -/
theorem at_critical (D : Record μ v T a) (ht : Ergodic T μ) (hz : Measurable Z)
    (hF : Measurable F) (he : ∀ᵐ x ∂μ, Z x = F ((v (T x),a x),Z (T x)))
    (hm : Measurable m) (hc : Measurable c) (hi : Integrable c μ)
    (h : ∀ᵐ x ∂μ, Tracks v a T Z c m x)
    (htape : ∃ G : Y × (ℕ → A) → ℝ, Measurable G ∧ ∀ᵐ x ∂μ, G (v x,tape T a x) = Z x)
    (h₀ : (∫ x, c x ∂μ) ≤ 0) :
    ∃ d : Y → ℝ, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = Z x := by
  by_contra hnd
  obtain ⟨J,hJ,hp⟩ := dimension D ht hz hF he hm hc hi h htape hnd
  exact hJ.not_ge ((drift hJ hp).trans h₀)

end Sign

end Signal
end
