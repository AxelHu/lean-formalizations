import ReadingScales

/-! Actual local dimension and the heavy-ball test. The use of
integer logarithmic scales is removed in the conclusion. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal NNReal
namespace Critical.Fine

def ExactOne (μ : Measure ℝ) : Prop :=
  ∀ᵐ y ∂μ, Tendsto (fun r => log (mass μ y r) / log r) (𝓝[>] 0) (𝓝 1)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem interpolate {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) (y : ℝ)
    (lo : ∀ᶠ n in atTop, mass μ y (zoom n) ≤ decay (1-δ/2) n)
    (hi : ∀ᶠ n in atTop, decay (1+δ/2) n ≤ mass μ y (zoom n)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), dist (log (mass μ y r) / log r) 1 < δ := by
  have h : Tendsto (fun r => ⌊-log r⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have big : ∀ᶠ n : ℕ in atTop, 4/δ < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h.eventually lo,h.eventually ((tendsto_add_atTop_nat 1).eventually hi),
    h.eventually big, self_mem_nhdsWithin,
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)] with r left right large rp lr
  let n := ⌊-log r⌋₊
  have p : 0 < r := rp
  have a : (n:ℝ) ≤ -log r := Nat.floor_le (neg_nonneg.mpr lr.le)
  have b : -log r < ↑n+1 := Nat.lt_floor_add_one _
  have d : 4 < ↑n*δ := (div_lt_iff₀ hd).mp large
  have low : zoom (n+1) ≤ r := by
    rw [zoom,Nat.cast_succ,← Real.le_log_iff_exp_le p]
    linarith only [b]
  have high : r ≤ zoom n := by
    rw [zoom,← Real.log_le_iff_le_exp p]
    linarith only [a]
  have l := right.trans (mass_mono μ y low)
  have u := (mass_mono μ y high).trans left
  have ml := Real.log_le_log (decay_pos _ _) l
  have mu := Real.log_le_log ((decay_pos _ _).trans_le l) u
  rw [decay,log_exp,Nat.cast_succ] at ml
  rw [decay,log_exp] at mu
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff_of_neg lr]
    nlinarith only [mu,d,hu,hd,mul_lt_mul_of_pos_right b (sub_pos.mpr hu)]
  rw [sub_lt_iff_lt_add,div_lt_iff_of_neg lr]
  nlinarith only [ml,d,hu,hd,mul_le_mul_of_nonneg_right a (show 0 ≤ 1+δ by linarith)]

theorem exact_of_light (lower : ∀ s : ℝ, 0 < s → s < 1 → ∀ᵐ y ∂μ, y ∉ bad μ s) :
    ExactOne μ := by
  let δ := fun k : ℕ => 1 / ((k:ℝ)+2)
  have ep (k) : 0 < δ k := by unfold δ; positivity
  have eu (k) : δ k < 1 := by
    unfold δ
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have h (k : ℕ) : ∀ᵐ y ∂μ, ∀ᶠ r in 𝓝[>] (0:ℝ),
      dist (log (mass μ y r) / log r) 1 < δ k := by
    filter_upwards [lower (1-δ k/2) (by linarith [eu k]) (by linarith [ep k]),
      upper μ (show 1 < 1+δ k/2 by linarith [ep k])] with y lo hi
    exact interpolate (ep k) (eu k) y (not_not.mp lo) hi
  filter_upwards [ae_all_iff.mpr h] with y hy
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have c : δ k < ε := by
    unfold δ
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hk
    linarith
  exact (hy k).mono fun _ u => u.trans c

omit [IsFiniteMeasure μ] in
theorem ExactOne.light {v C : ℝ} (h : ExactOne μ) (hv : v < 1) (pc : 0 < C) :
    ∀ᵐ y ∂μ, ∀ᶠ m in atTop, mass μ y (C*zoom m) ≤ decay v m := by
  filter_upwards [h] with y hy
  have r : Tendsto (fun m => C*zoom m) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using zoom_limit.const_mul C,
      Eventually.of_forall fun i => mul_pos pc (zoom_pos i)⟩
  have a : Tendsto (fun m : ℕ => log (mass μ y (C*zoom m)) / m) atTop (𝓝 (-1)) := by
    have b := (hy.comp r).mul ((tendsto_const_div_atTop_nhds_zero_nat (log C)).sub_const 1)
    rw [zero_sub,one_mul] at b
    refine b.congr' ?_
    filter_upwards [r.eventually (tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot 0)),eventually_gt_atTop 0] with m hm pm
    have nm : (m:ℝ) ≠ 0 := by positivity
    have nz : log (C*zoom m) ≠ 0 := hm.ne
    have e : log C / (m:ℝ) - 1 = log (C*zoom m) / m := by
      rw [log_mul pc.ne' (zoom_pos _).ne',zoom,log_exp]
      field_simp
      ring
    dsimp only [Function.comp_apply]
    rw [e,← mul_div_assoc,div_mul_cancel₀ _ nz]
  filter_upwards [a.eventually (eventually_lt_nhds (show (-1:ℝ) < -v by linarith)),
    eventually_gt_atTop 0] with m hm pm
  rw [div_lt_iff₀ (show (0:ℝ) < m by positivity)] at hm
  rcases (show 0 ≤ mass μ y (C*zoom m) from measureReal_nonneg).eq_or_lt with e|p
  · rw [← e]
    exact (decay_pos _ _).le
  exact (log_lt_iff_lt_exp p).mp hm |>.le

theorem ExactOne.thin {v C : ℝ} (h : ExactOne μ) (hv : v < 1) (pc : 0 < C) :
    Tendsto (fun m => μ.real (heavy μ (C*zoom m) (decay v m))) atTop (𝓝 0) :=
  shrink_event (fun _ => heavy_m _ _ _) ((h.light hv pc).mono fun _ hx =>
    hx.mono fun _ h => not_lt_of_ge h)

end Critical.Fine
end
