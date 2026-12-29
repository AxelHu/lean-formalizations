import SharpKernel

/-!
## Uniform error transfer at the iterated logarithm scale

Passing from the Gaussian process of the invariance principle to the
original sums only requires a one-time error estimate. The same argument
bounds the largest individual log envelope over the first n letters.
-/

noncomputable section
open Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

theorem large : ∀ᶠ n : ℕ in atTop, Real.exp 1 < (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_gt_atTop _

theorem scale_pos : ∀ᶠ n in atTop, 0 < iteratedScale n :=
  large.mono fun _ h => (iteratedScale_large h).2

theorem sqrt_small :
    Tendsto (fun n : ℕ => Real.sqrt n / iteratedScale n) atTop (𝓝 0) := by
  have loglog := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine (tendsto_const_nhds (x := (Real.sqrt 2)⁻¹) |>.div_atTop loglog).congr' ?_
  filter_upwards [large] with n h
  have nz := Real.sqrt_pos_of_pos ((Real.exp_pos _).trans h)
  simp only [Function.comp_apply, (iteratedScale_large h).1, wave_large h.le]
  field_simp

theorem scale_top : Tendsto iteratedScale atTop atTop := by
  have ss := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [ss.eventually_ge_atTop c, sqrt_small.eventually_lt_const zero_lt_one, scale_pos]
    with n a b p
  exact le_trans a ((div_lt_one p).mp b).le

theorem scale_le {m n : ℕ} (hm : Real.exp 1 < (m:ℝ)) (h : m ≤ n) :
    iteratedScale m ≤ iteratedScale n := by
  have hn := hm.trans_le (Nat.cast_le.mpr h)
  rw [(iteratedScale_large hm).1, (iteratedScale_large hn).1]
  exact mul_le_mul_of_nonneg_left (wave_mono (Nat.cast_le.mpr h)) (Real.sqrt_nonneg _)

theorem log_small :
    Tendsto (fun n : ℕ => Real.log n / iteratedScale n) atTop (𝓝 0) := by
  have ss := sqrt_small.const_mul 2
  rw [mul_zero] at ss
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ss ?_ ?_
  · exact scale_pos.mono fun n hn => div_nonneg (Real.log_natCast_nonneg n) hn.le
  filter_upwards [scale_pos, large] with n hn h
  have pos := Real.sqrt_pos_of_pos ((Real.exp_pos _).trans h)
  have lo := Real.log_le_sub_one_of_pos pos
  rw [Real.log_sqrt (Nat.cast_nonneg n)] at lo
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

/-- Pointwise errors transfer uniformly to the whole prefix. -/
theorem small_max {x : ℕ → ℝ}
    (h : Tendsto (fun n => x n / iteratedScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ≤ n, x m ≤ ε * iteratedScale n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (large.and (h.eventually_lt_const he))
  let C := ∑ i ∈ range M, |x i|
  have small := (tendsto_const_nhds (x := C)).div_atTop scale_top
  filter_upwards [small.eventually_lt_const he, scale_pos] with n hn pos
  intro m hm
  rcases lt_or_ge m M with lt | ge
  · have a : |x m| ≤ C := single_le_sum (f := fun i => |x i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr lt)
    exact (le_abs_self _).trans (a.trans ((div_lt_iff₀ pos).mp hn).le)
  obtain ⟨u,v⟩ := hM m ge
  exact ((div_lt_iff₀ (iteratedScale_large u).2).mp v).le.trans
    (mul_le_mul_of_nonneg_left (scale_le u hm) he.le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S G : ℕ → E}

/-- On a common probability space the ASIP error can be absorbed uniformly.
The two sequences need not be independent. -/
theorem Mesh.transfer {r : ℕ → ℕ} {f : ℝ → E} (h : Mesh G r f)
    (hr : Tendsto r atTop atTop)
    (err : Tendsto (fun n => ‖S n - G n‖ / iteratedScale n) atTop (𝓝 0)) :
    Mesh S r f := by
  intro ε he
  filter_upwards [h _ (half_pos he), hr.eventually (small_max err _ (half_pos he)),
    hr.eventually scale_pos] with k hk small pos
  intro m hm
  have delta : ‖scaled S (r k) m - scaled G (r k) m‖ ≤ ε/2 := by
    rw [scaled, scaled, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos pos, inv_mul_le_iff₀ pos, mul_comm]
    exact small m hm
  exact (norm_sub_le_norm_sub_add_norm_sub _ (scaled G (r k) m) _).trans
    ((add_le_add delta (hk m hm)).trans_eq (add_halves ε))

theorem Strassen.transfer (h : Strassen G)
    (err : Tendsto (fun n => ‖S n - G n‖ / iteratedScale n) atTop (𝓝 0)) :
    Strassen S where
  compact r hr := by
    obtain ⟨s,hs,f,hf,hlim⟩ := h.compact r hr
    exact ⟨s,hs,f,hf,hlim.transfer (hr.comp hs) err⟩
  attain f hf := by
    obtain ⟨r,hr,hlim⟩ := h.attain f hf
    exact ⟨r,hr,hlim.transfer hr err⟩

end FlagRecovery.Barrier.Passage.Sharp
end
