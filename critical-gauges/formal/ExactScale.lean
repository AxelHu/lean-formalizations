import TiedFluctuations
import GaugedCovers

/-! The price of a cover at the moving scale. Products, logarithms and the
iterated-logarithm coefficient are written in natural units here. -/

noncomputable section
open FlagRecovery.Barrier.Passage Filter Topology
namespace Critical.Selected

theorem log_ratio {x y : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hy : Tendsto y atTop atTop) (h : Tendsto (fun n => x n / y n) atTop (𝓝 a)) :
    Tendsto (fun n => Real.log (x n) / Real.log (y n)) atTop (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp hy
  have t : Tendsto (fun n => Real.log (x n / y n) / Real.log (y n) + 1) atTop (𝓝 (0+1)) :=
    ((h.log ha.ne').div_atTop hl).add_const 1
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [hy.eventually_gt_atTop 1, h.eventually (lt_mem_nhds ha)] with n hn pos
  have yp : 0 < y n := lt_trans zero_lt_one hn
  have xp := (div_pos_iff_of_pos_right yp).mp pos
  rw [Real.log_div xp.ne' yp.ne']
  have nz := (Real.log_pos hn).ne'
  field_simp
  ring

/-- Exact square-root loss when the last price grows at rate a. -/
theorem scale_ratio {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => wave (x n) / iteratedScale n) atTop (𝓝 (Real.sqrt (a/2))) := by
  have nt := tendsto_natCast_atTop_atTop (R := ℝ)
  have t1 := log_ratio ha nt h
  have t2 := log_ratio zero_lt_one (Real.tendsto_log_atTop.comp nt) t1
  have t3 := (((h.mul t2).div_const 2).sqrt)
  rw [mul_one] at t3
  apply t3.congr'
  have xt : Tendsto x atTop atTop := by
    apply (h.pos_mul_atTop ha nt).congr'
    filter_upwards [nt.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  filter_upwards [xt.eventually_ge_atTop (Real.exp 1),
      nt.eventually_gt_atTop (Real.exp 1)] with n hx hn
  have nx : 0 ≤ x n := (Real.exp_pos _).le.trans hx
  have np : 0 < (n:ℝ) := (Real.exp_pos _).trans hn
  have lp := Real.log_pos ((Real.lt_log_iff_exp_lt np).mpr hn)
  rw [wave_large hx, ← Real.sqrt_mul nx, iteratedScale, ← Real.sqrt_div' _
    (show (0:ℝ) ≤ 2 * n * Real.log (Real.log n) by positivity)]
  congr 1
  simp only [Function.comp_apply]
  ring

/-- At any coefficient strictly inside the interval there are arbitrarily
late prefixes paying any prescribed overhead. No summability is needed. -/
theorem frequent_saving {x gap : ℕ → ℝ} {v c κ : ℝ} (hv : 0 < v)
    (rate : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 v))
    (peak : Ties.Peak (fun n => gap n / iteratedScale n) κ)
    (room : c * Real.sqrt (v/2) < κ) (b : ℝ) :
    ∃ᶠ n in atTop, b + c * wave (x n) < gap n := by
  let ε := (κ - c * Real.sqrt (v/2))/2
  have pos : 0 < ε := half_pos (sub_pos.mpr room)
  have over := (tendsto_const_nhds (x := b)).div_atTop Ties.scale_large
  have h := over.add ((scale_ratio hv rate).const_mul c)
  have ub := h.eventually (gt_mem_nhds (show 0 + c * Real.sqrt (v/2) < κ - ε by
    unfold ε; linarith))
  refine ((peak ε pos).2.and_eventually (ub.and (Ties.scale_large.eventually_gt_atTop 0))).mono ?_
  rintro n ⟨lower,upper,hp⟩
  have cmp := upper.trans lower
  rw [← mul_div_assoc, ← add_div] at cmp
  exact (div_lt_div_iff_of_pos_right hp).mp cmp

end Critical.Selected
