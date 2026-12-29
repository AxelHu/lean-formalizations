import SpectralMean

/-! Bookkeeping for scalar cocycles. A bounded error and
an asymptotic slope identify the centering constant. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}

variable {z u : Lp ℝ 2 ν} {x y : W → ℕ → ℝ} {b c : ℝ}

def Bounded (shift : W ≃ᵐ W) (x : W → ℕ → ℝ) (b : ℝ) (z : Lp ℝ 2 ν) :=
  ∀ᵐ w ∂ν, ∃ C : ℝ, ∀ n : ℕ, |x w n - n*b - addUp shift z w n| ≤ C

theorem extend_bound {f : ℕ → ℝ} {C : ℝ} (e : ∀ᶠ n : ℕ in atTop, f n ≤ C) :
    ∃ K : ℝ, ∀ n, f n ≤ K := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 e
  obtain ⟨B,hB⟩ := ((Set.finite_Iic j).image f).bddAbove
  refine ⟨max C B,fun n => ?_⟩
  rcases le_total j n with h|h
  · exact (hj n h).trans (le_max_left _ _)
  exact (hB ⟨n,h,rfl⟩).trans (le_max_right _ _)

theorem Bounded.mean (a : Bounded shift x b z) (act : PastAction ν shift past)
    (tick : Tick past shift z)
    (lim : ∀ᵐ w ∂ν, Tendsto (fun n : ℕ => x w n / n) atTop (𝓝 c)) : b = c := by
  suffices c - b = 0 from (sub_eq_zero.mp this).symm
  apply average_limit act tick
  filter_upwards [a,lim] with w hw hx
  obtain ⟨C,r⟩ := hw
  have u : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have low := (hx.sub_const b).sub u
  have high := (hx.sub_const b).add u
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have p : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [averages,← mul_div_cancel_right₀ b p.ne']
    simp only [← sub_div]
    apply div_le_div_of_nonneg_right _ p.le
    linarith only [(abs_le.mp (r n)).2]
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [averages,← mul_div_cancel_right₀ b p.ne']
  simp only [← sub_div,← add_div]
  apply div_le_div_of_nonneg_right _ p.le
  linarith only [(abs_le.mp (r n)).1]

omit [IsProbabilityMeasure ν] in
theorem Bounded.sub (a : Bounded shift x b z) (a' : Bounded shift y c u)
    (keep : MeasurePreserving shift ν ν) :
    Bounded shift (fun w n => x w n - y w n) (b-c) (z-u) := by
  have e : ∀ᵐ w ∂ν, ∀ i : ℕ, (z-u : Lp ℝ 2 ν) (shift^[i] w) =
      z (shift^[i] w) - u (shift^[i] w) :=
    ae_all_iff.mpr fun i => (keep.iterate i).quasiMeasurePreserving.ae (Lp.coeFn_sub z u)
  filter_upwards [a,a',e] with w hw hw' eq
  obtain ⟨B,bx⟩ := hw
  obtain ⟨C,by'⟩ := hw'
  refine ⟨B+C,fun n => ?_⟩
  have s : addUp shift (z-u) w n = addUp shift z w n - addUp shift u w n := by
    simp only [addUp,eq,Finset.sum_sub_distrib]
  rw [s,show x w n - y w n - n*(b-c) - (addUp shift z w n - addUp shift u w n) =
      (x w n - n*b - addUp shift z w n) - (y w n - n*c - addUp shift u w n) by ring]
  exact (abs_sub _ _).trans (add_le_add (bx n) (by' n))


end Critical.Selected.Spectral
end
