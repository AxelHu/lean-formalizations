import NearbyExpected

/-! Fekete's lemma applied in both directions gives a single
uniform error bound, including at the zero level without division. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {p q : ℝ}

theorem Small.rate (h : Small z) (a : Range p) :
    Tendsto (fun n : ℕ => expected z p n / n) atTop (𝓝 (exponent z p)) ∧
    ∀ n : ℕ, expected z p n ≤ n * exponent z p ∧
      n * exponent z p ≤ expected z p n + log 3 := by
  have sub : Subadditive (fun n => -expected z p n) := by
    intro n m
    dsimp
    linarith only [(h.almost a n m).1]
  have sup : Subadditive (fun n => expected z p n + log 3) := by
    intro n m
    dsimp
    linarith only [(h.almost a n m).2]
  have lo : BddBelow (range (fun n : ℕ => -expected z p n / n)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (neg_nonneg.mpr ((h.expect_bounds a n).2.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (log_nonpos (by norm_num)
        (by norm_num))))) (Nat.cast_nonneg _)
  have hi : BddBelow (range (fun n : ℕ => (expected z p n + log 3) / n)) := by
    refine ⟨log (59/100),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases e : n = 0
    · simp only [e,Nat.cast_zero,div_zero]
      exact log_nonpos (by norm_num) (by norm_num)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n), mul_comm]
    exact (h.expect_bounds a n).1.trans (le_add_of_nonneg_right (log_nonneg (by norm_num)))
  have t : Tendsto (fun n : ℕ => expected z p n / n) atTop (𝓝 (-sub.lim)) := by
    simpa only [neg_div,neg_neg] using (sub.tendsto_lim lo).neg
  have e : exponent z p = -sub.lim := t.limUnder_eq
  rw [← e] at t
  have delta : Tendsto (fun n : ℕ => log 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have d : exponent z p = sup.lim := by
    have u := t.add delta
    simp only [add_zero,← add_div] at u
    exact tendsto_nhds_unique u (sup.tendsto_lim hi)
  refine ⟨t,?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn,expected,avg,ell,log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  have a₁ := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp (sub.lim_le_div lo hn)
  have a₂ := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp (sup.lim_le_div hi hn)
  constructor
  · rw [e]
    linarith only [a₁]
  rw [d,mul_comm]
  exact a₂

theorem Small.range (h : Small z) (a : Range p) :
    log (59/100) ≤ exponent z p ∧ exponent z p ≤ log (61/100) := by
  have b (n : ℕ) (pn : 0 < n) :
      expected z p n / n ∈ Icc (log (59/100)) (log (61/100)) := by
    rw [mem_Icc,le_div_iff₀ (by positivity : (0:ℝ) < n),
      div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm,mul_comm (log (61/100))]
    exact h.expect_bounds a n
  exact isClosed_Icc.mem_of_tendsto (h.rate a).1
    (by filter_upwards [eventually_gt_atTop 0] with n pn using b n pn)

theorem Small.exponent_mono (h : Small z) (a : Range p) (b : Range q) (le : p ≤ q) :
    exponent z p ≤ exponent z q := by
  exact le_of_tendsto_of_tendsto' (h.rate a).1 (h.rate b).1
    (fun n => div_le_div_of_nonneg_right (h.expected_mono a b le n) (Nat.cast_nonneg n))

end Critical.Cantor.Near
end
