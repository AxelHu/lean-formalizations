import FWTubes

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real
variable {X : Type*} [MetricSpace X] {A D : Set X} {F : X → ℝ}
   {k c s₀ s T n g : ℝ} {a : X}

lemma tube_deeper {z : X} (h : s ≤ T) (hz : Tube A T z) : Tube A s z := by
  obtain ⟨b,hb,hd⟩ := hz
  exact ⟨b,hb,hd.trans_le (exp_le_exp.mpr (neg_le_neg h))⟩

/-- The cost of iteration is arbitrary subpower when the single-step
constant can be taken arbitrarily close to one. -/
theorem depth_bound (h : Compares A D F k c s₀) (hk : 1 ≤ k) (hc : 0 < c)
    (hs₀ : s₀ ≤ s) (hs : 0 < s) (hr : exp (-(s/k)) ≤ 1/2)
    (ha : a ∈ A) (hd : ∀ z, dist z a < 4 * exp (-(s/k)) → z ∈ D)
    (hT : s ≤ T) (ht : ∀ z ∈ D, Tube A T z → T/2 ≤ F z)
    (hw : ∃ z, dist z a < exp (-s) ∧ F z ≤ 2*n*s)
    (hg : 1 < g) (hc' : 2 ≤ (2*c)^g) :
    T ≤ (8*n)^g * s := by
  obtain ⟨z,hz,hF⟩ := hw
  obtain ⟨i,hlo,hhi⟩ := exists_nat_pow_near ((le_div_iff₀ hs).mpr
    (show 1*s ≤ T by linarith)) (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ hs] at hlo
  rw [div_lt_iff₀ hs] at hhi
  have hi := iterate_tubes h hk hc (show 0 < T/2 by linarith) (i+1)
    hs₀ hs.le hr ha hd (fun x hx htube => ht x hx (tube_deeper hhi.le htube)) z hz
  have he : (2*c)^(i+1)*s ≤ 8*n*s := by
    rw [mul_pow,pow_succ (2:ℝ)]
    linarith [mul_le_mul_of_nonneg_left hlo (pow_nonneg hc.le (i+1))]
  have hg₀ : 0 ≤ g := by linarith
  have hb := Real.rpow_le_rpow (by positivity) (le_of_mul_le_mul_right he hs) hg₀
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*c),mul_comm _ g,
     Real.rpow_mul_natCast (by positivity)] at hb
  apply hhi.le.trans
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hc' (i+1)).trans hb) hs.le

theorem comparison_factor (hg : 1 < g) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 2 ≤ (2*c)^g := by
  have hg' : 0 < g := by linarith
  refine ⟨(2:ℝ)^g⁻¹/2,by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
    have h₀ := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num)
      (inv_lt_one_of_one_lt₀ hg)
    simpa only [Real.rpow_one] using h₀
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      inv_mul_cancel₀ hg'.ne',Real.rpow_one]

end FiniteWhitney
