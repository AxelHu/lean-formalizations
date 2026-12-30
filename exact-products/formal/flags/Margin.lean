import Comparison

/-! Exponent accounting after the two-scale comparison, in natural
logarithmic units. M equals the number of binary places times log 2.
A margin ξ absorbs both sublinear losses. -/

noncomputable section
namespace FlagRecovery.Energy
open Real Filter Topology

theorem paid {M ξ θ δ N s a b e c : ℝ}
    (mp : 0 ≤ M) (ht : 6*ξ ≤ θ) (hd : 5*ξ ≤ δ)
    (sp : 0 ≤ s) (ap : 0 ≤ a) (bp : 0 ≤ b) (ep : 0 ≤ e) (cp : 0 ≤ c)
    (list : N ≤ exp ((1+ξ)*M))
    (band : s ≤ exp ((-1+θ/3)*M))
    (mass₁ : a ≤ exp ((-1+ξ)*M))
    (mass₂ : b ≤ exp (-θ*M))
    (tube : e ≤ exp (-δ*M))
    (osc : c ≤ exp (-δ*M)) :
    exp (2*(ξ*M)) * N * (192 * (2*s*b + (e+c)*a)) ≤ 768 * exp (-(ξ*M)) := by
  have hn := mul_le_mul_of_nonneg_left list (exp_pos (2*(ξ*M))).le
  have low : exp (2*(ξ*M)) * N * (s*b) ≤ exp (-(ξ*M)) := by
    refine (mul_le_mul hn (mul_le_mul band mass₂ bp (exp_pos _).le)
      (mul_nonneg sp bp) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ht mp]
  have high (v : ℝ) (vp : 0 ≤ v) (hv : v ≤ exp (-δ*M)) :
      exp (2*(ξ*M)) * N * (v*a) ≤ exp (-(ξ*M)) := by
    refine (mul_le_mul hn (mul_le_mul hv mass₁ ap (exp_pos _).le)
      (mul_nonneg vp ap) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd mp]
  linarith only [low, high e ep tube, high c cp osc]

/-- Sublinear information is insufficient for a fixed positive success
probability. This also applies to averages over side information. -/
theorem vanishing {u hit info err : ℕ → ℝ}
    (big : Tendsto u atTop atTop)
    (small : Tendsto (fun n => info n / u n) atTop (𝓝 0))
    (pos : ∀ᶠ n in atTop, 0 ≤ hit n)
    (pay : ∀ᶠ n in atTop, err n ≤ 768 * exp (-(u n)))
    (estimate : ∀ᶠ n in atTop, 2*u n * hit n ≤ 2*info n + 1 + err n) :
    Tendsto hit atTop (𝓝 0) := by
  have top : Tendsto (fun n => info n / u n + 385 / u n) atTop (𝓝 0) := by
    simpa using small.add (tendsto_const_nhds.div_atTop big :
      Tendsto (fun n => (385:ℝ)/u n) atTop (𝓝 0))
  refine squeeze_zero' pos ?_ top
  filter_upwards [big.eventually (eventually_gt_atTop 0), pay, estimate] with n hn hp he
  have le : exp (-(u n)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [← add_div, le_div_iff₀ hn]
  linarith

end FlagRecovery.Energy
