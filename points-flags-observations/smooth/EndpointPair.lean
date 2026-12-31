import Depth

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

/-! Joint lower and upper endpoints, including inverse depths
tending to zero along an arbitrary sparse subsequence. -/

structure Endpoints (f : ℕ → ℝ) (l u : ℝ) : Prop where
  lower (ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, l - ε ≤ f n
  upper (ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, f n ≤ u + ε
  down (ε : ℝ) : 0 < ε → ∃ᶠ n in atTop, f n ≤ l + ε
  up (ε : ℝ) : 0 < ε → ∃ᶠ n in atTop, u - ε ≤ f n

namespace Endpoints
variable {f g : ℕ → ℝ} {l u : ℝ}

theorem limits (h : Endpoints f l u) : liminf f atTop = l ∧ limsup f atTop = u := by
  have low := isBoundedUnder_of_eventually_ge (h.lower 1 one_pos)
  have high := isBoundedUnder_of_eventually_le (h.upper 1 one_pos)
  constructor
  · exact le_antisymm (le_of_forall_pos_le_add fun ε he =>
      liminf_le_of_frequently_le (h.down ε he) low)
      (le_of_forall_pos_sub_le fun ε he =>
      le_liminf_of_le high.isCoboundedUnder_ge (h.lower ε he))
  · exact le_antisymm (le_of_forall_pos_le_add fun ε he =>
      limsup_le_of_le low.isCoboundedUnder_le (h.upper ε he))
      (le_of_forall_pos_sub_le fun ε he =>
      le_limsup_of_frequently_le (h.up ε he) high)

theorem bounded (hl : IsBoundedUnder (· ≥ ·) atTop f)
    (hu : IsBoundedUnder (· ≤ ·) atTop f) :
    Endpoints f (liminf f atTop) (limsup f atTop) where
  lower _ he := (eventually_lt_of_lt_liminf (sub_lt_self _ he) hl).mono fun _ h => h.le
  upper _ he := (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he) hu).mono fun _ h => h.le
  down _ he := (frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge
    (lt_add_of_pos_right _ he)).mono fun _ h => h.le
  up _ he := (frequently_lt_of_lt_limsup hl.isCoboundedUnder_le
    (sub_lt_self _ he)).mono fun _ h => h.le

theorem translate (h : Endpoints f l u) {b a : ℝ} (ha : 0 < a)
    (he : Tendsto (fun n => g n - (b + a * f n)) atTop (𝓝 0)) :
    Endpoints g (b + a * l) (b + a * u) := by
  have tol (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, |g n - (b + a * f n)| < ε/2 := by
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp he (ε/2) (by positivity))
  have pos (ε : ℝ) (hε : 0 < ε) : 0 < (ε/2)/a := by positivity
  constructor
  · intro ε hε
    filter_upwards [h.lower _ (pos ε hε), tol ε hε] with n hn hn'
    have H := mul_le_mul_of_nonneg_left hn ha.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at H
    linarith [(abs_lt.mp hn').1]
  · intro ε hε
    filter_upwards [h.upper _ (pos ε hε), tol ε hε] with n hn hn'
    have H := mul_le_mul_of_nonneg_left hn ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at H
    linarith [(abs_lt.mp hn').2]
  · intro ε hε
    refine ((h.down _ (pos ε hε)).and_eventually (tol ε hε)).mono ?_
    intro n hn
    have H := mul_le_mul_of_nonneg_left hn.1 ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at H
    linarith [(abs_lt.mp hn.2).2]
  · intro ε hε
    refine ((h.up _ (pos ε hε)).and_eventually (tol ε hε)).mono ?_
    intro n hn
    have H := mul_le_mul_of_nonneg_left hn.1 ha.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at H
    linarith [(abs_lt.mp hn.2).1]

end Endpoints
end FlagRecovery.Smooth
