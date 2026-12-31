import EndpointPair

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

namespace Depth
variable (W : Depth)

theorem past_late : Tendsto (fun m => W.cut m - 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [tendsto_atTop.mp W.late (n+1)] with m hm
  omega

theorem invert {l u : ℝ} (h : Endpoints W.fraction l u) :
    Endpoints W.frequency l u := by
  have tol (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) < ε/2 :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity))
  constructor
  · intro ε he
    filter_upwards [W.late.eventually (h.lower ε he)] with m hm
    exact hm.trans (W.lower_compare m)
  · intro ε he
    filter_upwards [W.past_late.eventually (h.upper (ε/2) (by positivity)), tol ε he,
      eventually_gt_atTop 0] with m hm ht hp
    linarith [W.upper_compare hp]
  · intro ε he
    apply W.grows.frequently
    refine ((h.down (ε/2) (by positivity)).and_eventually
      ((tol ε he).and (eventually_gt_atTop 0))).mono ?_
    rintro n ⟨hn,ht,hp⟩
    linarith [W.stamp_compare hp]
  · intro ε he
    apply W.grows.frequently
    refine (h.up ε he).mono ?_
    intro n hn
    have h₁ := W.lower_compare (W.stamp n)
    rw [W.sample] at h₁
    exact hn.trans h₁

theorem inverse_limits :
    liminf W.frequency atTop = liminf W.fraction atTop ∧
    limsup W.frequency atTop = limsup W.fraction atTop := by
  have lo := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall W.fraction_nonneg)
  have hi := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall W.fraction_le)
  exact (W.invert (Endpoints.bounded lo hi)).limits

/-- At dyadic radii, an information estimate with sublinear error
retains both endpoints of the prescribed depth fractions. -/
theorem local_pair {b D l u : ℝ} {information : ℕ → ℝ} (hb : b < D)
    (h : Endpoints W.fraction ((l-b)/(D-b)) ((u-b)/(D-b)))
    (he : Tendsto (fun m => (information m - (b * m + (D-b) * W.cut m)) / m)
      atTop (𝓝 0)) :
    liminf (fun m => information m / m) atTop = l ∧
    limsup (fun m => information m / m) atTop = u := by
  have hd := sub_pos.mpr hb
  have ha : Tendsto (fun m => information m / m - (b + (D-b) * W.frequency m))
      atTop (𝓝 0) := by
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    unfold frequency
    have hm' : 0 < (m : ℝ) := by positivity
    field_simp
  have hm := ((W.invert h).translate (b := b) hd ha).limits
  rwa [mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', add_sub_cancel, add_sub_cancel] at hm
end Depth
end FlagRecovery.Smooth
