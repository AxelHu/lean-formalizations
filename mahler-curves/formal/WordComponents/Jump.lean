import WordComponents.BlockGap

/-! Pass from 25-letter blocks to entropy rates. -/

noncomputable section
namespace WordComponents
open Real Filter
open scoped Topology Polynomial
variable {m n : ℕ} {x : ℝ} {Z : Region}

theorem mlen_top : Tendsto mlen atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  rw [mlen_eq]
  omega

theorem g_ceiling : g + eta ≤ log 4 := by
  apply le_of_tendsto ((g_limit.comp mlen_top).add_const eta)
  filter_upwards [mlen_top.eventually (eventually_gt_atTop 0)] with k hk
  change G (mlen k) / (mlen k : ℝ) + eta ≤ log 4
  have hp : 0 < (mlen k:ℝ) := Nat.cast_pos.mpr hk
  rw [← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith [finite_upper k]

theorem g_floor : log 2 ≤ g := by
  apply ge_of_tendsto g_limit
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact bit_floor n

theorem whole_gap (hx : Faithful x) (hz : Whole Z) (he : (x,val Q x) ∈ Z) :
    g + eta ≤ rate Z := by
  apply le_of_tendsto_of_tendsto ((g_limit.comp mlen_top).add_const eta)
    ((rate_limit Z).comp mlen_top)
  filter_upwards [mlen_top.eventually (eventually_gt_atTop 0)] with k hk
  change G (mlen k) / (mlen k : ℝ) + eta ≤ H Z (mlen k) / (mlen k : ℝ)
  have hp : 0 < (mlen k:ℝ) := Nat.cast_pos.mpr hk
  rw [add_comm,← le_sub_iff_add_le,← sub_div,le_div_iff₀ hp]
  linarith [finite_lower hx hz he k]

end WordComponents
