import Lean.Util.CollectAxioms
import WHWeight
import WHPropagation
import WHBang
import WHTranslate
import WHSpike
import WHMonomial
import WHKernel
import WHCharges
import WHCap
import WHDual
import WHClip
import WHCost
import WHMatch
import WHTerms
import WHLeibniz
import LWOneSided
import LWCharges
import LWOscillationTests
import LWOscillationProof
import LWContactBounds
import LWColumnTests
import LWTaylorTest
import LWCutoffData
import LWBoxes
import LWRepresentatives
import LWPointCriteria
import LWCommonTests
import LWFrequencySeries
import LWComparison
import LWWholeLine
import LWProjection
import LWTailObstruction
import LWEndpointGrowth
import LWDilation
import LWContinuation
import LWHalfLine

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `WHWeight,
    `WHPropagation,
    `WHBang,
    `WHTranslate,
    `WHSpike,
    `WHMonomial,
    `WHKernel,
    `WHCharges,
    `WHCap,
    `WHDual,
    `WHClip,
    `WHCost,
    `WHMatch,
    `WHTerms,
    `WHLeibniz,
    `LWOneSided,
    `LWCharges,
    `LWOscillationTests,
    `LWOscillationProof,
    `LWContactBounds,
    `LWColumnTests,
    `LWTaylorTest,
    `LWCutoffData,
    `LWBoxes,
    `LWRepresentatives,
    `LWPointCriteria,
    `LWCommonTests,
    `LWFrequencySeries,
    `LWComparison,
    `LWWholeLine,
    `LWProjection,
    `LWTailObstruction,
    `LWEndpointGrowth,
    `LWDilation,
    `LWContinuation,
    `LWHalfLine
  ]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      modules := modules + 1
      let mut count := 0
      for n in data.constNames do
        let some info := env.checked.get.find? n | throwError "missing {n}"
        if info.isUnsafe then throwError "unsafe {n}"
        match info with
        | .axiomInfo _ => throwError "local axiom {n}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect n).run env).run state
        state := st
      proofs := proofs + count
      logInfo m!"AUDIT {mod} {count} proof constants"
  unless modules == targets.length do throwError "module count {modules}/{targets.length}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"PASS {modules} modules / {proofs} proof constants / {state.axioms}"

#check MixedWhitney.least_le
#check MixedWhitney.le_least
#check MixedWhitney.least_spec
#check MixedWhitney.Weight.M_succ
#check MixedWhitney.Weight.M_pos
#check MixedWhitney.Weight.tail_summable
#check MixedWhitney.Weight.R_pos
#check MixedWhitney.Weight.R_decomp
#check MixedWhitney.Weight.R_anti
#check MixedWhitney.Weight.R_limit
#check MixedWhitney.Weight.R_count
#check MixedWhitney.Weight.exists_tail
#check MixedWhitney.Weight.order_lt
#check MixedWhitney.Weight.order_min
#check MixedWhitney.Weight.order_mono
#check MixedWhitney.Weight.order_limit
#check MixedWhitney.Weight.L_le
#check MixedWhitney.Weight.L_le_M
#check MixedWhitney.Weight.L_pos
#check MixedWhitney.Propagation.Chain.move
#check MixedWhitney.Propagation.Chain.segment
#check MixedWhitney.Propagation.Chain.sign_finite
#check MixedWhitney.tower_smooth
#check MixedWhitney.Weight.sum_steps
#check MixedWhitney.Weight.prefix_decay
#check MixedWhitney.Weight.upper_decay
#check MixedWhitney.Weight.decay
#check MixedWhitney.mon_nonneg
#check MixedWhitney.translate
#check MixedWhitney.shift_control
#check MixedWhitney.exp_le_four
#check MixedWhitney.eta_small
#check MixedWhitney.geom_cost
#check MixedWhitney.geom_block
#check MixedWhitney.spike_zero
#check MixedWhitney.spike_mono
#check MixedWhitney.spike_tower
#check MixedWhitney.spike_diff
#check MixedWhitney.spike_nonneg
#check MixedWhitney.abs_difference
#check MixedWhitney.Weight.spike_max
#check MixedWhitney.Weight.positive_spike_bound
#check MixedWhitney.lp_nonneg
#check MixedWhitney.lp_small
#check MixedWhitney.lp_large
#check MixedWhitney.beta_small
#check MixedWhitney.beta_large
#check MixedWhitney.lp_beta
#check MixedWhitney.beta_nonneg
#check MixedWhitney.beta_le
#check MixedWhitney.beta_mono
#check MixedWhitney.log_two_sides
#check MixedWhitney.beta_jump
#check MixedWhitney.beta_doubling
#check MixedWhitney.log_monomial
#check MixedWhitney.lp_prefix
#check MixedWhitney.Weight.beta_summable
#check MixedWhitney.Weight.lp_summable
#check MixedWhitney.Weight.omega_nonneg
#check MixedWhitney.Weight.K_nonneg
#check MixedWhitney.Weight.omega_upper
#check MixedWhitney.Weight.omega_le
#check MixedWhitney.Weight.omega_mono
#check MixedWhitney.Weight.omega_bound
#check MixedWhitney.Weight.K_jump
#check MixedWhitney.Weight.cap_pos
#check MixedWhitney.Weight.cap_shape
#check MixedWhitney.Weight.cap_compare
#check MixedWhitney.Weight.level_pos
#check MixedWhitney.Weight.L_product
#check MixedWhitney.Weight.endpoint_comparison
#check MixedWhitney.Weight.K_tail
#check MixedWhitney.Weight.K_clip
#check MixedWhitney.Weight.lower_by_index
#check MixedWhitney.Weight.upper_log_test
#check MixedWhitney.Weight.dual_test
#check MixedWhitney.Weight.Z_pos
#check MixedWhitney.Weight.Z_le
#check MixedWhitney.Weight.Z_le_one
#check MixedWhitney.Weight.d_pos
#check MixedWhitney.Weight.d_mono
#check MixedWhitney.Weight.d_mono_scale
#check MixedWhitney.Weight.D_pos
#check MixedWhitney.Weight.D_succ
#check MixedWhitney.Weight.D_mono_scale
#check MixedWhitney.Weight.D_mul
#check MixedWhitney.Weight.d_summable
#check MixedWhitney.Weight.length_sum
#check MixedWhitney.Weight.d_lower
#check MixedWhitney.Weight.factorial_le
#check MixedWhitney.Weight.prefix_cost
#check MixedWhitney.Weight.suffix_product
#check MixedWhitney.Weight.fixed_cost
#check MixedWhitney.Weight.cost
#check MixedWhitney.Weight.sandwich
#check MixedWhitney.Weight.eligible
#check MixedWhitney.Weight.each
#check MixedWhitney.Weight.simultaneous
#check MixedWhitney.Weight.matching_term
#check MixedWhitney.Weight.term_bound
#check MixedWhitney.Weight.peak
#check MixedWhitney.Weight.high_degrees
#check MixedWhitney.Weight.common_bound
#check MixedWhitney.Weight.read_derivative
#check MixedWhitney.Weight.leibniz
#check MixedWhitney.Weight.cancellation
#check MixedWhitney.Weight.error_limit
#check MixedWhitney.Linear.restrict_tower
#check MixedWhitney.Linear.restrict_bounds
#check MixedWhitney.Linear.read_origin
#check MixedWhitney.Linear.read_tail
#check MixedWhitney.Linear.tower_order
#check MixedWhitney.Linear.read_taylor
#check MixedWhitney.Linear.prefix_abs
#check MixedWhitney.Linear.flat_preliminary
#check MixedWhitney.Linear.beta_split
#check MixedWhitney.Linear.excess_series
#check MixedWhitney.Linear.excess_positive
#check MixedWhitney.Linear.excess_tail
#check MixedWhitney.Linear.excess_large
#check MixedWhitney.Linear.omega_attained
#check MixedWhitney.Linear.beta_tangent
#check MixedWhitney.Linear.integral_mono
#check MixedWhitney.Linear.integral_dilate
#check MixedWhitney.Linear.Gap.J_pos
#check MixedWhitney.Linear.Gap.amp
#check MixedWhitney.Linear.Gap.upper
#check MixedWhitney.Linear.Gap.real_upper
#check MixedWhitney.Linear.Alternation.signed
#check MixedWhitney.Linear.Alternation.diff_sum
#check MixedWhitney.Linear.Alternation.affine
#check MixedWhitney.Linear.Alternation.vanished
#check MixedWhitney.Linear.Alternation.obstruction
#check MixedWhitney.Linear.half_power_tail
#check MixedWhitney.Linear.two_decay
#check MixedWhitney.Linear.wave_tower
#check MixedWhitney.Linear.wave_read
#check MixedWhitney.Linear.exp_omega
#check MixedWhitney.Linear.exp_integral
#check MixedWhitney.Linear.Tests.rpos
#check MixedWhitney.Linear.Tests.input
#check MixedWhitney.Linear.peak
#check MixedWhitney.Linear.axis_small
#check MixedWhitney.Linear.poly_small
#check MixedWhitney.Linear.Tests.axis_error
#check MixedWhitney.Linear.Tests.axis_close
#check MixedWhitney.Linear.Tests.damp
#check MixedWhitney.Linear.Tests.term_error
#check MixedWhitney.Linear.Tests.poly_close
#check MixedWhitney.Linear.sample
#check MixedWhitney.Linear.strict_sign
#check MixedWhitney.Linear.travel
#check MixedWhitney.Linear.Tests.no_large_gap
#check MixedWhitney.Linear.omega_contact
#check MixedWhitney.Linear.Tests.integral_control
#check MixedWhitney.Linear.Tests.coefficient_control
#check MixedWhitney.Linear.lower_product
#check MixedWhitney.Linear.floor_product
#check MixedWhitney.Linear.cancel_above
#check MixedWhitney.Linear.cost_by_derivative
#check MixedWhitney.Linear.scale_at_contact
#check MixedWhitney.Linear.contact_decay
#check MixedWhitney.Linear.contact_bound
#check MixedWhitney.Linear.flat_contact
#check MixedWhitney.Linear.flat_product
#check MixedWhitney.Linear.factorial_cap
#check MixedWhitney.Linear.terminal_decay
#check MixedWhitney.Linear.length_choice
#check MixedWhitney.Linear.Rays.necessary_B
#check MixedWhitney.Linear.block_upper
#check MixedWhitney.Linear.drop_le
#check MixedWhitney.Linear.blocks
#check MixedWhitney.Linear.probe
#check MixedWhitney.Linear.scaled_remainder
#check MixedWhitney.Linear.fraction_exponent
#check MixedWhitney.Linear.fraction_cost
#check MixedWhitney.Linear.affordable_remainder
#check MixedWhitney.Linear.propagation_budget
#check MixedWhitney.Linear.cheap_branch
#check MixedWhitney.Linear.long_readout
#check MixedWhitney.Linear.short_readout
#check MixedWhitney.Linear.Rays.necessary_R
#check MixedWhitney.Linear.allowed_closed
#check MixedWhitney.Linear.allowed_bounded
#check MixedWhitney.Linear.allowed_lower
#check MixedWhitney.Linear.B.radii
#check MixedWhitney.Linear.price_succ
#check MixedWhitney.Linear.price_pos
#check MixedWhitney.Linear.price_shift
#check MixedWhitney.Linear.price_fixed
#check MixedWhitney.Linear.from_radius
#check MixedWhitney.Linear.Radii.radius_floor
#check MixedWhitney.Linear.Radii.uniform_tail
#check MixedWhitney.Linear.Radii.late
#check MixedWhitney.Linear.telescoping
#check MixedWhitney.Linear.width_pos
#check MixedWhitney.Linear.width_sum
#check MixedWhitney.Linear.inverse_width
#check MixedWhitney.Linear.Radii.price
#check MixedWhitney.Linear.order_contact
#check MixedWhitney.Linear.suffix_at
#check MixedWhitney.Linear.R.price
#check MixedWhitney.Linear.Radii.all_widths
#check MixedWhitney.Linear.Radii.split_cost
#check MixedWhitney.Linear.Radii.costs
#check MixedWhitney.Linear.Box.fundamental
#check MixedWhitney.Linear.Box.derivative
#check MixedWhitney.Linear.Box.sampled
#check MixedWhitney.Linear.Box.cont
#check MixedWhitney.Linear.Box.deriv
#check MixedWhitney.Linear.Box.sample
#check MixedWhitney.Linear.Box.expense_pos
#check MixedWhitney.Linear.Box.reaches
#check MixedWhitney.Linear.Box.cost
#check MixedWhitney.Linear.Box.variation
#check MixedWhitney.Linear.Box.movement
#check MixedWhitney.Linear.rows_smooth
#check MixedWhitney.Linear.Box.uniform
#check MixedWhitney.Linear.Box.smooth
#check MixedWhitney.Linear.Box.final_cost
#check MixedWhitney.Linear.Box.same
#check MixedWhitney.Linear.Box.tent_core
#check MixedWhitney.Linear.Box.tent_zero
#check MixedWhitney.Linear.Box.make
#check MixedWhitney.Linear.cardinal_constant
#check MixedWhitney.Linear.spike_all
#check MixedWhitney.Linear.Mask.cardinal
#check MixedWhitney.Linear.Mask.vanish
#check MixedWhitney.Linear.spike_size
#check MixedWhitney.Linear.distribute
#check MixedWhitney.Linear.Mask.charge
#check MixedWhitney.Linear.Mask.production
#check MixedWhitney.Linear.constant_control
#check MixedWhitney.Linear.make_columns
#check MixedWhitney.Linear.Radii.columns
#check MixedWhitney.Linear.B.columns
#check MixedWhitney.Linear.roumieu_masks
#check MixedWhitney.Linear.R.columns
#check MixedWhitney.Linear.smooth_derivative
#check MixedWhitney.Linear.Columns.summable_envelope
#check MixedWhitney.Linear.Columns.Fit.term
#check MixedWhitney.Linear.Columns.Fit.sum
#check MixedWhitney.Linear.Columns.Fit.estimate_row
#check MixedWhitney.Linear.Columns.Fit.synthesis
#check MixedWhitney.Linear.Columns.Fit.converges
#check MixedWhitney.Linear.Columns.add
#check MixedWhitney.Linear.Columns.smul
#check MixedWhitney.Linear.Columns.Fit.member
#check MixedWhitney.Linear.R.operator
#check MixedWhitney.Linear.B.operator
#check MixedWhitney.Linear.axis_bound
#check MixedWhitney.Linear.Step.axes
#check MixedWhitney.Linear.RightR.rays
#check MixedWhitney.Linear.RightB.rays
#check MixedWhitney.Linear.roumieu_criterion
#check MixedWhitney.Linear.beurling_criterion
#check MixedWhitney.Linear.reserve_single
#check MixedWhitney.Linear.padding
#check MixedWhitney.Linear.Core.of_global
#check MixedWhitney.Linear.Core.constant
#check MixedWhitney.Linear.core_axis
#check MixedWhitney.Linear.Padding.control
#check MixedWhitney.Linear.eventual_price
#check MixedWhitney.Linear.price_omega
#check MixedWhitney.Linear.Mask.core
#check MixedWhitney.Linear.core_mask
#check MixedWhitney.Linear.Scale.coefficients
#check MixedWhitney.Linear.Scale.tail
#check MixedWhitney.Linear.Scale.levels
#check MixedWhitney.Linear.Scale.optimal
#check MixedWhitney.Linear.optimal_price
#check MixedWhitney.Linear.exact_column
#check MixedWhitney.Linear.overhead_pos
#check MixedWhitney.Linear.optimized_test
#check MixedWhitney.Linear.Channel.column
#check MixedWhitney.Linear.Response.unit
#check MixedWhitney.Linear.wave_all
#check MixedWhitney.Linear.waveJet_eq
#check MixedWhitney.Linear.wave_cost
#check MixedWhitney.Linear.wave_core
#check MixedWhitney.Linear.removed_deriv
#check MixedWhitney.Linear.removed_origin
#check MixedWhitney.Linear.removed_zero
#check MixedWhitney.Linear.removed_high
#check MixedWhitney.Linear.symmetric_prefix
#check MixedWhitney.Linear.analytic_loss
#check MixedWhitney.Linear.removed_bound
#check MixedWhitney.Linear.geometric_error
#check MixedWhitney.Linear.removed_window
#check MixedWhitney.Linear.removed_core
#check MixedWhitney.Linear.Response.truncate
#check MixedWhitney.Linear.Channel.series
#check MixedWhitney.Linear.Channel.realAxis
#check MixedWhitney.Linear.Response.forward.next
#check MixedWhitney.Linear.Response.backward.prev
#check MixedWhitney.Linear.gain_of_tests
#check MixedWhitney.Linear.Response.forward.tests
#check MixedWhitney.Linear.Response.backward.tests
#check MixedWhitney.Linear.Response.forward.gain
#check MixedWhitney.Linear.Response.backward.gain
#check MixedWhitney.Linear.mirror_abs
#check MixedWhitney.Linear.mirror_left
#check MixedWhitney.Linear.mirror_right
#check MixedWhitney.Linear.mirror_deriv
#check MixedWhitney.Linear.local_rows
#check MixedWhitney.Linear.mul_weight
#check MixedWhitney.Linear.product_bound
#check MixedWhitney.Linear.collar
#check MixedWhitney.Linear.Collar.vanishing
#check MixedWhitney.Linear.Response.local_column
#check MixedWhitney.Linear.Response.at_column
#check MixedWhitney.Linear.Response.full_cardinal
#check MixedWhitney.Linear.Response.recover_bound
#check MixedWhitney.Linear.Channel.recover
#check MixedWhitney.Linear.Columns.step
#check MixedWhitney.Linear.Response.forward.operator
#check MixedWhitney.Linear.Response.backward.operator
#check MixedWhitney.Linear.smooth_at
#check MixedWhitney.Linear.member_smooth
#check MixedWhitney.Linear.algebraic_factor
#check MixedWhitney.Linear.Choice.factor
#check MixedWhitney.Linear.Choice.to_channel
#check MixedWhitney.Linear.Choice.forward.operator
#check MixedWhitney.Linear.Choice.backward.operator
#check MixedWhitney.Linear.window_origin
#check MixedWhitney.Linear.restrict_operator
#check MixedWhitney.Linear.restriction_estimate
#check MixedWhitney.Linear.MatrixR.choice
#check MixedWhitney.Linear.MatrixB.choice
#check MixedWhitney.Linear.complement_jet
#check MixedWhitney.Linear.LocalTest.subtract
#check MixedWhitney.Linear.Forward.flip
#check MixedWhitney.Linear.Backward.flip
#check MixedWhitney.Linear.flat_roumieu
#check MixedWhitney.Linear.flat_beurling
#check MixedWhitney.Linear.Exponentials.estimate.shrink
#check MixedWhitney.Linear.Exponentials.model_diff
#check MixedWhitney.Linear.Exponentials.deficit_tower
#check MixedWhitney.Linear.Exponentials.deficit_zero
#check MixedWhitney.Linear.Exponentials.attained_below
#check MixedWhitney.Linear.Exponentials.deficit_bound
#check MixedWhitney.Linear.Exponentials.propagation
#check MixedWhitney.Linear.Exponentials.upper
#check MixedWhitney.Linear.Exponentials.common_majorant
#check MixedWhitney.Linear.Exponentials.half_remaining
#check MixedWhitney.Linear.Exponentials.tail_control
#check MixedWhitney.Linear.Exponentials.two_scales
#check MixedWhitney.Linear.Exponentials.forward.strong
#check MixedWhitney.Linear.Exponentials.backward.strong
#check MixedWhitney.Linear.Strong.at_index
#check MixedWhitney.Linear.Strong.doubling
#check MixedWhitney.Linear.Strong.dyadic
#check MixedWhitney.Linear.Strong.criterion
#check MixedWhitney.Linear.Exponentials.nth_contact
#check MixedWhitney.Linear.Exponentials.contact_power
#check MixedWhitney.Linear.Exponentials.contact_range
#check MixedWhitney.Linear.Exponentials.at_top
#check MixedWhitney.Linear.Exponentials.sign_taylor
#check MixedWhitney.Linear.Exponentials.terminal
#check MixedWhitney.Linear.Exponentials.small_remainder
#check MixedWhitney.Linear.Exponentials.forward.reach
#check MixedWhitney.Linear.beta_compress
#check MixedWhitney.Linear.compress
#check MixedWhitney.Linear.Exponentials.Reach.uniform
#check MixedWhitney.Linear.Exponentials.Reach.omega
#check MixedWhitney.Linear.Exponentials.forward.drops
#check MixedWhitney.Linear.Exponentials.Drops.repeat_drop
#check MixedWhitney.Linear.Exponentials.Drops.arbitrary
#check MixedWhitney.Linear.Exponentials.Drops.coefficients
#check MixedWhitney.Linear.Exponentials.forward.criterion
#check MixedWhitney.Linear.Exponentials.join_left
#check MixedWhitney.Linear.Exponentials.join_right
#check MixedWhitney.Linear.Exponentials.join_out
#check MixedWhitney.Linear.Exponentials.join_smooth
#check MixedWhitney.Linear.Exponentials.join_jet
#check MixedWhitney.Linear.Exponentials.join_value
#check MixedWhitney.Linear.Exponentials.priced_product
#check MixedWhitney.Linear.Exponentials.join_cost
#check MixedWhitney.Linear.Exponentials.widths_pos
#check MixedWhitney.Linear.Exponentials.widths_sum
#check MixedWhitney.Linear.Exponentials.widths_price
#check MixedWhitney.Linear.Exponentials.join_core
#check MixedWhitney.Linear.Exponentials.supply
#check MixedWhitney.Linear.Recovery.probes
#check MixedWhitney.Linear.Recovery.forward.criterion
#check MixedWhitney.Linear.Recovery.backward.strong
#check MixedWhitney.Linear.half_jet
#check MixedWhitney.Linear.Step.half
#check MixedWhitney.Linear.RightR.recovery
#check MixedWhitney.Linear.RightB.recovery
#check MixedWhitney.Linear.negative_roumieu
#check MixedWhitney.Linear.negative_beurling

#print axioms MixedWhitney.least_le
#print axioms MixedWhitney.le_least
#print axioms MixedWhitney.least_spec
#print axioms MixedWhitney.Weight.M_succ
#print axioms MixedWhitney.Weight.M_pos
#print axioms MixedWhitney.Weight.tail_summable
#print axioms MixedWhitney.Weight.R_pos
#print axioms MixedWhitney.Weight.R_decomp
#print axioms MixedWhitney.Weight.R_anti
#print axioms MixedWhitney.Weight.R_limit
#print axioms MixedWhitney.Weight.R_count
#print axioms MixedWhitney.Weight.exists_tail
#print axioms MixedWhitney.Weight.order_lt
#print axioms MixedWhitney.Weight.order_min
#print axioms MixedWhitney.Weight.order_mono
#print axioms MixedWhitney.Weight.order_limit
#print axioms MixedWhitney.Weight.L_le
#print axioms MixedWhitney.Weight.L_le_M
#print axioms MixedWhitney.Weight.L_pos
#print axioms MixedWhitney.Propagation.Chain.move
#print axioms MixedWhitney.Propagation.Chain.segment
#print axioms MixedWhitney.Propagation.Chain.sign_finite
#print axioms MixedWhitney.tower_smooth
#print axioms MixedWhitney.Weight.sum_steps
#print axioms MixedWhitney.Weight.prefix_decay
#print axioms MixedWhitney.Weight.upper_decay
#print axioms MixedWhitney.Weight.decay
#print axioms MixedWhitney.mon_nonneg
#print axioms MixedWhitney.translate
#print axioms MixedWhitney.shift_control
#print axioms MixedWhitney.exp_le_four
#print axioms MixedWhitney.eta_small
#print axioms MixedWhitney.geom_cost
#print axioms MixedWhitney.geom_block
#print axioms MixedWhitney.spike_zero
#print axioms MixedWhitney.spike_mono
#print axioms MixedWhitney.spike_tower
#print axioms MixedWhitney.spike_diff
#print axioms MixedWhitney.spike_nonneg
#print axioms MixedWhitney.abs_difference
#print axioms MixedWhitney.Weight.spike_max
#print axioms MixedWhitney.Weight.positive_spike_bound
#print axioms MixedWhitney.lp_nonneg
#print axioms MixedWhitney.lp_small
#print axioms MixedWhitney.lp_large
#print axioms MixedWhitney.beta_small
#print axioms MixedWhitney.beta_large
#print axioms MixedWhitney.lp_beta
#print axioms MixedWhitney.beta_nonneg
#print axioms MixedWhitney.beta_le
#print axioms MixedWhitney.beta_mono
#print axioms MixedWhitney.log_two_sides
#print axioms MixedWhitney.beta_jump
#print axioms MixedWhitney.beta_doubling
#print axioms MixedWhitney.log_monomial
#print axioms MixedWhitney.lp_prefix
#print axioms MixedWhitney.Weight.beta_summable
#print axioms MixedWhitney.Weight.lp_summable
#print axioms MixedWhitney.Weight.omega_nonneg
#print axioms MixedWhitney.Weight.K_nonneg
#print axioms MixedWhitney.Weight.omega_upper
#print axioms MixedWhitney.Weight.omega_le
#print axioms MixedWhitney.Weight.omega_mono
#print axioms MixedWhitney.Weight.omega_bound
#print axioms MixedWhitney.Weight.K_jump
#print axioms MixedWhitney.Weight.cap_pos
#print axioms MixedWhitney.Weight.cap_shape
#print axioms MixedWhitney.Weight.cap_compare
#print axioms MixedWhitney.Weight.level_pos
#print axioms MixedWhitney.Weight.L_product
#print axioms MixedWhitney.Weight.endpoint_comparison
#print axioms MixedWhitney.Weight.K_tail
#print axioms MixedWhitney.Weight.K_clip
#print axioms MixedWhitney.Weight.lower_by_index
#print axioms MixedWhitney.Weight.upper_log_test
#print axioms MixedWhitney.Weight.dual_test
#print axioms MixedWhitney.Weight.Z_pos
#print axioms MixedWhitney.Weight.Z_le
#print axioms MixedWhitney.Weight.Z_le_one
#print axioms MixedWhitney.Weight.d_pos
#print axioms MixedWhitney.Weight.d_mono
#print axioms MixedWhitney.Weight.d_mono_scale
#print axioms MixedWhitney.Weight.D_pos
#print axioms MixedWhitney.Weight.D_succ
#print axioms MixedWhitney.Weight.D_mono_scale
#print axioms MixedWhitney.Weight.D_mul
#print axioms MixedWhitney.Weight.d_summable
#print axioms MixedWhitney.Weight.length_sum
#print axioms MixedWhitney.Weight.d_lower
#print axioms MixedWhitney.Weight.factorial_le
#print axioms MixedWhitney.Weight.prefix_cost
#print axioms MixedWhitney.Weight.suffix_product
#print axioms MixedWhitney.Weight.fixed_cost
#print axioms MixedWhitney.Weight.cost
#print axioms MixedWhitney.Weight.sandwich
#print axioms MixedWhitney.Weight.eligible
#print axioms MixedWhitney.Weight.each
#print axioms MixedWhitney.Weight.simultaneous
#print axioms MixedWhitney.Weight.matching_term
#print axioms MixedWhitney.Weight.term_bound
#print axioms MixedWhitney.Weight.peak
#print axioms MixedWhitney.Weight.high_degrees
#print axioms MixedWhitney.Weight.common_bound
#print axioms MixedWhitney.Weight.read_derivative
#print axioms MixedWhitney.Weight.leibniz
#print axioms MixedWhitney.Weight.cancellation
#print axioms MixedWhitney.Weight.error_limit
#print axioms MixedWhitney.Linear.restrict_tower
#print axioms MixedWhitney.Linear.restrict_bounds
#print axioms MixedWhitney.Linear.read_origin
#print axioms MixedWhitney.Linear.read_tail
#print axioms MixedWhitney.Linear.tower_order
#print axioms MixedWhitney.Linear.read_taylor
#print axioms MixedWhitney.Linear.prefix_abs
#print axioms MixedWhitney.Linear.flat_preliminary
#print axioms MixedWhitney.Linear.beta_split
#print axioms MixedWhitney.Linear.excess_series
#print axioms MixedWhitney.Linear.excess_positive
#print axioms MixedWhitney.Linear.excess_tail
#print axioms MixedWhitney.Linear.excess_large
#print axioms MixedWhitney.Linear.omega_attained
#print axioms MixedWhitney.Linear.beta_tangent
#print axioms MixedWhitney.Linear.integral_mono
#print axioms MixedWhitney.Linear.integral_dilate
#print axioms MixedWhitney.Linear.Gap.J_pos
#print axioms MixedWhitney.Linear.Gap.amp
#print axioms MixedWhitney.Linear.Gap.upper
#print axioms MixedWhitney.Linear.Gap.real_upper
#print axioms MixedWhitney.Linear.Alternation.signed
#print axioms MixedWhitney.Linear.Alternation.diff_sum
#print axioms MixedWhitney.Linear.Alternation.affine
#print axioms MixedWhitney.Linear.Alternation.vanished
#print axioms MixedWhitney.Linear.Alternation.obstruction
#print axioms MixedWhitney.Linear.half_power_tail
#print axioms MixedWhitney.Linear.two_decay
#print axioms MixedWhitney.Linear.wave_tower
#print axioms MixedWhitney.Linear.wave_read
#print axioms MixedWhitney.Linear.exp_omega
#print axioms MixedWhitney.Linear.exp_integral
#print axioms MixedWhitney.Linear.Tests.rpos
#print axioms MixedWhitney.Linear.Tests.input
#print axioms MixedWhitney.Linear.peak
#print axioms MixedWhitney.Linear.axis_small
#print axioms MixedWhitney.Linear.poly_small
#print axioms MixedWhitney.Linear.Tests.axis_error
#print axioms MixedWhitney.Linear.Tests.axis_close
#print axioms MixedWhitney.Linear.Tests.damp
#print axioms MixedWhitney.Linear.Tests.term_error
#print axioms MixedWhitney.Linear.Tests.poly_close
#print axioms MixedWhitney.Linear.sample
#print axioms MixedWhitney.Linear.strict_sign
#print axioms MixedWhitney.Linear.travel
#print axioms MixedWhitney.Linear.Tests.no_large_gap
#print axioms MixedWhitney.Linear.omega_contact
#print axioms MixedWhitney.Linear.Tests.integral_control
#print axioms MixedWhitney.Linear.Tests.coefficient_control
#print axioms MixedWhitney.Linear.lower_product
#print axioms MixedWhitney.Linear.floor_product
#print axioms MixedWhitney.Linear.cancel_above
#print axioms MixedWhitney.Linear.cost_by_derivative
#print axioms MixedWhitney.Linear.scale_at_contact
#print axioms MixedWhitney.Linear.contact_decay
#print axioms MixedWhitney.Linear.contact_bound
#print axioms MixedWhitney.Linear.flat_contact
#print axioms MixedWhitney.Linear.flat_product
#print axioms MixedWhitney.Linear.factorial_cap
#print axioms MixedWhitney.Linear.terminal_decay
#print axioms MixedWhitney.Linear.length_choice
#print axioms MixedWhitney.Linear.Rays.necessary_B
#print axioms MixedWhitney.Linear.block_upper
#print axioms MixedWhitney.Linear.drop_le
#print axioms MixedWhitney.Linear.blocks
#print axioms MixedWhitney.Linear.probe
#print axioms MixedWhitney.Linear.scaled_remainder
#print axioms MixedWhitney.Linear.fraction_exponent
#print axioms MixedWhitney.Linear.fraction_cost
#print axioms MixedWhitney.Linear.affordable_remainder
#print axioms MixedWhitney.Linear.propagation_budget
#print axioms MixedWhitney.Linear.cheap_branch
#print axioms MixedWhitney.Linear.long_readout
#print axioms MixedWhitney.Linear.short_readout
#print axioms MixedWhitney.Linear.Rays.necessary_R
#print axioms MixedWhitney.Linear.allowed_closed
#print axioms MixedWhitney.Linear.allowed_bounded
#print axioms MixedWhitney.Linear.allowed_lower
#print axioms MixedWhitney.Linear.B.radii
#print axioms MixedWhitney.Linear.price_succ
#print axioms MixedWhitney.Linear.price_pos
#print axioms MixedWhitney.Linear.price_shift
#print axioms MixedWhitney.Linear.price_fixed
#print axioms MixedWhitney.Linear.from_radius
#print axioms MixedWhitney.Linear.Radii.radius_floor
#print axioms MixedWhitney.Linear.Radii.uniform_tail
#print axioms MixedWhitney.Linear.Radii.late
#print axioms MixedWhitney.Linear.telescoping
#print axioms MixedWhitney.Linear.width_pos
#print axioms MixedWhitney.Linear.width_sum
#print axioms MixedWhitney.Linear.inverse_width
#print axioms MixedWhitney.Linear.Radii.price
#print axioms MixedWhitney.Linear.order_contact
#print axioms MixedWhitney.Linear.suffix_at
#print axioms MixedWhitney.Linear.R.price
#print axioms MixedWhitney.Linear.Radii.all_widths
#print axioms MixedWhitney.Linear.Radii.split_cost
#print axioms MixedWhitney.Linear.Radii.costs
#print axioms MixedWhitney.Linear.Box.fundamental
#print axioms MixedWhitney.Linear.Box.derivative
#print axioms MixedWhitney.Linear.Box.sampled
#print axioms MixedWhitney.Linear.Box.cont
#print axioms MixedWhitney.Linear.Box.deriv
#print axioms MixedWhitney.Linear.Box.sample
#print axioms MixedWhitney.Linear.Box.expense_pos
#print axioms MixedWhitney.Linear.Box.reaches
#print axioms MixedWhitney.Linear.Box.cost
#print axioms MixedWhitney.Linear.Box.variation
#print axioms MixedWhitney.Linear.Box.movement
#print axioms MixedWhitney.Linear.rows_smooth
#print axioms MixedWhitney.Linear.Box.uniform
#print axioms MixedWhitney.Linear.Box.smooth
#print axioms MixedWhitney.Linear.Box.final_cost
#print axioms MixedWhitney.Linear.Box.same
#print axioms MixedWhitney.Linear.Box.tent_core
#print axioms MixedWhitney.Linear.Box.tent_zero
#print axioms MixedWhitney.Linear.Box.make
#print axioms MixedWhitney.Linear.cardinal_constant
#print axioms MixedWhitney.Linear.spike_all
#print axioms MixedWhitney.Linear.Mask.cardinal
#print axioms MixedWhitney.Linear.Mask.vanish
#print axioms MixedWhitney.Linear.spike_size
#print axioms MixedWhitney.Linear.distribute
#print axioms MixedWhitney.Linear.Mask.charge
#print axioms MixedWhitney.Linear.Mask.production
#print axioms MixedWhitney.Linear.constant_control
#print axioms MixedWhitney.Linear.make_columns
#print axioms MixedWhitney.Linear.Radii.columns
#print axioms MixedWhitney.Linear.B.columns
#print axioms MixedWhitney.Linear.roumieu_masks
#print axioms MixedWhitney.Linear.R.columns
#print axioms MixedWhitney.Linear.smooth_derivative
#print axioms MixedWhitney.Linear.Columns.summable_envelope
#print axioms MixedWhitney.Linear.Columns.Fit.term
#print axioms MixedWhitney.Linear.Columns.Fit.sum
#print axioms MixedWhitney.Linear.Columns.Fit.estimate_row
#print axioms MixedWhitney.Linear.Columns.Fit.synthesis
#print axioms MixedWhitney.Linear.Columns.Fit.converges
#print axioms MixedWhitney.Linear.Columns.add
#print axioms MixedWhitney.Linear.Columns.smul
#print axioms MixedWhitney.Linear.Columns.Fit.member
#print axioms MixedWhitney.Linear.R.operator
#print axioms MixedWhitney.Linear.B.operator
#print axioms MixedWhitney.Linear.axis_bound
#print axioms MixedWhitney.Linear.Step.axes
#print axioms MixedWhitney.Linear.RightR.rays
#print axioms MixedWhitney.Linear.RightB.rays
#print axioms MixedWhitney.Linear.roumieu_criterion
#print axioms MixedWhitney.Linear.beurling_criterion
#print axioms MixedWhitney.Linear.reserve_single
#print axioms MixedWhitney.Linear.padding
#print axioms MixedWhitney.Linear.Core.of_global
#print axioms MixedWhitney.Linear.Core.constant
#print axioms MixedWhitney.Linear.core_axis
#print axioms MixedWhitney.Linear.Padding.control
#print axioms MixedWhitney.Linear.eventual_price
#print axioms MixedWhitney.Linear.price_omega
#print axioms MixedWhitney.Linear.Mask.core
#print axioms MixedWhitney.Linear.core_mask
#print axioms MixedWhitney.Linear.Scale.coefficients
#print axioms MixedWhitney.Linear.Scale.tail
#print axioms MixedWhitney.Linear.Scale.levels
#print axioms MixedWhitney.Linear.Scale.optimal
#print axioms MixedWhitney.Linear.optimal_price
#print axioms MixedWhitney.Linear.exact_column
#print axioms MixedWhitney.Linear.overhead_pos
#print axioms MixedWhitney.Linear.optimized_test
#print axioms MixedWhitney.Linear.Channel.column
#print axioms MixedWhitney.Linear.Response.unit
#print axioms MixedWhitney.Linear.wave_all
#print axioms MixedWhitney.Linear.waveJet_eq
#print axioms MixedWhitney.Linear.wave_cost
#print axioms MixedWhitney.Linear.wave_core
#print axioms MixedWhitney.Linear.removed_deriv
#print axioms MixedWhitney.Linear.removed_origin
#print axioms MixedWhitney.Linear.removed_zero
#print axioms MixedWhitney.Linear.removed_high
#print axioms MixedWhitney.Linear.symmetric_prefix
#print axioms MixedWhitney.Linear.analytic_loss
#print axioms MixedWhitney.Linear.removed_bound
#print axioms MixedWhitney.Linear.geometric_error
#print axioms MixedWhitney.Linear.removed_window
#print axioms MixedWhitney.Linear.removed_core
#print axioms MixedWhitney.Linear.Response.truncate
#print axioms MixedWhitney.Linear.Channel.series
#print axioms MixedWhitney.Linear.Channel.realAxis
#print axioms MixedWhitney.Linear.Response.forward.next
#print axioms MixedWhitney.Linear.Response.backward.prev
#print axioms MixedWhitney.Linear.gain_of_tests
#print axioms MixedWhitney.Linear.Response.forward.tests
#print axioms MixedWhitney.Linear.Response.backward.tests
#print axioms MixedWhitney.Linear.Response.forward.gain
#print axioms MixedWhitney.Linear.Response.backward.gain
#print axioms MixedWhitney.Linear.mirror_abs
#print axioms MixedWhitney.Linear.mirror_left
#print axioms MixedWhitney.Linear.mirror_right
#print axioms MixedWhitney.Linear.mirror_deriv
#print axioms MixedWhitney.Linear.local_rows
#print axioms MixedWhitney.Linear.mul_weight
#print axioms MixedWhitney.Linear.product_bound
#print axioms MixedWhitney.Linear.collar
#print axioms MixedWhitney.Linear.Collar.vanishing
#print axioms MixedWhitney.Linear.Response.local_column
#print axioms MixedWhitney.Linear.Response.at_column
#print axioms MixedWhitney.Linear.Response.full_cardinal
#print axioms MixedWhitney.Linear.Response.recover_bound
#print axioms MixedWhitney.Linear.Channel.recover
#print axioms MixedWhitney.Linear.Columns.step
#print axioms MixedWhitney.Linear.Response.forward.operator
#print axioms MixedWhitney.Linear.Response.backward.operator
#print axioms MixedWhitney.Linear.smooth_at
#print axioms MixedWhitney.Linear.member_smooth
#print axioms MixedWhitney.Linear.algebraic_factor
#print axioms MixedWhitney.Linear.Choice.factor
#print axioms MixedWhitney.Linear.Choice.to_channel
#print axioms MixedWhitney.Linear.Choice.forward.operator
#print axioms MixedWhitney.Linear.Choice.backward.operator
#print axioms MixedWhitney.Linear.window_origin
#print axioms MixedWhitney.Linear.restrict_operator
#print axioms MixedWhitney.Linear.restriction_estimate
#print axioms MixedWhitney.Linear.MatrixR.choice
#print axioms MixedWhitney.Linear.MatrixB.choice
#print axioms MixedWhitney.Linear.complement_jet
#print axioms MixedWhitney.Linear.LocalTest.subtract
#print axioms MixedWhitney.Linear.Forward.flip
#print axioms MixedWhitney.Linear.Backward.flip
#print axioms MixedWhitney.Linear.flat_roumieu
#print axioms MixedWhitney.Linear.flat_beurling
#print axioms MixedWhitney.Linear.Exponentials.estimate.shrink
#print axioms MixedWhitney.Linear.Exponentials.model_diff
#print axioms MixedWhitney.Linear.Exponentials.deficit_tower
#print axioms MixedWhitney.Linear.Exponentials.deficit_zero
#print axioms MixedWhitney.Linear.Exponentials.attained_below
#print axioms MixedWhitney.Linear.Exponentials.deficit_bound
#print axioms MixedWhitney.Linear.Exponentials.propagation
#print axioms MixedWhitney.Linear.Exponentials.upper
#print axioms MixedWhitney.Linear.Exponentials.common_majorant
#print axioms MixedWhitney.Linear.Exponentials.half_remaining
#print axioms MixedWhitney.Linear.Exponentials.tail_control
#print axioms MixedWhitney.Linear.Exponentials.two_scales
#print axioms MixedWhitney.Linear.Exponentials.forward.strong
#print axioms MixedWhitney.Linear.Exponentials.backward.strong
#print axioms MixedWhitney.Linear.Strong.at_index
#print axioms MixedWhitney.Linear.Strong.doubling
#print axioms MixedWhitney.Linear.Strong.dyadic
#print axioms MixedWhitney.Linear.Strong.criterion
#print axioms MixedWhitney.Linear.Exponentials.nth_contact
#print axioms MixedWhitney.Linear.Exponentials.contact_power
#print axioms MixedWhitney.Linear.Exponentials.contact_range
#print axioms MixedWhitney.Linear.Exponentials.at_top
#print axioms MixedWhitney.Linear.Exponentials.sign_taylor
#print axioms MixedWhitney.Linear.Exponentials.terminal
#print axioms MixedWhitney.Linear.Exponentials.small_remainder
#print axioms MixedWhitney.Linear.Exponentials.forward.reach
#print axioms MixedWhitney.Linear.beta_compress
#print axioms MixedWhitney.Linear.compress
#print axioms MixedWhitney.Linear.Exponentials.Reach.uniform
#print axioms MixedWhitney.Linear.Exponentials.Reach.omega
#print axioms MixedWhitney.Linear.Exponentials.forward.drops
#print axioms MixedWhitney.Linear.Exponentials.Drops.repeat_drop
#print axioms MixedWhitney.Linear.Exponentials.Drops.arbitrary
#print axioms MixedWhitney.Linear.Exponentials.Drops.coefficients
#print axioms MixedWhitney.Linear.Exponentials.forward.criterion
#print axioms MixedWhitney.Linear.Exponentials.join_left
#print axioms MixedWhitney.Linear.Exponentials.join_right
#print axioms MixedWhitney.Linear.Exponentials.join_out
#print axioms MixedWhitney.Linear.Exponentials.join_smooth
#print axioms MixedWhitney.Linear.Exponentials.join_jet
#print axioms MixedWhitney.Linear.Exponentials.join_value
#print axioms MixedWhitney.Linear.Exponentials.priced_product
#print axioms MixedWhitney.Linear.Exponentials.join_cost
#print axioms MixedWhitney.Linear.Exponentials.widths_pos
#print axioms MixedWhitney.Linear.Exponentials.widths_sum
#print axioms MixedWhitney.Linear.Exponentials.widths_price
#print axioms MixedWhitney.Linear.Exponentials.join_core
#print axioms MixedWhitney.Linear.Exponentials.supply
#print axioms MixedWhitney.Linear.Recovery.probes
#print axioms MixedWhitney.Linear.Recovery.forward.criterion
#print axioms MixedWhitney.Linear.Recovery.backward.strong
#print axioms MixedWhitney.Linear.half_jet
#print axioms MixedWhitney.Linear.Step.half
#print axioms MixedWhitney.Linear.RightR.recovery
#print axioms MixedWhitney.Linear.RightB.recovery
#print axioms MixedWhitney.Linear.negative_roumieu
#print axioms MixedWhitney.Linear.negative_beurling
