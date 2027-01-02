import Lean.Util.CollectAxioms
import LSGrid
import LSScale
import LSBox
import LSFaces
import LSGrowth
import LSOccupancy
import LSProgression
import LSCrossing
import LSRound
import LSMass
import LSUpper
import LSDigit
import LSRows
import LSAllocation
import LSCosts
import LSExtension
import LSTest

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `LSGrid,
    `LSScale,
    `LSBox,
    `LSFaces,
    `LSGrowth,
    `LSOccupancy,
    `LSProgression,
    `LSCrossing,
    `LSRound,
    `LSMass,
    `LSUpper,
    `LSDigit,
    `LSRows,
    `LSAllocation,
    `LSCosts,
    `LSExtension,
    `LSTest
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

#check LinearSums.count_pos
#check LinearSums.count_mono
#check LinearSums.carry
#check LinearSums.grid_add
#check LinearSums.add_grid
#check LinearSums.count_sum
#check LinearSums.sum_count
#check LinearSums.triangle
#check LinearSums.shift_cover
#check LinearSums.face_cross
#check LinearSums.width_bound
#check LinearSums.scale_carry
#check LinearSums.dilCost_pos
#check LinearSums.count_dil
#check LinearSums.dil_add
#check LinearSums.dil_zero_set
#check LinearSums.dil_comp
#check LinearSums.dil_one
#check LinearSums.count_dil_lower
#check LinearSums.Small.mono
#check LinearSums.small_singleton
#check LinearSums.Small.add
#check LinearSums.dil_mono
#check LinearSums.Small.dilate
#check LinearSums.axis_tail
#check LinearSums.axis_add
#check LinearSums.dil_axis
#check LinearSums.axis_empty
#check LinearSums.axis_comm
#check LinearSums.Small.axis_bound
#check LinearSums.Small.box_bound
#check LinearSums.axis_box
#check LinearSums.faceCost_pos
#check LinearSums.rectangle_step
#check LinearSums.axis_pos
#check LinearSums.log_step
#check LinearSums.last_difference
#check LinearSums.grow_side
#check LinearSums.grow_box
#check LinearSums.axis_mono
#check LinearSums.axis_inc
#check LinearSums.box_inc
#check LinearSums.box_contains_dilate
#check LinearSums.lin_cover
#check LinearSums.lin_count
#check LinearSums.representative_spec
#check LinearSums.same_grid
#check LinearSums.near_grid
#check LinearSums.two_scales
#check LinearSums.decode
#check LinearSums.fixed_shift
#check LinearSums.local_grid
#check LinearSums.uniform_local
#check LinearSums.mem_progression
#check LinearSums.progression_small
#check LinearSums.initial_small
#check LinearSums.axis_contains
#check LinearSums.box_contains
#check LinearSums.initial_count
#check LinearSums.axis_radius
#check LinearSums.radius_nonneg
#check LinearSums.box_radius
#check LinearSums.initial_bound
#check LinearSums.box_early
#check LinearSums.dyadic_step
#check LinearSums.first_crossing
#check LinearSums.select_depth
#check LinearSums.digits_card
#check LinearSums.rnd_error
#check LinearSums.digit_range
#check LinearSums.lin_near
#check LinearSums.count_approx
#check LinearSums.rounded_bound
#check LinearSums.before_round
#check LinearSums.local_after_round
#check LinearSums.local_power
#check LinearSums.total_nonneg
#check LinearSums.total_mem
#check LinearSums.total_bound
#check LinearSums.cost_monotone
#check LinearSums.roundCost_pos
#check LinearSums.whole_round
#check LinearSums.rounded_log
#check LinearSums.side_choice
#check LinearSums.shrink_initial
#check LinearSums.pay_constant
#check LinearSums.finite_digit
#check LinearSums.by_groups
#check LinearSums.recover_iff
#check LinearSums.Witness.hits
#check LinearSums.eval_basis
#check LinearSums.eval_diff
#check LinearSums.one_position
#check LinearSums.two_positions
#check LinearSums.cancel_or_multiple
#check LinearSums.allocation_alternative
#check LinearSums.forced_read
#check LinearSums.uncancellable_iff
#check LinearSums.lost_nonneg
#check LinearSums.cost_nonneg
#check LinearSums.self_cost
#check LinearSums.empty_cost
#check LinearSums.pull_increases
#check LinearSums.loss_id
#check LinearSums.cost_comp
#check LinearSums.absorb_inside
#check LinearSums.candidates_nonempty
#check LinearSums.candidates_le_one
#check LinearSums.extension_ge
#check LinearSums.extension_range
#check LinearSums.agrees
#check LinearSums.extension_rule
#check LinearSums.minimal
#check LinearSums.support_of_active
#check LinearSums.zero_lin
#check LinearSums.zero_digit
#check LinearSums.digit_with_zero
#check LinearSums.cancel_expensive
#check LinearSums.joint_test

#print axioms LinearSums.count_pos
#print axioms LinearSums.count_mono
#print axioms LinearSums.carry
#print axioms LinearSums.grid_add
#print axioms LinearSums.add_grid
#print axioms LinearSums.count_sum
#print axioms LinearSums.sum_count
#print axioms LinearSums.triangle
#print axioms LinearSums.shift_cover
#print axioms LinearSums.face_cross
#print axioms LinearSums.width_bound
#print axioms LinearSums.scale_carry
#print axioms LinearSums.dilCost_pos
#print axioms LinearSums.count_dil
#print axioms LinearSums.dil_add
#print axioms LinearSums.dil_zero_set
#print axioms LinearSums.dil_comp
#print axioms LinearSums.dil_one
#print axioms LinearSums.count_dil_lower
#print axioms LinearSums.Small.mono
#print axioms LinearSums.small_singleton
#print axioms LinearSums.Small.add
#print axioms LinearSums.dil_mono
#print axioms LinearSums.Small.dilate
#print axioms LinearSums.axis_tail
#print axioms LinearSums.axis_add
#print axioms LinearSums.dil_axis
#print axioms LinearSums.axis_empty
#print axioms LinearSums.axis_comm
#print axioms LinearSums.Small.axis_bound
#print axioms LinearSums.Small.box_bound
#print axioms LinearSums.axis_box
#print axioms LinearSums.faceCost_pos
#print axioms LinearSums.rectangle_step
#print axioms LinearSums.axis_pos
#print axioms LinearSums.log_step
#print axioms LinearSums.last_difference
#print axioms LinearSums.grow_side
#print axioms LinearSums.grow_box
#print axioms LinearSums.axis_mono
#print axioms LinearSums.axis_inc
#print axioms LinearSums.box_inc
#print axioms LinearSums.box_contains_dilate
#print axioms LinearSums.lin_cover
#print axioms LinearSums.lin_count
#print axioms LinearSums.representative_spec
#print axioms LinearSums.same_grid
#print axioms LinearSums.near_grid
#print axioms LinearSums.two_scales
#print axioms LinearSums.decode
#print axioms LinearSums.fixed_shift
#print axioms LinearSums.local_grid
#print axioms LinearSums.uniform_local
#print axioms LinearSums.mem_progression
#print axioms LinearSums.progression_small
#print axioms LinearSums.initial_small
#print axioms LinearSums.axis_contains
#print axioms LinearSums.box_contains
#print axioms LinearSums.initial_count
#print axioms LinearSums.axis_radius
#print axioms LinearSums.radius_nonneg
#print axioms LinearSums.box_radius
#print axioms LinearSums.initial_bound
#print axioms LinearSums.box_early
#print axioms LinearSums.dyadic_step
#print axioms LinearSums.first_crossing
#print axioms LinearSums.select_depth
#print axioms LinearSums.digits_card
#print axioms LinearSums.rnd_error
#print axioms LinearSums.digit_range
#print axioms LinearSums.lin_near
#print axioms LinearSums.count_approx
#print axioms LinearSums.rounded_bound
#print axioms LinearSums.before_round
#print axioms LinearSums.local_after_round
#print axioms LinearSums.local_power
#print axioms LinearSums.total_nonneg
#print axioms LinearSums.total_mem
#print axioms LinearSums.total_bound
#print axioms LinearSums.cost_monotone
#print axioms LinearSums.roundCost_pos
#print axioms LinearSums.whole_round
#print axioms LinearSums.rounded_log
#print axioms LinearSums.side_choice
#print axioms LinearSums.shrink_initial
#print axioms LinearSums.pay_constant
#print axioms LinearSums.finite_digit
#print axioms LinearSums.by_groups
#print axioms LinearSums.recover_iff
#print axioms LinearSums.Witness.hits
#print axioms LinearSums.eval_basis
#print axioms LinearSums.eval_diff
#print axioms LinearSums.one_position
#print axioms LinearSums.two_positions
#print axioms LinearSums.cancel_or_multiple
#print axioms LinearSums.allocation_alternative
#print axioms LinearSums.forced_read
#print axioms LinearSums.uncancellable_iff
#print axioms LinearSums.lost_nonneg
#print axioms LinearSums.cost_nonneg
#print axioms LinearSums.self_cost
#print axioms LinearSums.empty_cost
#print axioms LinearSums.pull_increases
#print axioms LinearSums.loss_id
#print axioms LinearSums.cost_comp
#print axioms LinearSums.absorb_inside
#print axioms LinearSums.candidates_nonempty
#print axioms LinearSums.candidates_le_one
#print axioms LinearSums.extension_ge
#print axioms LinearSums.extension_range
#print axioms LinearSums.agrees
#print axioms LinearSums.extension_rule
#print axioms LinearSums.minimal
#print axioms LinearSums.support_of_active
#print axioms LinearSums.zero_lin
#print axioms LinearSums.zero_digit
#print axioms LinearSums.digit_with_zero
#print axioms LinearSums.cancel_expensive
#print axioms LinearSums.joint_test
