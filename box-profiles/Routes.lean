import Lean.Util.CollectAxioms
import BZMean
import BZCaps
import BZSingleCap
import BZCapStep
import BZDrift
import BZTree
import BZIteration
import BZShoulder
import BZLeaf
import BZBlock
import BZProduct
import BZJumps
import BZPanel
import BZSwitch
import BZCombined
import BZRank
import BZObstruction
import BZPartition
import BZMesh
import BZEnclosures
import BZSelect
import BZClockCap
import BZClockStep
import BZDeadline
import BZStopped
import BZTwoRates
import BZShared
import BZTail
import BZClipped
import BZSlope
import BZValue
import BZSharp

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `BZMean,
    `BZCaps,
    `BZSingleCap,
    `BZCapStep,
    `BZDrift,
    `BZTree,
    `BZIteration,
    `BZShoulder,
    `BZLeaf,
    `BZBlock,
    `BZProduct,
    `BZJumps,
    `BZPanel,
    `BZSwitch,
    `BZCombined,
    `BZRank,
    `BZObstruction,
    `BZPartition,
    `BZMesh,
    `BZEnclosures,
    `BZSelect,
    `BZClockCap,
    `BZClockStep,
    `BZDeadline,
    `BZStopped,
    `BZTwoRates,
    `BZShared,
    `BZTail,
    `BZClipped,
    `BZSlope,
    `BZValue,
    `BZSharp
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

#check BoxRank.avg_mono
#check BoxRank.avg_add
#check BoxRank.avg_sub
#check BoxRank.avg_scale
#check BoxRank.avg_sum
#check BoxRank.avg_nn
#check BoxRank.avg_const
#check BoxRank.avg_single
#check BoxRank.cut_nonneg
#check BoxRank.cut_lower
#check BoxRank.cut_step
#check BoxRank.cut_sum
#check BoxRank.small_sum
#check BoxRank.caps_top
#check BoxRank.caps_line
#check BoxRank.caps_tiny
#check BoxRank.cap_slope
#check BoxRank.cap_large
#check BoxRank.cap_step
#check BoxRank.caps_step
#check BoxRank.dip_nn
#check BoxRank.dip_lip
#check BoxRank.dip_avg
#check BoxRank.dip_step
#check BoxRank.Tree.readout_mono
#check BoxRank.Tree.readout_add
#check BoxRank.Tree.readout_sub
#check BoxRank.Tree.readout_scale
#check BoxRank.Tree.readout_const
#check BoxRank.Tree.onLeaves_imp
#check BoxRank.Tree.iterate_dip
#check BoxRank.Tree.dist_estimate
#check BoxRank.Tree.final_travel
#check BoxRank.Tree.recover
#check BoxRank.jump_nn
#check BoxRank.height_nn
#check BoxRank.height_top
#check BoxRank.shoulder_top
#check BoxRank.shoulder_mono
#check BoxRank.shoulder_tangent
#check BoxRank.shoulder_near
#check BoxRank.shoulder_far
#check BoxRank.shoulder_leaf
#check BoxRank.Tree.cost_nn
#check BoxRank.Tree.travel_nn
#check BoxRank.Tree.loss_nn
#check BoxRank.Tree.block
#check BoxRank.avg_split
#check BoxRank.avg_sep
#check BoxRank.avg_fst
#check BoxRank.avg_snd
#check BoxRank.avg_height
#check BoxRank.other_shift
#check BoxRank.jump_compare
#check BoxRank.jump_axes
#check BoxRank.gap_nn
#check BoxRank.panel_independent
#check BoxRank.panel_small
#check BoxRank.panel_compare
#check BoxRank.switch_bounds
#check BoxRank.panel
#check BoxRank.Tree.two_directions
#check BoxRank.free_exists
#check BoxRank.block_above
#check BoxRank.obstruction
#check BoxRank.same_span
#check BoxRank.tight_union
#check BoxRank.block_disjoint
#check BoxRank.block_strict
#check BoxRank.singleton_tight
#check BoxRank.block_cover
#check BoxRank.mem_blocks
#check BoxRank.block_union
#check BoxRank.block_cost
#check BoxRank.block_budget
#check BoxRank.face_mono
#check BoxRank.total_mono
#check BoxRank.max_face
#check BoxRank.total_submodular
#check BoxRank.total_unit
#check BoxRank.total_lower
#check BoxRank.unit_width
#check BoxRank.enclosed
#check BoxRank.sum_meet_faces
#check BoxRank.separated_faces
#check BoxRank.separated_hulls
#check BoxRank.select_cells
#check BoxRank.free_of_smaller
#check BoxRank.grouped_face_le
#check BoxRank.stop_length
#check BoxRank.stop_price
#check BoxRank.paid_eq
#check BoxRank.paid_below
#check BoxRank.reprice
#check BoxRank.feasible_step
#check BoxRank.interval_starts_late
#check BoxRank.minimum_exists
#check BoxRank.slack_spec
#check BoxRank.slack_le
#check BoxRank.endpoint_le
#check BoxRank.endpoint_next
#check BoxRank.endpoint_zero
#check BoxRank.endpoint_nonneg
#check BoxRank.stopped
#check BoxRank.next_deadline
#check BoxRank.two_rate_partition
#check BoxRank.separate_shared
#check BoxRank.translate_test
#check BoxRank.square_remainder
#check BoxRank.area_bellman
#check BoxRank.area_equality
#check BoxRank.area_cap_zero
#check BoxRank.area_before
#check BoxRank.area_after
#check BoxRank.area_dom
#check BoxRank.area_growth
#check BoxRank.area_linear
#check BoxRank.area_strip
#check BoxRank.linear_branch
#check BoxRank.area_step
#check BoxRank.clipped_step
#check BoxRank.exact_free_step
#check BoxRank.contact
#check BoxRank.exact_crossing
#check BoxRank.capped_value
#check BoxRank.partition_bound
#print axioms BoxRank.avg_mono
#print axioms BoxRank.avg_add
#print axioms BoxRank.avg_sub
#print axioms BoxRank.avg_scale
#print axioms BoxRank.avg_sum
#print axioms BoxRank.avg_nn
#print axioms BoxRank.avg_const
#print axioms BoxRank.avg_single
#print axioms BoxRank.cut_nonneg
#print axioms BoxRank.cut_lower
#print axioms BoxRank.cut_step
#print axioms BoxRank.cut_sum
#print axioms BoxRank.small_sum
#print axioms BoxRank.caps_top
#print axioms BoxRank.caps_line
#print axioms BoxRank.caps_tiny
#print axioms BoxRank.cap_slope
#print axioms BoxRank.cap_large
#print axioms BoxRank.cap_step
#print axioms BoxRank.caps_step
#print axioms BoxRank.dip_nn
#print axioms BoxRank.dip_lip
#print axioms BoxRank.dip_avg
#print axioms BoxRank.dip_step
#print axioms BoxRank.Tree.readout_mono
#print axioms BoxRank.Tree.readout_add
#print axioms BoxRank.Tree.readout_sub
#print axioms BoxRank.Tree.readout_scale
#print axioms BoxRank.Tree.readout_const
#print axioms BoxRank.Tree.onLeaves_imp
#print axioms BoxRank.Tree.iterate_dip
#print axioms BoxRank.Tree.dist_estimate
#print axioms BoxRank.Tree.final_travel
#print axioms BoxRank.Tree.recover
#print axioms BoxRank.jump_nn
#print axioms BoxRank.height_nn
#print axioms BoxRank.height_top
#print axioms BoxRank.shoulder_top
#print axioms BoxRank.shoulder_mono
#print axioms BoxRank.shoulder_tangent
#print axioms BoxRank.shoulder_near
#print axioms BoxRank.shoulder_far
#print axioms BoxRank.shoulder_leaf
#print axioms BoxRank.Tree.cost_nn
#print axioms BoxRank.Tree.travel_nn
#print axioms BoxRank.Tree.loss_nn
#print axioms BoxRank.Tree.block
#print axioms BoxRank.avg_split
#print axioms BoxRank.avg_sep
#print axioms BoxRank.avg_fst
#print axioms BoxRank.avg_snd
#print axioms BoxRank.avg_height
#print axioms BoxRank.other_shift
#print axioms BoxRank.jump_compare
#print axioms BoxRank.jump_axes
#print axioms BoxRank.gap_nn
#print axioms BoxRank.panel_independent
#print axioms BoxRank.panel_small
#print axioms BoxRank.panel_compare
#print axioms BoxRank.switch_bounds
#print axioms BoxRank.panel
#print axioms BoxRank.Tree.two_directions
#print axioms BoxRank.free_exists
#print axioms BoxRank.block_above
#print axioms BoxRank.obstruction
#print axioms BoxRank.same_span
#print axioms BoxRank.tight_union
#print axioms BoxRank.block_disjoint
#print axioms BoxRank.block_strict
#print axioms BoxRank.singleton_tight
#print axioms BoxRank.block_cover
#print axioms BoxRank.mem_blocks
#print axioms BoxRank.block_union
#print axioms BoxRank.block_cost
#print axioms BoxRank.block_budget
#print axioms BoxRank.face_mono
#print axioms BoxRank.total_mono
#print axioms BoxRank.max_face
#print axioms BoxRank.total_submodular
#print axioms BoxRank.total_unit
#print axioms BoxRank.total_lower
#print axioms BoxRank.unit_width
#print axioms BoxRank.enclosed
#print axioms BoxRank.sum_meet_faces
#print axioms BoxRank.separated_faces
#print axioms BoxRank.separated_hulls
#print axioms BoxRank.select_cells
#print axioms BoxRank.free_of_smaller
#print axioms BoxRank.grouped_face_le
#print axioms BoxRank.stop_length
#print axioms BoxRank.stop_price
#print axioms BoxRank.paid_eq
#print axioms BoxRank.paid_below
#print axioms BoxRank.reprice
#print axioms BoxRank.feasible_step
#print axioms BoxRank.interval_starts_late
#print axioms BoxRank.minimum_exists
#print axioms BoxRank.slack_spec
#print axioms BoxRank.slack_le
#print axioms BoxRank.endpoint_le
#print axioms BoxRank.endpoint_next
#print axioms BoxRank.endpoint_zero
#print axioms BoxRank.endpoint_nonneg
#print axioms BoxRank.stopped
#print axioms BoxRank.next_deadline
#print axioms BoxRank.two_rate_partition
#print axioms BoxRank.separate_shared
#print axioms BoxRank.translate_test
#print axioms BoxRank.square_remainder
#print axioms BoxRank.area_bellman
#print axioms BoxRank.area_equality
#print axioms BoxRank.area_cap_zero
#print axioms BoxRank.area_before
#print axioms BoxRank.area_after
#print axioms BoxRank.area_dom
#print axioms BoxRank.area_growth
#print axioms BoxRank.area_linear
#print axioms BoxRank.area_strip
#print axioms BoxRank.linear_branch
#print axioms BoxRank.area_step
#print axioms BoxRank.clipped_step
#print axioms BoxRank.exact_free_step
#print axioms BoxRank.contact
#print axioms BoxRank.exact_crossing
#print axioms BoxRank.capped_value
#print axioms BoxRank.partition_bound
