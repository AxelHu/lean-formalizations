import Lean.Util.CollectAxioms
import EMLayer
import EMTree
import EMDensity
import EMReverse
import EMLow
import EMLowTree
import EMForward
import EMHigh
import EMHighTree
import EMMarks
import EMSelect
import EMFamilies
import EMCombine
import EMTruncate
import EMReverseEstimate
import EMForwardEstimate
import EMObserve
import EMTwo
import EMResidue
import EMCharacters
import EMEnergy
import EMComplement
import EMQuad
import EMRelations
import EMBands
import STInterval
import STGrids
import STSelection
import STTransfer
import EMGrid

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `EMLayer,
    `EMTree,
    `EMDensity,
    `EMReverse,
    `EMLow,
    `EMLowTree,
    `EMForward,
    `EMHigh,
    `EMHighTree,
    `EMMarks,
    `EMSelect,
    `EMFamilies,
    `EMCombine,
    `EMTruncate,
    `EMReverseEstimate,
    `EMForwardEstimate,
    `EMObserve,
    `EMTwo,
    `EMResidue,
    `EMCharacters,
    `EMEnergy,
    `EMComplement,
    `EMQuad,
    `EMRelations,
    `EMBands,
    `STInterval,
    `STGrids,
    `STSelection,
    `STTransfer,
    `EMGrid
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

#check Empirical.step_bound
#check Empirical.layers
#check Empirical.split_exists
#check Empirical.split_count
#check Empirical.load_nonneg
#check Empirical.load_step
#check Empirical.load_antitone
#check Empirical.stack
#check Empirical.count_marked
#check Empirical.crowd
#check Empirical.dictionary
#check Empirical.many_sites
#check Empirical.small_multiple
#check Empirical.reverse_unique
#check Empirical.reverse_read
#check Empirical.low_range
#check Empirical.low_stable
#check Empirical.low_free
#check Empirical.low_single
#check Empirical.count_low
#check Empirical.lift_upper
#check Empirical.part_upper
#check Empirical.child_unique
#check Empirical.forward_single
#check Empirical.high_stable
#check Empirical.high_free
#check Empirical.count_high
#check Empirical.description_count
#check Empirical.marks_recorded
#check Empirical.residue_marks
#check Empirical.mark_after
#check Empirical.select
#check Empirical.load_mono
#check Empirical.family
#check Empirical.expense
#check Empirical.combine
#check Empirical.diff_mono
#check Empirical.retained_window
#check Empirical.retained_mono
#check Empirical.threshold
#check Empirical.reverse_count
#check Empirical.forward_count
#check Empirical.near_arc
#check Empirical.reverse_hit
#check Empirical.forward_hit
#check Empirical.low_load
#check Empirical.low_words
#check Empirical.two
#check Empirical.divisor_level
#check Empirical.different_levels
#check Empirical.same_level
#check Empirical.unit_conj
#check Empirical.cancel_character
#check Empirical.pair_sum
#check Empirical.sum_square
#check Empirical.square
#check Empirical.outside
#check Empirical.exceptional
#check Empirical.no_single
#check Empirical.level.divides
#check Empirical.repeated
#check Empirical.pairs_cap
#check Empirical.quadruples
#check Empirical.unchanged
#check Empirical.separate
#check Simultaneous.dimension_of_coding
#check Simultaneous.Tile.compose
#check Simultaneous.Tile.Rule.path_props
#check Simultaneous.Tile.Rule.path_sub
#check Simultaneous.Tile.Rule.path_has_point
#check Simultaneous.Tile.Rule.hits
#check Simultaneous.Tile.Rule.separation
#check Simultaneous.dimension_of_refinable
#check Simultaneous.Tile.linear_to_holder
#check Simultaneous.Tile.gap
#check Simultaneous.Tile.divide
#check Simultaneous.eventually_absorb
#check Simultaneous.pow_then_rpow
#check Simultaneous.via_one_mesh
#check Simultaneous.via_two_meshes
#check Simultaneous.Avoid.Family.cap_pos
#check Simultaneous.Avoid.Family.cap_le
#check Simultaneous.Avoid.Family.uncap
#check Simultaneous.Avoid.spread
#check Simultaneous.Avoid.tally
#check Simultaneous.Avoid.Family.light
#check Simultaneous.Avoid.Family.small_tail
#check Simultaneous.Avoid.Family.cap_tail
#check Simultaneous.Avoid.Family.cap_budget
#check Simultaneous.Avoid.Family.length_budget
#check Simultaneous.Avoid.Family.reduced
#check Simultaneous.Avoid.Family.pick
#check Simultaneous.Avoid.Family.first
#check Simultaneous.Avoid.escape
#check Simultaneous.Avoid.fine_cover
#check Simultaneous.Avoid.infinite
#check Simultaneous.Avoid.all_tails
#check Simultaneous.Avoid.single_tail
#check Simultaneous.Avoid.one
#check Simultaneous.Avoid.two
#check Simultaneous.Avoid.one_level
#check Simultaneous.Avoid.two_levels
#check Empirical.grid_mesh
#check Empirical.power_mesh
#check Empirical.grids
#print axioms Empirical.layers
#print axioms Empirical.split_exists
#print axioms Empirical.stack
#print axioms Empirical.count_marked
#print axioms Empirical.many_sites
#print axioms Empirical.reverse_unique
#print axioms Empirical.reverse_read
#print axioms Empirical.count_low
#print axioms Empirical.child_unique
#print axioms Empirical.count_high
#print axioms Empirical.description_count
#print axioms Empirical.select
#print axioms Empirical.combine
#print axioms Empirical.threshold
#print axioms Empirical.reverse_count
#print axioms Empirical.forward_count
#print axioms Empirical.reverse_hit
#print axioms Empirical.forward_hit
#print axioms Empirical.two
#print axioms Empirical.same_level
#print axioms Empirical.cancel_character
#print axioms Empirical.square
#print axioms Empirical.outside
#print axioms Empirical.exceptional
#print axioms Empirical.quadruples
#print axioms Empirical.unchanged
#print axioms Empirical.separate
#print axioms Empirical.grids
#print axioms Simultaneous.Avoid.all_tails
#print axioms Simultaneous.Avoid.one_level
