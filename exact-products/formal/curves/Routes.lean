import CurveShift
import CurveArea
import TimePairs
import HitMoments
import MassCharge
import CurveChart
import CurveHits
import LogClock
import RadialLists
import ShortChords
import ChordSum
import CurveSquare
import SharpHits
import CurveBoxes
import CurveLoss
import NeedleSlope
import NeedleScale
import GoalSpacing
import NeedleBuckets
import NeedleRows
import PixelEvent
import PixelTimes
import PixelRequests
import PixelWindows
import PixelCharge
import PixelBound
import PixelLog
import PixelClock
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the new modules and inspect the project declarations used in their proofs. -/

open Lean
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut audit : CollectAxioms.State := {}
  let mut count := 0
  let mut decls := 0
  let mut modules := 0
  let targets : List Name := [`CurveShift, `CurveArea, `TimePairs, `HitMoments, `MassCharge, `CurveChart, `CurveHits, `LogClock, `RadialLists, `ShortChords, `ChordSum, `CurveSquare, `SharpHits, `CurveBoxes, `CurveLoss, `NeedleSlope, `NeedleScale, `GoalSpacing, `NeedleBuckets, `NeedleRows, `PixelEvent, `PixelTimes, `PixelRequests, `PixelWindows, `PixelCharge, `PixelBound, `PixelLog, `PixelClock]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let app := targets.contains mod
    if app then modules := modules + 1
    if app then
      for n in data.constNames do
        project := project.insert n
        do
          let some info := env.checked.get.find? n | throwError "missing {n}"
          if info.isUnsafe then throwError "unsafe {n}"
          match info with
          | .axiomInfo _ => throwError "local axiom {n}"
          | .thmInfo _ => count := count + 1
          | _ => pure ()
          let (_, st) := ((CollectAxioms.collect n).run env).run audit
          audit := st
          decls := decls + 1
  unless modules == targets.length do throwError "incomplete module set {modules}"
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"AUDIT_PASS {modules} modules / {decls} constants / {count} proof constants / {audit.axioms}"
  let routes : List (Name × List Name × List Name) := [
    (`FlagRecovery.Curve.curve_hit,
     [`FlagRecovery.Curve.decay, `FlagRecovery.Curve.scales, `FlagRecovery.Curve.boxes, `FlagRecovery.Curve.sum_squares, `FlagRecovery.Curve.Box.localized, `FlagRecovery.Curve.sharp_hits, `FlagRecovery.Curve.Charge.square, `FlagRecovery.Curve.radial_bound, `FlagRecovery.Curve.scale_bound, `FlagRecovery.Curve.geometric_charge, `FlagRecovery.Curve.sheet_hit, `FlagRecovery.Curve.sheet_thin, `FlagRecovery.Curve.Sparse.interval, `FlagRecovery.Curve.dyadic_chord, `FlagRecovery.Curve.trunc_double, `FlagRecovery.Curve.clip_area, `FlagRecovery.Curve.weighted_chord, `FlagRecovery.Curve.move_time, `FlagRecovery.Curve.move_height, `FlagRecovery.Curve.Charge.joint, `FlagRecovery.Curve.second_moment, `FlagRecovery.Curve.square_average], [`FlagRecovery.Curve.pair_lower, `FlagRecovery.Curve.Charge.thin]),
    (`FlagRecovery.Curve.radial_hits,
     [`FlagRecovery.Curve.curve_hits, `FlagRecovery.Curve.radial_bound, `FlagRecovery.Curve.scale_bound, `FlagRecovery.Curve.geometric_charge, `FlagRecovery.Curve.sheet_hit, `FlagRecovery.Curve.sheet_thin, `FlagRecovery.Curve.Sparse.interval, `FlagRecovery.Curve.Charge.thin, `FlagRecovery.Curve.Charge.joint, `FlagRecovery.Curve.lower, `FlagRecovery.Curve.pair_lower, `FlagRecovery.Curve.gap_from, `FlagRecovery.Curve.cube_average, `FlagRecovery.Curve.weighted_chord, `FlagRecovery.Curve.move_time, `FlagRecovery.Curve.move_height], [`FlagRecovery.Curve.dyadic_chord, `FlagRecovery.Curve.Charge.square]),
    (`FlagRecovery.Curve.sum_cubes,
     [`FlagRecovery.Curve.linear_bill, `FlagRecovery.Curve.cube_from_linear], []),
    (`FlagRecovery.Curve.Grid.sharp_upper,
     [`FlagRecovery.Curve.Grid.event_upper, `FlagRecovery.Curve.Grid.cover_power, `FlagRecovery.Curve.Grid.coefficient, `FlagRecovery.Curve.Grid.event_charge, `FlagRecovery.Curve.Grid.unique_input, `FlagRecovery.Curve.Grid.view_visit, `FlagRecovery.Curve.Grid.view_thin, `FlagRecovery.Curve.Grid.horizontal, `FlagRecovery.Curve.Grid.single_window, `FlagRecovery.Curve.Grid.event_length, `FlagRecovery.Curve.Grid.event_meas, `FlagRecovery.Curve.Charge.square, `FlagRecovery.Curve.dyadic_chord], [`FlagRecovery.Curve.Grid.separated, `FlagRecovery.Curve.Grid.site_count]),
    (`FlagRecovery.Curve.Grid.sharp_lower,
     [`FlagRecovery.Curve.Grid.site_count, `FlagRecovery.Curve.Grid.row_size, `FlagRecovery.Curve.Grid.per_bucket, `FlagRecovery.Curve.Grid.choose_depth, `FlagRecovery.Curve.Grid.compress, `FlagRecovery.Curve.Grid.thin_slope, `FlagRecovery.Curve.Grid.dist_formula, `FlagRecovery.Curve.Grid.raw_gap, `FlagRecovery.Curve.Grid.sum_requests, `FlagRecovery.Curve.Grid.assigned_sum, `FlagRecovery.Curve.Grid.source_row, `FlagRecovery.Curve.Grid.unique_output, `FlagRecovery.Curve.Grid.slot_visit, `FlagRecovery.Curve.Grid.slot_displacement, `FlagRecovery.Curve.Grid.round_gap, `FlagRecovery.Curve.Grid.slot_length, `FlagRecovery.Curve.Grid.source_mem], [`FlagRecovery.Curve.Grid.sharp_upper]),
    (`FlagRecovery.Curve.Grid.optimal_rate,
     [`FlagRecovery.Curve.Grid.sharp_grid, `FlagRecovery.Curve.Grid.rate_scale, `FlagRecovery.Curve.Grid.log_scale, `FlagRecovery.Curve.Grid.sharp_upper, `FlagRecovery.Curve.Grid.sharp_lower, `FlagRecovery.Curve.Grid.goal_gap, `FlagRecovery.Curve.Grid.separated, `FlagRecovery.Curve.Grid.sites_nonempty, `FlagRecovery.Curve.Grid.grid_sites], []),
    (`FlagRecovery.Curve.Grid.no_uniform_square,
     [`FlagRecovery.Curve.Grid.optimal_rate, `FlagRecovery.Curve.Grid.sharp_lower, `FlagRecovery.Curve.Grid.log_scale], []),
    (`FlagRecovery.Curve.Grid.optimal_log_clock,
     [`FlagRecovery.Curve.Grid.optimal_rate, `FlagRecovery.Curve.Grid.compare_clocks, `FlagRecovery.Curve.Grid.scale_lower, `FlagRecovery.Curve.Grid.scale_covers, `FlagRecovery.Curve.scale_bound, `FlagRecovery.Curve.Grid.sharp_grid, `FlagRecovery.Curve.Grid.sharp_lower, `FlagRecovery.Curve.Grid.sharp_upper], [])]
  for (goal, required, excluded) in routes do
    let mut seen : NameSet := {}
    let mut stack := [goal]
    while !stack.isEmpty do
      let some n := stack.head? | throwError "empty stack"
      stack := stack.drop 1
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "unknown constant {n}"
      for dep in c.getUsedConstantsAsSet do
        if project.contains dep && !seen.contains dep then
          stack := dep :: stack
    for n in required do
      unless seen.contains n do throwError "{goal} misses {n}"
    for n in excluded do
      unless project.contains n do throwError "unknown exclusion {n}"
      if seen.contains n then throwError "{goal} uses {n}"
    logInfo m!"ROUTE_PASS {goal} includes {required} excludes {excluded}"
  logInfo m!"PASS {routes.length} routes checked."

#check FlagRecovery.Curve.curve_hit
#print axioms FlagRecovery.Curve.curve_hit
#check FlagRecovery.Curve.radial_hits
#print axioms FlagRecovery.Curve.radial_hits
#check FlagRecovery.Curve.sum_cubes
#print axioms FlagRecovery.Curve.sum_cubes
#check FlagRecovery.Curve.Grid.sharp_upper
#print axioms FlagRecovery.Curve.Grid.sharp_upper
#check FlagRecovery.Curve.Grid.sharp_lower
#print axioms FlagRecovery.Curve.Grid.sharp_lower
#check FlagRecovery.Curve.Grid.optimal_rate
#print axioms FlagRecovery.Curve.Grid.optimal_rate
#check FlagRecovery.Curve.Grid.no_uniform_square
#print axioms FlagRecovery.Curve.Grid.no_uniform_square
#check FlagRecovery.Curve.Grid.optimal_log_clock
#print axioms FlagRecovery.Curve.Grid.optimal_log_clock
#check FlagRecovery.Curve.curve_hits
#print axioms FlagRecovery.Curve.curve_hits
#check FlagRecovery.Curve.sharp_hits
#print axioms FlagRecovery.Curve.sharp_hits
#check FlagRecovery.Curve.boxes
#print axioms FlagRecovery.Curve.boxes
#check FlagRecovery.Curve.Grid.sharp_grid
#print axioms FlagRecovery.Curve.Grid.sharp_grid
#print FlagRecovery.Curve.Sparse
#print FlagRecovery.Curve.Charge
#print FlagRecovery.Curve.Box
#print FlagRecovery.Curve.Box.paid
#print FlagRecovery.Curve.Box.cost
#print FlagRecovery.Curve.Box.input
#print FlagRecovery.Curve.Box.output
#print FlagRecovery.Curve.Box.hits
#print FlagRecovery.Curve.travel
#print FlagRecovery.Curve.length
#print FlagRecovery.Curve.active
#print FlagRecovery.Curve.radial
#print FlagRecovery.Curve.scale
#print FlagRecovery.Curve.time
#print FlagRecovery.Curve.logTime
#print FlagRecovery.Curve.Grid.duration
#print FlagRecovery.Curve.Grid.logDuration
#print FlagRecovery.Curve.Grid.accepts
#print FlagRecovery.Curve.Grid.visit
#print FlagRecovery.Curve.Grid.Half
#print FlagRecovery.Curve.Grid.Separated
#print FlagRecovery.Curve.Grid.rate
#print FlagRecovery.Curve.Grid.rows
#print FlagRecovery.Curve.Grid.targets
#print FlagRecovery.Curve.Grid.units
#print FlagRecovery.Curve.Grid.snap
#print FlagRecovery.Curve.Grid.drift
#print FlagRecovery.Curve.Grid.slope
#print FlagRecovery.Curve.Grid.goal
#print FlagRecovery.Curve.Grid.X
#print FlagRecovery.Curve.Grid.Y
#print FlagRecovery.Curve.Grid.raw
#print FlagRecovery.Curve.Grid.centre
#print FlagRecovery.Curve.Grid.ordinate
#print FlagRecovery.Curve.Grid.source
#print FlagRecovery.Curve.Grid.grid
#print FlagRecovery.Curve.Grid.sites
#print FlagRecovery.Curve.Grid.tick
#print FlagRecovery.Curve.Grid.slot
