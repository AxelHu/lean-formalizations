import FlagMinor
import ZoomPolynomial
import MinorError
import ChartError
import OpenWitness
import PolynomialCoordinates
import UniformEscape
import AnchorTest
import RankLoss
import ReturnCounts
import TaggedLower
import MarkedReturns
import Posterior
import RankWindow
import PivotNull
import Depth
import EndpointPair
import InverseDepth
import WindowPrice
import ExponentialTail
import ExpectedMass
import SamplePair
import WeightedSteps
import BlockSchedule
import CappedSpeed
import Selection
import CodedPair
import FiniteCover
import CoverLower
import PairTest
import CommonCubes
import EveryShell
import FirstDifference
import MeasurableDepth
import Realize
import LabelMeans
import AllDepths
import AllRadii
import MeasuredImages
import LocalDimensions
import RankPositions
import PairCounts
import ReferenceCounts
import CoupledCounts
import TransferCounts
import CoupledPivot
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
  let targets : List Name := [`FlagMinor, `ZoomPolynomial, `MinorError, `ChartError, `OpenWitness, `PolynomialCoordinates, `UniformEscape, `AnchorTest, `RankLoss, `ReturnCounts, `TaggedLower, `MarkedReturns, `Posterior, `RankWindow, `PivotNull, `Depth, `EndpointPair, `InverseDepth, `WindowPrice, `ExponentialTail, `ExpectedMass, `SamplePair, `WeightedSteps, `BlockSchedule, `CappedSpeed, `Selection, `CodedPair, `FiniteCover, `CoverLower, `PairTest, `CommonCubes, `EveryShell, `FirstDifference, `MeasurableDepth, `Realize, `LabelMeans, `AllDepths, `AllRadii, `MeasuredImages, `LocalDimensions, `RankPositions, `PairCounts, `ReferenceCounts, `CoupledCounts, `TransferCounts, `CoupledPivot]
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
    (`FlagRecovery.Smooth.single_root,
     [`FlagRecovery.Smooth.flat, `FlagRecovery.Smooth.shear, `FlagRecovery.Smooth.add_column, `FlagRecovery.Smooth.replace_column], []),
    (`FlagRecovery.Smooth.all_escape,
     [`FlagRecovery.Smooth.support_bound, `FlagRecovery.Smooth.eval_scale, `FlagRecovery.Smooth.eval_continuous, `FlagRecovery.Smooth.unit_data, `FlagRecovery.Smooth.normalize_polynomial, `FlagRecovery.Smooth.anchor_bound, `FlagRecovery.Smooth.unit_escape], [`FlagRecovery.Smooth.single_root]),
    (`FlagRecovery.Smooth.rank_loss,
     [`FlagRecovery.Smooth.all_escape, `FlagRecovery.Smooth.zoom_degree, `FlagRecovery.Smooth.two_anchors, `FlagRecovery.Smooth.single_root, `FlagRecovery.Smooth.eval_zoom, `FlagRecovery.Smooth.small_value, `FlagRecovery.Smooth.det_error, `FlagRecovery.Smooth.read_error, `FlagRecovery.Smooth.chart_bound], [`FlagRecovery.Smooth.tagged_lower]),
    (`FlagRecovery.Smooth.marked_returns,
     [`FlagRecovery.Smooth.score_invariant, `FlagRecovery.Smooth.tagged_lower, `FlagRecovery.Smooth.recurs_eq, `FlagRecovery.Smooth.recurs_measurable], [`FlagRecovery.Smooth.rank_loss]),
    (`FlagRecovery.Smooth.pivot_null,
     [`FlagRecovery.Smooth.marked_returns, `FlagRecovery.Smooth.countLimit_of_L1, `FlagRecovery.Smooth.posterior_limit, `FlagRecovery.Smooth.zero_of_losses, `FlagRecovery.Smooth.zero_of_marked_losses, `FlagRecovery.Smooth.rank_window_loss, `FlagRecovery.Smooth.force_loss, `FlagRecovery.Smooth.rank_loss, `FlagRecovery.Smooth.support_bound, `FlagRecovery.Smooth.zoom_degree, `FlagRecovery.Smooth.two_anchors, `FlagRecovery.Smooth.det_error], []),
    (`FlagRecovery.Smooth.Positions.first_pivots,
     [`FlagRecovery.Smooth.Positions.consecutive, `FlagRecovery.Smooth.Positions.span], [`FlagRecovery.Smooth.pivot_null]),
    (`FlagRecovery.Smooth.Schedule.selection,
     [`FlagRecovery.Smooth.Depth.ends, `FlagRecovery.Smooth.Depth.compare, `FlagRecovery.Smooth.Depth.long_fraction, `FlagRecovery.Smooth.Schedule.even_blocks, `FlagRecovery.Smooth.Schedule.odd_blocks, `FlagRecovery.Smooth.Schedule.step_speed, `FlagRecovery.Smooth.Schedule.dominates, `FlagRecovery.Smooth.Schedule.converges], []),
    (`FlagRecovery.Smooth.Schedule.coded_pair,
     [`FlagRecovery.Smooth.Schedule.growth, `FlagRecovery.Smooth.Schedule.selection, `FlagRecovery.Smooth.Schedule.triangle, `FlagRecovery.Smooth.Depth.sample_pair, `FlagRecovery.Smooth.Depth.surprise, `FlagRecovery.Smooth.Depth.full_mass_bound, `FlagRecovery.Smooth.Depth.bill_bound, `FlagRecovery.Smooth.Depth.total_price, `FlagRecovery.Smooth.Depth.prefix_credit, `FlagRecovery.Smooth.Depth.local_pair, `FlagRecovery.Smooth.Depth.invert, `FlagRecovery.Smooth.Depth.stamp_compare, `FlagRecovery.Smooth.Depth.lower_compare, `FlagRecovery.Smooth.Depth.upper_compare, `FlagRecovery.Smooth.ae_small_mass], []),
    (`FlagRecovery.Smooth.PairTest.pair_estimate,
     [`FlagRecovery.Smooth.PairTest.first_moment, `FlagRecovery.Smooth.CommonCubes.split, `FlagRecovery.Smooth.CommonCubes.shell_bound, `FlagRecovery.Smooth.CommonCubes.uniform_small, `FlagRecovery.Smooth.Depth.pay_total, `FlagRecovery.Smooth.Depth.pay_tail, `FlagRecovery.Smooth.Depth.pay_last, `FlagRecovery.Smooth.Depth.pay_shell], []),
    (`FlagRecovery.Smooth.cover_lower_swapped,
     [`FlagRecovery.Smooth.cover_lower, `FlagRecovery.Smooth.FiniteCover.mass_ge, `FlagRecovery.Smooth.FiniteCover.cheap_total, `FlagRecovery.Smooth.FiniteCover.exceptional_le, `FlagRecovery.Smooth.ae_reverse], [`FlagRecovery.Smooth.PairTest.pair_estimate]),
    (`FlagRecovery.Smooth.PairTest.prescribed,
     [`FlagRecovery.Smooth.Schedule.average_converges, `FlagRecovery.Smooth.Schedule.path_measurable, `FlagRecovery.Smooth.PairTest.measurable_achieved, `FlagRecovery.Smooth.cover_lower_swapped, `FlagRecovery.Smooth.PairTest.pair_estimate, `FlagRecovery.Smooth.Schedule.coded_pair, `FlagRecovery.Smooth.PairTest.realize], []),
    (`FlagRecovery.Smooth.Images.prescribed_dimensions,
     [`FlagRecovery.Smooth.continuous_radii, `FlagRecovery.Smooth.between_levels, `FlagRecovery.Smooth.radius_limits, `FlagRecovery.Smooth.Images.mass_eq, `FlagRecovery.Smooth.Images.typical_support, `FlagRecovery.Smooth.Images.sampled_bounded, `FlagRecovery.Smooth.PairTest.prescribed, `FlagRecovery.Smooth.Schedule.selection, `FlagRecovery.Smooth.Schedule.growth, `FlagRecovery.Smooth.Depth.sample, `FlagRecovery.Smooth.Depth.stamp_compare, `FlagRecovery.Smooth.Depth.local_pair, `FlagRecovery.Smooth.PairTest.first_moment, `FlagRecovery.Smooth.FiniteCover.mass_ge, `FlagRecovery.Smooth.ae_reverse, `FlagRecovery.Smooth.Depth.pay_total, `FlagRecovery.Smooth.Schedule.average_converges], [`FlagRecovery.Smooth.pivot_null]),
    (`FlagRecovery.Smooth.Counts.transfer,
     [`FlagRecovery.Smooth.Counts.normalized, `FlagRecovery.Smooth.Counts.comparison, `FlagRecovery.Smooth.Counts.integral_cross, `FlagRecovery.Smooth.Counts.expand, `FlagRecovery.Smooth.Counts.integral_sum, `FlagRecovery.Smooth.Counts.compare_sum], []),
    (`FlagRecovery.Smooth.pivot_from_pairs,
     [`FlagRecovery.Smooth.Counts.transfer, `FlagRecovery.Smooth.Counts.comparison, `FlagRecovery.Smooth.Counts.normalized, `FlagRecovery.Smooth.Counts.integral_cross, `FlagRecovery.Smooth.pivot_null, `FlagRecovery.Smooth.tagged_lower, `FlagRecovery.Smooth.support_bound, `FlagRecovery.Smooth.rank_window_loss, `FlagRecovery.Smooth.zero_of_marked_losses], [`FlagRecovery.Smooth.Images.prescribed_dimensions])]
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

#check FlagRecovery.Smooth.single_root
#print axioms FlagRecovery.Smooth.single_root
#check FlagRecovery.Smooth.all_escape
#print axioms FlagRecovery.Smooth.all_escape
#check FlagRecovery.Smooth.rank_loss
#print axioms FlagRecovery.Smooth.rank_loss
#check FlagRecovery.Smooth.marked_returns
#print axioms FlagRecovery.Smooth.marked_returns
#check FlagRecovery.Smooth.pivot_null
#print axioms FlagRecovery.Smooth.pivot_null
#check FlagRecovery.Smooth.Positions.first_pivots
#print axioms FlagRecovery.Smooth.Positions.first_pivots
#check FlagRecovery.Smooth.Schedule.selection
#print axioms FlagRecovery.Smooth.Schedule.selection
#check FlagRecovery.Smooth.Schedule.coded_pair
#print axioms FlagRecovery.Smooth.Schedule.coded_pair
#check FlagRecovery.Smooth.PairTest.pair_estimate
#print axioms FlagRecovery.Smooth.PairTest.pair_estimate
#check FlagRecovery.Smooth.cover_lower_swapped
#print axioms FlagRecovery.Smooth.cover_lower_swapped
#check FlagRecovery.Smooth.PairTest.prescribed
#print axioms FlagRecovery.Smooth.PairTest.prescribed
#check FlagRecovery.Smooth.Images.prescribed_dimensions
#print axioms FlagRecovery.Smooth.Images.prescribed_dimensions
#check FlagRecovery.Smooth.Counts.transfer
#print axioms FlagRecovery.Smooth.Counts.transfer
#check FlagRecovery.Smooth.pivot_from_pairs
#print axioms FlagRecovery.Smooth.pivot_from_pairs
#check FlagRecovery.Smooth.Positions.sharp_index
#print axioms FlagRecovery.Smooth.Positions.sharp_index
#check FlagRecovery.Smooth.Positions.consecutive
#print axioms FlagRecovery.Smooth.Positions.consecutive
#check FlagRecovery.Smooth.rank_window_loss
#print axioms FlagRecovery.Smooth.rank_window_loss
#check FlagRecovery.Smooth.tagged_lower
#print axioms FlagRecovery.Smooth.tagged_lower
#check FlagRecovery.Smooth.Depth.inverse_limits
#print axioms FlagRecovery.Smooth.Depth.inverse_limits
#check FlagRecovery.Smooth.continuous_radii
#print axioms FlagRecovery.Smooth.continuous_radii
#print FlagRecovery.Smooth.chart
#print FlagRecovery.Smooth.cols
#print FlagRecovery.Smooth.read
#print FlagRecovery.Smooth.zoom
#print FlagRecovery.Smooth.OpenChart
#print FlagRecovery.Smooth.hit
#print FlagRecovery.Smooth.front
#print FlagRecovery.Smooth.back
#print FlagRecovery.Smooth.Sample
#print FlagRecovery.Smooth.RankWindow
#print FlagRecovery.Smooth.hits
#print FlagRecovery.Smooth.CountLimit
#print FlagRecovery.Smooth.recurs
#print FlagRecovery.Smooth.tagged
#print FlagRecovery.Smooth.highScores
#print FlagRecovery.Smooth.posterior
#print FlagRecovery.Smooth.Positions.Relevant
#print FlagRecovery.Smooth.Depth
#print FlagRecovery.Smooth.Depth.stamp
#print FlagRecovery.Smooth.Depth.cut
#print FlagRecovery.Smooth.Depth.frequency
#print FlagRecovery.Smooth.Depth.price
#print FlagRecovery.Smooth.Depth.target
#print FlagRecovery.Smooth.Depth.bill
#print FlagRecovery.Smooth.Schedule.start
#print FlagRecovery.Smooth.Schedule.first
#print FlagRecovery.Smooth.Schedule.cap
#print FlagRecovery.Smooth.Schedule.rise
#print FlagRecovery.Smooth.Schedule.path
#print FlagRecovery.Smooth.Schedule.average
#print FlagRecovery.Smooth.Schedule.prescribe
#print FlagRecovery.Smooth.FiniteCover
#print FlagRecovery.Smooth.FiniteCover.Covers
#print FlagRecovery.Smooth.CommonCubes
#print FlagRecovery.Smooth.CommonCubes.shell
#print FlagRecovery.Smooth.PairTest
#print FlagRecovery.Smooth.PairTest.ball
#print FlagRecovery.Smooth.PairTest.mass
#print FlagRecovery.Smooth.PairTest.collision
#print FlagRecovery.Smooth.PairTest.Spreads
#print FlagRecovery.Smooth.Images.test
#print FlagRecovery.Smooth.Images.imageMeasure
#print FlagRecovery.Smooth.localRatio
#print FlagRecovery.Smooth.HasPair
#print FlagRecovery.Smooth.Counts.Reference
#print FlagRecovery.Smooth.Counts.mean
#print FlagRecovery.Smooth.Counts.cross
#print FlagRecovery.Smooth.Counts.errors
#print FlagRecovery.Smooth.Counts.differs
