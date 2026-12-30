import Sampling
import ProductSampling
import Expectation
import Conditioning
import RenewalScan
import RenewalEquation
import WindowPaths
import PathCosts
import DisjointWindows
import WindowCoverage
import SelectedProduct
import WindowRules
import PriceSum
import WindowExpansion
import ActiveSegment
import PathBounds
import RenewalBounds
import MarkedStrings
import TruncatedTests
import RenewalMatrix
import RenewalCut
import Locality
import BlockCoordinates
import ObservationTest
import CutDecomposition
import PieceBounds
import CrossingBounds
import ReplaceTerminal
import CommonCut
import ErrorMargins
import AbsorbPolynomial
import FromLeft
import TailProducts
import FirstDifference
import SeriesStability
import TailRenewal
import StationaryWindows
import BlockMarginal
import SmallParameters
import ExponentChoice
import ConditionalRenewal
import MemoryWeights
import ScalarRoot
import TailCovariance
import TailForcing
import TerminalComparison
import RootDisk
import RootConstruction
import SeriesFromWindows
import TerminalRate
import ParameterSlack
import NormalizedRenewal
import ExponentialFamily
import ValidWindows
import OrdinaryIncrements
import IncrementMemory
import ExponentialObservation
import RenewalTheorem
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
  let targets : List Name := [`Sampling, `ProductSampling, `Expectation, `Conditioning, `RenewalScan, `RenewalEquation, `WindowPaths, `PathCosts, `DisjointWindows, `WindowCoverage, `SelectedProduct, `WindowRules, `PriceSum, `WindowExpansion, `ActiveSegment, `PathBounds, `RenewalBounds, `MarkedStrings, `TruncatedTests, `RenewalMatrix, `RenewalCut, `Locality, `BlockCoordinates, `ObservationTest, `CutDecomposition, `PieceBounds, `CrossingBounds, `ReplaceTerminal, `CommonCut, `ErrorMargins, `AbsorbPolynomial, `FromLeft, `TailProducts, `FirstDifference, `SeriesStability, `TailRenewal, `StationaryWindows, `BlockMarginal, `SmallParameters, `ExponentChoice, `ConditionalRenewal, `MemoryWeights, `ScalarRoot, `TailCovariance, `TailForcing, `TerminalComparison, `RootDisk, `RootConstruction, `SeriesFromWindows, `TerminalRate, `ParameterSlack, `NormalizedRenewal, `ExponentialFamily, `ValidWindows, `OrdinaryIncrements, `IncrementMemory, `ExponentialObservation, `RenewalTheorem]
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
    (`FlagRecovery.Pressure.Scan.at_cut,
     [`FlagRecovery.Pressure.Scan.boundary, `FlagRecovery.Pressure.Scan.commute, `FlagRecovery.Pressure.Scan.left_mul, `FlagRecovery.Pressure.Scan.right_mul, `FlagRecovery.Pressure.Scan.inverse, `FlagRecovery.Pressure.Scan.from_right, `FlagRecovery.Pressure.Scan.step_sum, `FlagRecovery.Pressure.Scan.resume_spill], [`FlagRecovery.Pressure.Scan.from_left, `FlagRecovery.Pressure.Scan.product_sum]),
    (`FlagRecovery.Pressure.Scan.active_sum,
     [`FlagRecovery.Pressure.Scan.inactive_sum, `FlagRecovery.Pressure.Scan.segment_sum, `FlagRecovery.Pressure.Scan.held_sum, `FlagRecovery.Pressure.Scan.segment_push, `FlagRecovery.Pressure.Scan.push_sum], [`FlagRecovery.Pressure.Scan.active_rule]),
    (`FlagRecovery.Pressure.Scan.active_rule,
     [`FlagRecovery.Pressure.Scan.full_marks, `FlagRecovery.Pressure.Scan.within, `FlagRecovery.Pressure.Scan.total_marks, `FlagRecovery.Pressure.Scan.window_marked], [`FlagRecovery.Pressure.Scan.product_sum]),
    (`FlagRecovery.Pressure.Sample.product_independent,
     [`FlagRecovery.Pressure.Sample.exchange_involutive, `FlagRecovery.Pressure.Sample.exchange_weight, `FlagRecovery.Pressure.Sample.pair_identity], [`FlagRecovery.Pressure.Sample.cond_l1]),
    (`FlagRecovery.Pressure.Scan.leaf_mean,
     [`FlagRecovery.Pressure.Scan.paid, `FlagRecovery.Pressure.Windows.select, `FlagRecovery.Pressure.Sample.selected_product, `FlagRecovery.Pressure.Sample.independent_prod, `FlagRecovery.Pressure.Scan.factor_mean, `FlagRecovery.Pressure.Scan.factor_sup, `FlagRecovery.Pressure.Scan.fits], [`FlagRecovery.Pressure.Scan.active_sum]),
    (`FlagRecovery.Pressure.Scan.active_piece,
     [`FlagRecovery.Pressure.Scan.active_sum, `FlagRecovery.Pressure.Scan.active_rule, `FlagRecovery.Pressure.Scan.leaf_mean, `FlagRecovery.Pressure.Scan.Rates.marked_price_sum, `FlagRecovery.Pressure.Scan.Rates.positive_choices, `FlagRecovery.Pressure.Scan.Rates.first_bounds], [`FlagRecovery.Pressure.Scan.tail_mean]),
    (`FlagRecovery.Pressure.Scan.tail_mean,
     [`FlagRecovery.Pressure.Scan.product_sum, `FlagRecovery.Pressure.Scan.leaf_mean, `FlagRecovery.Pressure.Scan.Rates.tail_price, `FlagRecovery.Pressure.Scan.Rates.price_sum], [`FlagRecovery.Pressure.Scan.active_piece]),
    (`FlagRecovery.Pressure.Scan.retained_test,
     [`FlagRecovery.Pressure.Sample.string_expansion, `FlagRecovery.Pressure.Sample.mask_eq, `FlagRecovery.Pressure.Sample.string_price, `FlagRecovery.Pressure.Sample.string_test, `FlagRecovery.Pressure.Scan.keep_marks, `FlagRecovery.Pressure.Scan.leaf_reads, `FlagRecovery.Pressure.Scan.retained_cost], [`FlagRecovery.Pressure.Scan.tail_mean]),
    (`FlagRecovery.Pressure.Scan.product_test,
     [`FlagRecovery.Pressure.Scan.retained_test, `FlagRecovery.Pressure.Scan.multiplied_tail, `FlagRecovery.Pressure.Scan.tail_mean], [`FlagRecovery.Pressure.Scan.cut_expansion]),
    (`FlagRecovery.Pressure.Sample.separate,
     [`FlagRecovery.Pressure.Sample.exchange_mean, `FlagRecovery.Pressure.Sample.mean_pair, `FlagRecovery.Pressure.Sample.exchange_weight], [`FlagRecovery.Pressure.Scan.terminal_comparison]),
    (`FlagRecovery.Pressure.Scan.cond_distance,
     [`FlagRecovery.Pressure.Scan.cut_expansion, `FlagRecovery.Pressure.Scan.at_cut, `FlagRecovery.Pressure.Scan.replace_bound, `FlagRecovery.Pressure.Scan.short_bound, `FlagRecovery.Pressure.Scan.long_bound, `FlagRecovery.Pressure.Sample.separate, `FlagRecovery.Pressure.Scan.piece_inside, `FlagRecovery.Pressure.Scan.product_inside, `FlagRecovery.Pressure.Scan.lead_mean, `FlagRecovery.Pressure.Scan.across_sup], [`FlagRecovery.Pressure.Scan.terminal_comparison]),
    (`FlagRecovery.Pressure.Scan.conditional_renewal,
     [`FlagRecovery.Pressure.Scan.adjacent, `FlagRecovery.Pressure.Scan.observed_distance, `FlagRecovery.Pressure.Scan.cond_distance, `FlagRecovery.Pressure.Scan.obs_test, `FlagRecovery.Pressure.Scan.product_test, `FlagRecovery.Pressure.Scan.exponential_error, `FlagRecovery.Pressure.Scan.build_margins, `FlagRecovery.Pressure.Scan.absorb, `FlagRecovery.Pressure.Sample.cond_l1], [`FlagRecovery.Pressure.Scan.terminal_comparison, `FlagRecovery.Pressure.Series.normalize]),
    (`FlagRecovery.Pressure.Series.normalize,
     [`FlagRecovery.Pressure.Series.exists_z, `FlagRecovery.Pressure.Series.into_disk, `FlagRecovery.Pressure.Series.lip, `FlagRecovery.Pressure.Series.convergence, `FlagRecovery.Pressure.Series.geometric_derivative, `FlagRecovery.Pressure.Series.disk_power], [`FlagRecovery.Pressure.Scan.at_cut]),
    (`FlagRecovery.Pressure.Scan.terminal_comparison,
     [`FlagRecovery.Pressure.Scan.terminal_change, `FlagRecovery.Pressure.Series.compare, `FlagRecovery.Pressure.Series.change_bound, `FlagRecovery.Pressure.Series.contract, `FlagRecovery.Pressure.Series.difference, `FlagRecovery.Pressure.Series.cumulative, `FlagRecovery.Pressure.Scan.cov_scaled, `FlagRecovery.Pressure.Scan.cov_zero, `FlagRecovery.Pressure.Scan.force_identity, `FlagRecovery.Pressure.Scan.from_left, `FlagRecovery.Pressure.Scan.reindex_mean], [`FlagRecovery.Pressure.Scan.at_cut, `FlagRecovery.Pressure.Scan.conditional_renewal]),
    (`FlagRecovery.Pressure.Scan.prepare,
     [`FlagRecovery.Pressure.Scan.normalization, `FlagRecovery.Pressure.Scan.window_cluster, `FlagRecovery.Pressure.Scan.room_disk, `FlagRecovery.Pressure.Series.normalize, `FlagRecovery.Pressure.Series.root_small, `FlagRecovery.Pressure.Series.scalar_tail], [`FlagRecovery.Pressure.Scan.conditional_renewal]),
    (`FlagRecovery.Pressure.Scan.normalized_renewal,
     [`FlagRecovery.Pressure.Scan.normalized_coeff, `FlagRecovery.Pressure.Scan.shift_piece, `FlagRecovery.Pressure.Scan.terminal_rate, `FlagRecovery.Pressure.Scan.terminal_comparison, `FlagRecovery.Pressure.Scan.conditional_renewal], [`FlagRecovery.Pressure.Scan.prepare]),
    (`FlagRecovery.Pressure.Scan.increment_family,
     [`FlagRecovery.Pressure.Scan.block_memory, `FlagRecovery.Pressure.Scan.inputs_change, `FlagRecovery.Pressure.Scan.window_mean, `FlagRecovery.Pressure.Scan.prefix_mean, `FlagRecovery.Pressure.Scan.reindex_mean, `FlagRecovery.Pressure.Scan.ordinary_same, `FlagRecovery.Pressure.Scan.read_mean, `FlagRecovery.Pressure.Scan.agree_piece], [`FlagRecovery.Pressure.Series.normalize]),
    (`FlagRecovery.Pressure.Scan.exponential_observation,
     [`FlagRecovery.Pressure.Scan.prepare, `FlagRecovery.Pressure.Scan.normalized_renewal, `FlagRecovery.Pressure.Scan.exponentiate, `FlagRecovery.Pressure.Scan.increment_family, `FlagRecovery.Pressure.Scan.complexChange, `FlagRecovery.Pressure.Scan.rates_small, `FlagRecovery.Pressure.Scan.parameters], []),
    (`FlagRecovery.Pressure.Scan.renewal,
     [`FlagRecovery.Pressure.Scan.choose_room, `FlagRecovery.Pressure.Scan.radius_pos, `FlagRecovery.Pressure.Scan.exponential_observation, `FlagRecovery.Pressure.Scan.active_piece, `FlagRecovery.Pressure.Scan.tail_mean, `FlagRecovery.Pressure.Scan.at_cut, `FlagRecovery.Pressure.Scan.shift_piece, `FlagRecovery.Pressure.Scan.absorb, `FlagRecovery.Pressure.Scan.terminal_comparison, `FlagRecovery.Pressure.Series.exists_z, `FlagRecovery.Pressure.Series.root_small, `FlagRecovery.Pressure.Scan.ordinary_same, `FlagRecovery.Pressure.Sample.string_expansion, `FlagRecovery.Pressure.Sample.exchange_weight, `FlagRecovery.Pressure.Sample.product_independent, `FlagRecovery.Pressure.Sample.separate, `FlagRecovery.Pressure.Windows.select], [])]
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

#check FlagRecovery.Pressure.Scan.at_cut
#print axioms FlagRecovery.Pressure.Scan.at_cut
#check FlagRecovery.Pressure.Scan.active_sum
#print axioms FlagRecovery.Pressure.Scan.active_sum
#check FlagRecovery.Pressure.Scan.active_rule
#print axioms FlagRecovery.Pressure.Scan.active_rule
#check FlagRecovery.Pressure.Sample.product_independent
#print axioms FlagRecovery.Pressure.Sample.product_independent
#check FlagRecovery.Pressure.Scan.leaf_mean
#print axioms FlagRecovery.Pressure.Scan.leaf_mean
#check FlagRecovery.Pressure.Scan.active_piece
#print axioms FlagRecovery.Pressure.Scan.active_piece
#check FlagRecovery.Pressure.Scan.tail_mean
#print axioms FlagRecovery.Pressure.Scan.tail_mean
#check FlagRecovery.Pressure.Scan.retained_test
#print axioms FlagRecovery.Pressure.Scan.retained_test
#check FlagRecovery.Pressure.Scan.product_test
#print axioms FlagRecovery.Pressure.Scan.product_test
#check FlagRecovery.Pressure.Sample.separate
#print axioms FlagRecovery.Pressure.Sample.separate
#check FlagRecovery.Pressure.Scan.cond_distance
#print axioms FlagRecovery.Pressure.Scan.cond_distance
#check FlagRecovery.Pressure.Scan.conditional_renewal
#print axioms FlagRecovery.Pressure.Scan.conditional_renewal
#check FlagRecovery.Pressure.Series.normalize
#print axioms FlagRecovery.Pressure.Series.normalize
#check FlagRecovery.Pressure.Scan.terminal_comparison
#print axioms FlagRecovery.Pressure.Scan.terminal_comparison
#check FlagRecovery.Pressure.Scan.prepare
#print axioms FlagRecovery.Pressure.Scan.prepare
#check FlagRecovery.Pressure.Scan.normalized_renewal
#print axioms FlagRecovery.Pressure.Scan.normalized_renewal
#check FlagRecovery.Pressure.Scan.increment_family
#print axioms FlagRecovery.Pressure.Scan.increment_family
#check FlagRecovery.Pressure.Scan.exponential_observation
#print axioms FlagRecovery.Pressure.Scan.exponential_observation
#check FlagRecovery.Pressure.Scan.renewal
#print axioms FlagRecovery.Pressure.Scan.renewal
#print FlagRecovery.Pressure.Sample.Law
#print FlagRecovery.Pressure.Sample.l1
#print FlagRecovery.Pressure.Sample.mask
#print FlagRecovery.Pressure.Sample.Tests
#print FlagRecovery.Pressure.Sample.cond
#print FlagRecovery.Pressure.Sample.gap
#print FlagRecovery.Pressure.Scan.Rule
#print FlagRecovery.Pressure.Scan.Rates
#print FlagRecovery.Pressure.Scan.Rates.price
#print FlagRecovery.Pressure.Scan.Rates.total
#print FlagRecovery.Pressure.Scan.Rates.speed
#print FlagRecovery.Pressure.Scan.WindowLaw
#print FlagRecovery.Pressure.Series.Disk
#print FlagRecovery.Pressure.Series.slack
#print FlagRecovery.Pressure.Series.Root
#print FlagRecovery.Pressure.Scan.Normalization
#print FlagRecovery.Pressure.Scan.Shift
#print FlagRecovery.Pressure.Scan.Memory
#print FlagRecovery.Pressure.Scan.Increments
#print FlagRecovery.Pressure.Scan.Family
#print FlagRecovery.Pressure.Scan.EndsAt
#print FlagRecovery.Pressure.Scan.observed
#print FlagRecovery.Pressure.Scan.Room
#print FlagRecovery.Pressure.Scan.budget
#print FlagRecovery.Pressure.Scan.radius
#print FlagRecovery.Pressure.Scan.constant
#print FlagRecovery.Pressure.Scan.Comparison
#print FlagRecovery.Pressure.Scan.cycle
#print FlagRecovery.Pressure.Scan.arrange
#print FlagRecovery.Pressure.Scan.sampleSize
#print FlagRecovery.Pressure.Scan.meanPiece
#print FlagRecovery.Pressure.Scan.inputs
#print FlagRecovery.Pressure.Scan.grab
#print FlagRecovery.Pressure.Scan.retained
#print FlagRecovery.Pressure.Scan.tailError
#print FlagRecovery.Pressure.Scan.obsError
#print FlagRecovery.Pressure.Scan.projectionError
#print FlagRecovery.Pressure.Scan.oneError
#print FlagRecovery.Pressure.Scan.fullError
#print FlagRecovery.Pressure.Scan.amp
#print FlagRecovery.Pressure.Series.normalized
