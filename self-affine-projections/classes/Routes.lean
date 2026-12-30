import GrowthCost
import GrowthPaths
import FiniteCells
import ConditionalWeights
import GrowthBudget
import QuietMass
import LocalTest
import LocalGrowth
import MarkedLevels
import GridCount
import TestConstants
import FineError
import AveragingTest
import ExponentialCounts
import MeasurableGrid
import GridWeights
import GridIntegrals
import GridWitness
import WitnessConversion
import TerminalDepth
import GridBudget
import MeasuredCount
import CellAverage
import AverageBound
import Sampling
import SamplingRate
import RegularTest
import TestIndicators
import RegularCount
import DensityLayers
import PositiveDensity
import LayerIntegral
import InverseMoment
import FrequentTests
import ImageMoment
import ThresholdSplit
import OptimizeSplit
import PowerComparison
import ExceptionalSets
import TwoLaws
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
  let targets : List Name := [`GrowthCost, `GrowthPaths, `FiniteCells, `ConditionalWeights, `GrowthBudget, `QuietMass, `LocalTest, `LocalGrowth, `MarkedLevels, `GridCount, `TestConstants, `FineError, `AveragingTest, `ExponentialCounts, `MeasurableGrid, `GridWeights, `GridIntegrals, `GridWitness, `WitnessConversion, `TerminalDepth, `GridBudget, `MeasuredCount, `CellAverage, `AverageBound, `Sampling, `SamplingRate, `RegularTest, `TestIndicators, `RegularCount, `DensityLayers, `PositiveDensity, `LayerIntegral, `InverseMoment, `FrequentTests, `ImageMoment, `ThresholdSplit, `OptimizeSplit, `PowerComparison, `ExceptionalSets, `TwoLaws]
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
    (`FlagRecovery.Density.Growth.charge,
     [`FlagRecovery.Density.Growth.increment, `FlagRecovery.Density.Growth.tangent, `FlagRecovery.Density.Growth.cost_nonneg, `FlagRecovery.Density.Growth.surplus_nonneg], []),
    (`FlagRecovery.Density.Cells.Law.budget,
     [`FlagRecovery.Density.Cells.Law.path_price, `FlagRecovery.Density.Growth.charge, `FlagRecovery.Density.Growth.telescope, `FlagRecovery.Density.Cells.Law.inverse, `FlagRecovery.Density.Cells.Law.change, `FlagRecovery.Density.Cells.Tree.split], []),
    (`FlagRecovery.Density.Cells.Law.local_growth,
     [`FlagRecovery.Density.Cells.Law.quiet_sum, `FlagRecovery.Density.Cells.Law.terminal, `FlagRecovery.Density.Cells.Law.first_estimate, `FlagRecovery.Density.Cells.Law.fine_estimate, `FlagRecovery.Density.Cells.Law.local_bound, `FlagRecovery.Density.Cells.Law.silent, `FlagRecovery.Density.Growth.no_jump, `FlagRecovery.Density.Growth.later, `FlagRecovery.Density.Cells.Law.local_change, `FlagRecovery.Density.Cells.decomposition], []),
    (`FlagRecovery.Density.Cells.exponential_bound,
     [`FlagRecovery.Density.Cells.tree_estimate, `FlagRecovery.Density.Cells.cover_charge, `FlagRecovery.Density.Cells.Law.paid, `FlagRecovery.Density.Cells.Law.paid_on_cell, `FlagRecovery.Density.Cells.Law.local_growth, `FlagRecovery.Density.Cells.Law.budget, `FlagRecovery.Density.Cells.Approx.test, `FlagRecovery.Density.Cells.Approx.terminal, `FlagRecovery.Density.Cells.difference_bound, `FlagRecovery.Density.Cells.fine_bound, `FlagRecovery.Density.Cells.geom, `FlagRecovery.Density.Cells.envelope, `FlagRecovery.Density.Cells.choose_constants], []),
    (`FlagRecovery.Density.Grid.law,
     [`FlagRecovery.Density.Grid.parent_eq, `FlagRecovery.Density.Grid.total_event, `FlagRecovery.Density.Grid.total_mass, `FlagRecovery.Density.Grid.sub_cover, `FlagRecovery.Density.Grid.disjoint_sub], []),
    (`FlagRecovery.Density.Grid.Witness.convert,
     [`FlagRecovery.Density.Grid.Witness.terminal, `FlagRecovery.Density.Grid.Witness.step, `FlagRecovery.Density.Grid.full_integral, `FlagRecovery.Density.Grid.event_integral, `FlagRecovery.Density.Grid.flat.finite, `FlagRecovery.Density.Cells.fine_bound], [`FlagRecovery.Density.Cells.Approx.test]),
    (`FlagRecovery.Density.Grid.budget,
     [`FlagRecovery.Density.Grid.terminal_room, `FlagRecovery.Density.Grid.sum_marks, `FlagRecovery.Density.Grid.law, `FlagRecovery.Density.Grid.Witness.convert, `FlagRecovery.Density.Cells.Law.paid, `FlagRecovery.Density.Cells.Law.local_growth, `FlagRecovery.Density.Cells.Law.budget], [`FlagRecovery.Density.Cells.tree_estimate]),
    (`FlagRecovery.Density.Grid.measured_bound,
     [`FlagRecovery.Density.Grid.cover_mass, `FlagRecovery.Density.Grid.budget, `FlagRecovery.Density.Grid.Witness.convert, `FlagRecovery.Density.Grid.Witness.step, `FlagRecovery.Density.Grid.Witness.terminal, `FlagRecovery.Density.Grid.law, `FlagRecovery.Density.Grid.event_integral, `FlagRecovery.Density.Grid.terminal_room, `FlagRecovery.Density.Cells.choose_constants, `FlagRecovery.Density.Cells.Law.quiet_sum, `FlagRecovery.Density.Cells.Law.inverse, `FlagRecovery.Density.Growth.tangent, `FlagRecovery.Density.Growth.later], [`FlagRecovery.Density.Cells.exponential_bound, `FlagRecovery.Density.Cells.tree_estimate]),
    (`FlagRecovery.Density.Grid.Regular.witness,
     [`FlagRecovery.Density.Grid.Regular.estimate, `FlagRecovery.Density.Resolution.choose, `FlagRecovery.Density.Grid.sample_estimate, `FlagRecovery.Density.Grid.contract, `FlagRecovery.Density.Grid.error_bound, `FlagRecovery.Density.Grid.split_integral, `FlagRecovery.Density.Grid.project_integral, `FlagRecovery.Density.Grid.project_unit, `FlagRecovery.Density.Grid.flat.integrable], []),
    (`FlagRecovery.Density.Grid.regular_count,
     [`FlagRecovery.Density.Grid.measured_bound, `FlagRecovery.Density.Grid.indicators, `FlagRecovery.Density.Grid.eligible_on, `FlagRecovery.Density.Grid.Regular.witness, `FlagRecovery.Density.Grid.project_integral, `FlagRecovery.Density.Grid.sample_estimate, `FlagRecovery.Density.Grid.contract, `FlagRecovery.Density.Grid.budget, `FlagRecovery.Density.Growth.tangent], [`FlagRecovery.Density.Cells.tree_estimate]),
    (`FlagRecovery.Density.Layers.inverse_moment,
     [`FlagRecovery.Density.Layers.parts, `FlagRecovery.Density.Layers.ae_parts, `FlagRecovery.Density.Layers.separate, `FlagRecovery.Density.Layers.ordered, `FlagRecovery.Density.Layers.shell_norm, `FlagRecovery.Density.Layers.positive, `FlagRecovery.Density.Layers.local_integral, `FlagRecovery.Density.Layers.local_integrable, `FlagRecovery.Density.Layers.volume], []),
    (`FlagRecovery.Density.Grid.image_moment,
     [`FlagRecovery.Density.Grid.many_tests, `FlagRecovery.Density.Grid.exp_marks, `FlagRecovery.Density.Grid.regular_count, `FlagRecovery.Density.Grid.Regular.witness, `FlagRecovery.Density.Grid.Witness.terminal, `FlagRecovery.Density.Growth.charge, `FlagRecovery.Density.Layers.inverse_moment, `FlagRecovery.Density.Layers.positive, `FlagRecovery.Density.Layers.ordered], [`FlagRecovery.Density.Cells.tree_estimate]),
    (`FlagRecovery.Density.Comparison.power,
     [`FlagRecovery.Density.Comparison.optimize, `FlagRecovery.Density.Comparison.small_values, `FlagRecovery.Density.Comparison.large_values], []),
    (`FlagRecovery.Density.Grid.two_laws,
     [`FlagRecovery.Density.Comparison.power, `FlagRecovery.Density.Comparison.optimize, `FlagRecovery.Density.Comparison.small_values, `FlagRecovery.Density.Comparison.large_values, `FlagRecovery.Density.Grid.transfer_tail, `FlagRecovery.Density.Grid.many_tests, `FlagRecovery.Density.Grid.regular_count, `FlagRecovery.Density.Grid.indicators, `FlagRecovery.Density.Grid.Regular.estimate, `FlagRecovery.Density.Grid.contract, `FlagRecovery.Density.Grid.budget, `FlagRecovery.Density.Grid.measured_bound, `FlagRecovery.Density.Growth.tangent, `FlagRecovery.Density.Layers.inverse_moment, `FlagRecovery.Density.Layers.positive], [`FlagRecovery.Density.Grid.image_moment, `FlagRecovery.Density.Cells.tree_estimate])]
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

#check FlagRecovery.Density.Growth.charge
#print axioms FlagRecovery.Density.Growth.charge
#check FlagRecovery.Density.Cells.Law.budget
#print axioms FlagRecovery.Density.Cells.Law.budget
#check FlagRecovery.Density.Cells.Law.local_growth
#print axioms FlagRecovery.Density.Cells.Law.local_growth
#check FlagRecovery.Density.Cells.exponential_bound
#print axioms FlagRecovery.Density.Cells.exponential_bound
#check FlagRecovery.Density.Grid.law
#print axioms FlagRecovery.Density.Grid.law
#check FlagRecovery.Density.Grid.Witness.convert
#print axioms FlagRecovery.Density.Grid.Witness.convert
#check FlagRecovery.Density.Grid.budget
#print axioms FlagRecovery.Density.Grid.budget
#check FlagRecovery.Density.Grid.measured_bound
#print axioms FlagRecovery.Density.Grid.measured_bound
#check FlagRecovery.Density.Grid.Regular.witness
#print axioms FlagRecovery.Density.Grid.Regular.witness
#check FlagRecovery.Density.Grid.regular_count
#print axioms FlagRecovery.Density.Grid.regular_count
#check FlagRecovery.Density.Layers.inverse_moment
#print axioms FlagRecovery.Density.Layers.inverse_moment
#check FlagRecovery.Density.Grid.image_moment
#print axioms FlagRecovery.Density.Grid.image_moment
#check FlagRecovery.Density.Comparison.power
#print axioms FlagRecovery.Density.Comparison.power
#check FlagRecovery.Density.Grid.two_laws
#print axioms FlagRecovery.Density.Grid.two_laws
#check FlagRecovery.Density.Cells.Law.pos
#print axioms FlagRecovery.Density.Cells.Law.pos
#check FlagRecovery.Density.Cells.Law.unit
#print axioms FlagRecovery.Density.Cells.Law.unit
#check FlagRecovery.Density.Grid.total_root_event
#print axioms FlagRecovery.Density.Grid.total_root_event
#print FlagRecovery.Density.Growth.cost
#print FlagRecovery.Density.Growth.rate
#print FlagRecovery.Density.Growth.slope
#print FlagRecovery.Density.Growth.surplus
#print FlagRecovery.Density.Growth.payment
#print FlagRecovery.Density.Cells.Tree
#print FlagRecovery.Density.Cells.Tree.At
#print FlagRecovery.Density.Cells.Law
#print FlagRecovery.Density.Cells.quiet
#print FlagRecovery.Density.Cells.variation
#print FlagRecovery.Density.Cells.Test
#print FlagRecovery.Density.Cells.Choice
#print FlagRecovery.Density.Cells.Approx
#print FlagRecovery.Density.Grid
#print FlagRecovery.Density.Grid.Valid
#print FlagRecovery.Density.Grid.Witness
#print FlagRecovery.Density.Grid.Marking
#print FlagRecovery.Density.Grid.sub
#print FlagRecovery.Density.Grid.parent
#print FlagRecovery.Density.Grid.pick
#print FlagRecovery.Density.Grid.flat
#print FlagRecovery.Density.Grid.tree
#print FlagRecovery.Density.Grid.ratio
#print FlagRecovery.Density.Grid.paymentMark
#print FlagRecovery.Density.Grid.project
#print FlagRecovery.Density.Grid.sample
#print FlagRecovery.Density.Resolution.factor
#print FlagRecovery.Density.Resolution.rate
#print FlagRecovery.Density.Grid.Regular
#print FlagRecovery.Density.Grid.eligible
#print FlagRecovery.Density.Grid.frequent
#print FlagRecovery.Density.Grid.Cover
#print FlagRecovery.Density.Layers.low
#print FlagRecovery.Density.Layers.shell
#print FlagRecovery.Density.Layers.majorant
