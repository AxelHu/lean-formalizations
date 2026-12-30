import Ellipsoid
import Envelope
import Window
import Fractional
import PairEnergy
import PrefixEnergy
import BetweenMoments
import LayerBound
import LayerAssembly
import ConditionalScore
import ProposalBound
import MomentTail
import CellMoments
import TwoSymbols
import BandWeights
import BandPairs
import BandIntegral
import BandReduction
import Posterior
import PosteriorUpper
import PosteriorLower
import PrefixMoments
import ResponseMoment
import BandExpansion
import BandLocalization
import BandPhase
import BandTotal
import DriftWindow
import TiltedMaximum
import Moving
import Likelihood
import Adjacent
import Surrogate
import ProxyBound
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
  let targets : List Name := [`Ellipsoid, `Envelope, `Window, `Fractional, `PairEnergy, `PrefixEnergy, `BetweenMoments, `LayerBound, `LayerAssembly, `ConditionalScore, `ProposalBound, `MomentTail, `CellMoments, `TwoSymbols, `BandWeights, `BandPairs, `BandIntegral, `BandReduction, `Posterior, `PosteriorUpper, `PosteriorLower, `PrefixMoments, `ResponseMoment, `BandExpansion, `BandLocalization, `BandPhase, `BandTotal, `DriftWindow, `TiltedMaximum, `Moving, `Likelihood, `Adjacent, `Surrogate, `ProxyBound]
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
    (`FlagRecovery.Records.Ball.Window.discrete,
     [`FlagRecovery.Records.Ball.Window.pay, `FlagRecovery.Records.Ball.Window.exact_cost, `FlagRecovery.Records.Ball.on_window, `FlagRecovery.Records.Ball.left, `FlagRecovery.Records.Ball.right, `FlagRecovery.Records.Ball.clock_step, `FlagRecovery.Records.Ball.envelope, `FlagRecovery.Records.Ball.log_total_le, `FlagRecovery.Records.Ball.log_total_ge, `FlagRecovery.Records.Ball.absorb], [`FlagRecovery.Records.Ball.fractional_bound]),
    (`FlagRecovery.Records.Ball.Crossing.discrete,
     [`FlagRecovery.Records.Ball.Crossing.pay, `FlagRecovery.Records.Ball.Crossing.at_crossing, `FlagRecovery.Records.Ball.fractional_bound, `FlagRecovery.Records.Ball.no_gain, `FlagRecovery.Records.Ball.left, `FlagRecovery.Records.Ball.envelope, `FlagRecovery.Records.Ball.absorb], [`FlagRecovery.Records.Ball.Window.pay]),
    (`FlagRecovery.Records.Response.Levels.moment_increment,
     [`FlagRecovery.Records.Response.Levels.grouped, `FlagRecovery.Records.Response.Levels.layer, `FlagRecovery.Records.Response.Levels.group_energy, `FlagRecovery.Records.Response.energy_upper, `FlagRecovery.Records.Response.energy, `FlagRecovery.Records.Response.expand, `FlagRecovery.Records.Response.mix_one, `FlagRecovery.Records.Response.interpolate, `FlagRecovery.Records.Response.split_power, `FlagRecovery.Records.Response.Levels.weighted_row, `FlagRecovery.Records.Response.Levels.moment_tree, `FlagRecovery.Records.Response.assemble, `FlagRecovery.Records.Response.Levels.level_moment, `FlagRecovery.Records.Response.Levels.parent_pos, `FlagRecovery.Records.Response.Levels.powers], []),
    (`FlagRecovery.Records.Predict.cell_moment,
     [`FlagRecovery.Records.Predict.finite_scale_log, `FlagRecovery.Records.Predict.finite_scale_moment, `FlagRecovery.Records.Predict.split_moment, `FlagRecovery.Records.Predict.cell_tail, `FlagRecovery.Records.Predict.prediction, `FlagRecovery.Records.Predict.sample_bound, `FlagRecovery.Records.Predict.stake_mean, `FlagRecovery.Records.Predict.one_step], []),
    (`FlagRecovery.Records.Example.dimension_gap,
     [`FlagRecovery.Records.Example.log_comparisons], []),
    (`FlagRecovery.Records.Band.moving_band,
     [`FlagRecovery.Records.Band.row, `FlagRecovery.Records.Band.charge_le, `FlagRecovery.Records.Band.near_charge, `FlagRecovery.Records.Band.sum_charges, `FlagRecovery.Records.Band.pair_sum, `FlagRecovery.Records.Band.pointwise, `FlagRecovery.Records.Band.integral_pair], []),
    (`FlagRecovery.Records.Posterior.upper,
     [`FlagRecovery.Records.Posterior.cancel, `FlagRecovery.Records.Posterior.table, `FlagRecovery.Records.Posterior.one_loss], []),
    (`FlagRecovery.Records.Band.total,
     [`FlagRecovery.Records.Band.expansion, `FlagRecovery.Records.Band.parts, `FlagRecovery.Records.Band.freeze, `FlagRecovery.Records.Band.cross_bound, `FlagRecovery.Records.Band.localize, `FlagRecovery.Records.Band.cost_eq, `FlagRecovery.Records.Band.moving_band, `FlagRecovery.Records.Band.integral_pair, `FlagRecovery.Records.Band.phaseDiff], []),
    (`FlagRecovery.Records.Tilt.transition,
     [`FlagRecovery.Records.Tilt.stable, `FlagRecovery.Records.Tilt.upper, `FlagRecovery.Records.Ball.Window.drift, `FlagRecovery.Records.Ball.Window.pay, `FlagRecovery.Records.Ball.drift_cost, `FlagRecovery.Records.Ball.Osc.relax, `FlagRecovery.Records.Ball.absorb, `FlagRecovery.Records.Ball.log_total_ge, `FlagRecovery.Records.Ball.log_total_le], [`FlagRecovery.Records.Ball.Window.discrete]),
    (`FlagRecovery.Records.Tilt.to_endpoint,
     [`FlagRecovery.Records.Tilt.either_endpoint, `FlagRecovery.Records.Tilt.concentration, `FlagRecovery.Records.Ball.Window.drift, `FlagRecovery.Records.Ball.drift_cost], [`FlagRecovery.Records.Tilt.transition]),
    (`FlagRecovery.Records.Fibre.transfer,
     [`FlagRecovery.Records.Fibre.adjacent_product, `FlagRecovery.Records.Fibre.bad_set, `FlagRecovery.Records.Fibre.sandwich, `FlagRecovery.Records.Fibre.proxy, `FlagRecovery.Records.Fibre.raw_bounds, `FlagRecovery.Records.Fibre.ratio_logs, `FlagRecovery.Records.Fibre.adjacent, `FlagRecovery.Records.Fibre.event_bound, `FlagRecovery.Records.Fibre.positive_kernel, `FlagRecovery.Records.Fibre.path_bound], [])]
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

#check FlagRecovery.Records.Ball.Window.discrete
#print axioms FlagRecovery.Records.Ball.Window.discrete
#check FlagRecovery.Records.Ball.Crossing.discrete
#print axioms FlagRecovery.Records.Ball.Crossing.discrete
#check FlagRecovery.Records.Response.Levels.moment_increment
#print axioms FlagRecovery.Records.Response.Levels.moment_increment
#check FlagRecovery.Records.Predict.cell_moment
#print axioms FlagRecovery.Records.Predict.cell_moment
#check FlagRecovery.Records.Example.dimension_gap
#print axioms FlagRecovery.Records.Example.dimension_gap
#check FlagRecovery.Records.Band.moving_band
#print axioms FlagRecovery.Records.Band.moving_band
#check FlagRecovery.Records.Posterior.upper
#print axioms FlagRecovery.Records.Posterior.upper
#check FlagRecovery.Records.Band.total
#print axioms FlagRecovery.Records.Band.total
#check FlagRecovery.Records.Tilt.transition
#print axioms FlagRecovery.Records.Tilt.transition
#check FlagRecovery.Records.Tilt.to_endpoint
#print axioms FlagRecovery.Records.Tilt.to_endpoint
#check FlagRecovery.Records.Fibre.transfer
#print axioms FlagRecovery.Records.Fibre.transfer
#check FlagRecovery.Records.Posterior.lower
#print axioms FlagRecovery.Records.Posterior.lower
#check FlagRecovery.Records.Posterior.thin_cells
#print axioms FlagRecovery.Records.Posterior.thin_cells
#check FlagRecovery.Records.Response.Levels.decay_cost
#print axioms FlagRecovery.Records.Response.Levels.decay_cost
#check FlagRecovery.Records.Example.energy_ratio
#print axioms FlagRecovery.Records.Example.energy_ratio
#print FlagRecovery.Records.Ball.clock
#print FlagRecovery.Records.Ball.least
#print FlagRecovery.Records.Ball.cost
#print FlagRecovery.Records.Ball.total
#print FlagRecovery.Records.Ball.Pays
#print FlagRecovery.Records.Ball.Window
#print FlagRecovery.Records.Ball.Osc
#print FlagRecovery.Records.Ball.Crossing
#print FlagRecovery.Records.Ball.drifted
#print FlagRecovery.Records.Tilt.top
#print FlagRecovery.Records.Tilt.Match
#print FlagRecovery.Records.Tilt.partition
#print FlagRecovery.Records.Response.mix
#print FlagRecovery.Records.Response.product
#print FlagRecovery.Records.Response.Levels
#print FlagRecovery.Records.Response.Levels.group
#print FlagRecovery.Records.Response.Levels.weight
#print FlagRecovery.Records.Response.Levels.worst
#print FlagRecovery.Records.Response.Levels.kernel
#print FlagRecovery.Records.Response.Levels.parent
#print FlagRecovery.Records.Response.Levels.volumeMoment
#print FlagRecovery.Records.Predict.Calibrated
#print FlagRecovery.Records.Predict.stake
#print FlagRecovery.Records.Predict.step
#print FlagRecovery.Records.Band.weight
#print FlagRecovery.Records.Band.term
#print FlagRecovery.Records.Band.pair
#print FlagRecovery.Records.Band.parts
#print FlagRecovery.Records.Band.cost
#print FlagRecovery.Records.Band.displaced
#print FlagRecovery.Records.Band.phaseDiff
#print FlagRecovery.Records.Example.entropy
#print FlagRecovery.Records.Example.cMin
#print FlagRecovery.Records.Example.cMax
#print FlagRecovery.Records.Fibre.mass
#print FlagRecovery.Records.Fibre.atom
#print FlagRecovery.Records.Fibre.prodWeight
#print FlagRecovery.Records.Fibre.Tail
#print FlagRecovery.Records.Fibre.Compares
