import FiniteArrangement
import OrbitAvoidance
import AffineLevels
import BarrierKernel
import BarrierPotential
import BarrierExponential
import CorrectedWalk
import BlockVariance
import StartingHeight
import Occupation
import SurvivalPotential
import SurvivalEstimate
import PrefixCover
import MutualCover
import SingularTransport
import LetterWalk
import LetterImages
import AffineSingular
import IndependentLetter
import CodedStationary
import CodedSeries
import AffineSeries
import Annulus
import PoissonSeries
import CouplingDecay
import CouplingLimit
import VarianceClock
import ProjectiveLift
import MomentCorrections
import CouplingPoisson
import CriticalRate
import MinimumSequence
import ZeroOrbit
import RankOneLimit
import NoAnnulus
import GeometricVariance
import Hinge
import HingeDrift
import HingeCap
import GreenBand
import ProjectedFamily
import ProjectedSingular
import ProjectionDecay
import ProjectedSeries
import MomentContinuity
import IrreducibleProjection
import PositiveSpread
import ProjectionCriterion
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
  let targets : List Name := [`FiniteArrangement, `OrbitAvoidance, `AffineLevels, `BarrierKernel, `BarrierPotential, `BarrierExponential, `CorrectedWalk, `BlockVariance, `StartingHeight, `Occupation, `SurvivalPotential, `SurvivalEstimate, `PrefixCover, `MutualCover, `SingularTransport, `LetterWalk, `LetterImages, `AffineSingular, `IndependentLetter, `CodedStationary, `CodedSeries, `AffineSeries, `Annulus, `PoissonSeries, `CouplingDecay, `CouplingLimit, `VarianceClock, `ProjectiveLift, `MomentCorrections, `CouplingPoisson, `CriticalRate, `MinimumSequence, `ZeroOrbit, `RankOneLimit, `NoAnnulus, `GeometricVariance, `Hinge, `HingeDrift, `HingeCap, `GreenBand, `ProjectedFamily, `ProjectedSingular, `ProjectionDecay, `ProjectedSeries, `MomentContinuity, `IrreducibleProjection, `PositiveSpread, `ProjectionCriterion]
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
    (`FlagRecovery.Barrier.Walk.survival,
     [`FlagRecovery.Barrier.Walk.block_drift, `FlagRecovery.Barrier.Walk.survival_potential, `FlagRecovery.Barrier.Walk.start_cap, `FlagRecovery.Barrier.Chain.live_potential, `FlagRecovery.Barrier.Chain.pot_diff, `FlagRecovery.Barrier.gain_jump], [`FlagRecovery.Barrier.Walk.green_band, `FlagRecovery.Barrier.Walk.occupation]),
    (`FlagRecovery.Barrier.Walk.visit_interval,
     [`FlagRecovery.Barrier.Walk.occupation, `FlagRecovery.Barrier.Walk.corrected_bound, `FlagRecovery.Barrier.Walk.block_drift, `FlagRecovery.Barrier.Chain.killed_bound], [`FlagRecovery.Barrier.Walk.survival]),
    (`FlagRecovery.Barrier.Walk.green_band,
     [`FlagRecovery.Barrier.Walk.green_drift, `FlagRecovery.Barrier.Walk.green_cap, `FlagRecovery.Barrier.Walk.green_budget, `FlagRecovery.Barrier.Walk.green_gain, `FlagRecovery.Barrier.Chain.killed_bound, `FlagRecovery.Barrier.Chain.pot_diff, `FlagRecovery.Barrier.hinge_tangent], [`FlagRecovery.Barrier.Walk.survival, `FlagRecovery.Barrier.Walk.occupation]),
    (`FlagRecovery.Barrier.Images.singular,
     [`FlagRecovery.Barrier.Images.volume, `FlagRecovery.Barrier.Images.loss, `FlagRecovery.Barrier.Images.compact, `FlagRecovery.Barrier.walk_survives_rarely, `FlagRecovery.Barrier.Walk.survival, `FlagRecovery.Barrier.singular_of_covers, `FlagRecovery.Barrier.common_part], [`FlagRecovery.Barrier.Row.singular]),
    (`FlagRecovery.Barrier.Row.singular_affine,
     [`FlagRecovery.Barrier.Row.walk, `FlagRecovery.Barrier.Row.variance, `FlagRecovery.Barrier.Row.spread_pos, `FlagRecovery.Barrier.Row.system, `FlagRecovery.Barrier.Row.tight, `FlagRecovery.Barrier.Images.singular, `FlagRecovery.Barrier.Row.affine_volume], [`FlagRecovery.Barrier.Address.series_stationary, `FlagRecovery.Barrier.Projection.images]),
    (`FlagRecovery.Barrier.Address.series_stationary,
     [`FlagRecovery.Barrier.Address.coding_rule, `FlagRecovery.Barrier.Address.series_limit, `FlagRecovery.Barrier.Address.measurable_coded, `FlagRecovery.Barrier.Address.iid_prepend, `FlagRecovery.Barrier.Address.invariant], [`FlagRecovery.Barrier.Images.singular]),
    (`FlagRecovery.Barrier.Address.singular_series,
     [`FlagRecovery.Barrier.Address.series_stationary, `FlagRecovery.Barrier.Address.sum_weights, `FlagRecovery.Barrier.Address.iid_prepend, `FlagRecovery.Barrier.Row.singular_affine, `FlagRecovery.Barrier.Images.singular, `FlagRecovery.Barrier.Walk.survival], [`FlagRecovery.Barrier.Chain.positive_irreducible]),
    (`FlagRecovery.Barrier.Chain.lift_variance,
     [`FlagRecovery.Barrier.Walk.variance_block, `FlagRecovery.Barrier.Walk.variance_clock, `FlagRecovery.Barrier.Chain.jump_eq], [`FlagRecovery.Barrier.Chain.positive_spread]),
    (`FlagRecovery.Barrier.Projection.singular,
     [`FlagRecovery.Barrier.Projection.images, `FlagRecovery.Barrier.Projection.tight, `FlagRecovery.Barrier.Projection.push, `FlagRecovery.Barrier.Row.affine_volume, `FlagRecovery.Barrier.Chain.lift_variance, `FlagRecovery.Barrier.Chain.lift_walk, `FlagRecovery.Barrier.Images.singular], [`FlagRecovery.Barrier.Address.series_stationary]),
    (`FlagRecovery.Barrier.Projection.singular_coding,
     [`FlagRecovery.Barrier.Address.series_stationary, `FlagRecovery.Barrier.Chain.second_clock, `FlagRecovery.Barrier.Chain.corrected_bound, `FlagRecovery.Barrier.Chain.mean_zero, `FlagRecovery.Barrier.Chain.Decays.bound, `FlagRecovery.Barrier.Chain.Decays.equation, `FlagRecovery.Barrier.Projection.singular], [`FlagRecovery.Barrier.Chain.positive_spread, `FlagRecovery.Barrier.Chain.positive_irreducible]),
    (`FlagRecovery.Barrier.Chain.Coupling.critical,
     [`FlagRecovery.Barrier.Chain.Coupling.limit, `FlagRecovery.Barrier.Chain.Coupling.oscillation, `FlagRecovery.Barrier.Chain.Coupling.lip_drift, `FlagRecovery.Barrier.Chain.mean_lift], [`FlagRecovery.Barrier.Chain.Coupling.second_lip]),
    (`FlagRecovery.Barrier.Chain.Coupling.second_lip,
     [`FlagRecovery.Barrier.Chain.Coupling.poisson_lip, `FlagRecovery.Barrier.Chain.step_compare, `FlagRecovery.Barrier.Chain.square_osc, `FlagRecovery.Barrier.Chain.Coupling.oscillation], []),
    (`FlagRecovery.Barrier.Projection.singular_by_moments,
     [`FlagRecovery.Barrier.Projection.singular_coding, `FlagRecovery.Barrier.Chain.Coupling.critical, `FlagRecovery.Barrier.Chain.Coupling.second_lip, `FlagRecovery.Barrier.Chain.positive_spread, `FlagRecovery.Barrier.Chain.super_variance, `FlagRecovery.Barrier.Chain.time_le_self], [`FlagRecovery.Barrier.Chain.positive_irreducible]),
    (`FlagRecovery.Barrier.Irreducible.Strong.escape,
     [`FlagRecovery.Barrier.Irreducible.decompose, `FlagRecovery.Barrier.Irreducible.maps_hull], []),
    (`FlagRecovery.Barrier.Irreducible.no_annulus,
     [`FlagRecovery.Barrier.Irreducible.Strong.escape, `FlagRecovery.Barrier.Irreducible.Strong.direction, `FlagRecovery.Barrier.Irreducible.Strong.no_levels, `FlagRecovery.Barrier.Irreducible.actual_limit, `FlagRecovery.Barrier.Irreducible.Annulus.unit, `FlagRecovery.Barrier.Irreducible.Strong.avoid_kernel], []),
    (`FlagRecovery.Barrier.Chain.positive_irreducible,
     [`FlagRecovery.Barrier.Chain.minimum_sequence, `FlagRecovery.Barrier.Chain.edge_gap, `FlagRecovery.Barrier.Chain.edge_tendsto, `FlagRecovery.Barrier.Irreducible.annulus_of_minimizers, `FlagRecovery.Barrier.Irreducible.no_annulus], [`FlagRecovery.Barrier.Chain.Coupling.limit, `FlagRecovery.Barrier.Chain.positive_spread]),
    (`FlagRecovery.Barrier.Projection.singular_irreducible,
     [`FlagRecovery.Barrier.Projection.singular_coding, `FlagRecovery.Barrier.Chain.Coupling.critical, `FlagRecovery.Barrier.Chain.Coupling.second_lip, `FlagRecovery.Barrier.Chain.positive_irreducible, `FlagRecovery.Barrier.Irreducible.no_annulus, `FlagRecovery.Barrier.Chain.lift_variance, `FlagRecovery.Barrier.Projection.images, `FlagRecovery.Barrier.Row.affine_volume, `FlagRecovery.Barrier.Address.series_stationary, `FlagRecovery.Barrier.Walk.survival, `FlagRecovery.Barrier.Images.singular], [`FlagRecovery.Barrier.Chain.positive_spread, `FlagRecovery.Barrier.Projection.singular_by_moments])]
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

#check FlagRecovery.Barrier.Walk.survival
#print axioms FlagRecovery.Barrier.Walk.survival
#check FlagRecovery.Barrier.Walk.visit_interval
#print axioms FlagRecovery.Barrier.Walk.visit_interval
#check FlagRecovery.Barrier.Walk.green_band
#print axioms FlagRecovery.Barrier.Walk.green_band
#check FlagRecovery.Barrier.Images.singular
#print axioms FlagRecovery.Barrier.Images.singular
#check FlagRecovery.Barrier.Row.singular_affine
#print axioms FlagRecovery.Barrier.Row.singular_affine
#check FlagRecovery.Barrier.Address.series_stationary
#print axioms FlagRecovery.Barrier.Address.series_stationary
#check FlagRecovery.Barrier.Address.singular_series
#print axioms FlagRecovery.Barrier.Address.singular_series
#check FlagRecovery.Barrier.Chain.lift_variance
#print axioms FlagRecovery.Barrier.Chain.lift_variance
#check FlagRecovery.Barrier.Projection.singular
#print axioms FlagRecovery.Barrier.Projection.singular
#check FlagRecovery.Barrier.Projection.singular_coding
#print axioms FlagRecovery.Barrier.Projection.singular_coding
#check FlagRecovery.Barrier.Chain.Coupling.critical
#print axioms FlagRecovery.Barrier.Chain.Coupling.critical
#check FlagRecovery.Barrier.Chain.Coupling.second_lip
#print axioms FlagRecovery.Barrier.Chain.Coupling.second_lip
#check FlagRecovery.Barrier.Projection.singular_by_moments
#print axioms FlagRecovery.Barrier.Projection.singular_by_moments
#check FlagRecovery.Barrier.Irreducible.Strong.escape
#print axioms FlagRecovery.Barrier.Irreducible.Strong.escape
#check FlagRecovery.Barrier.Irreducible.no_annulus
#print axioms FlagRecovery.Barrier.Irreducible.no_annulus
#check FlagRecovery.Barrier.Chain.positive_irreducible
#print axioms FlagRecovery.Barrier.Chain.positive_irreducible
#check FlagRecovery.Barrier.Projection.singular_irreducible
#print axioms FlagRecovery.Barrier.Projection.singular_irreducible
#print FlagRecovery.Barrier.Chain
#print FlagRecovery.Barrier.Chain.live
#print FlagRecovery.Barrier.Chain.killed
#print FlagRecovery.Barrier.Chain.atTime
#print FlagRecovery.Barrier.Walk
#print FlagRecovery.Barrier.Walk.price
#print FlagRecovery.Barrier.Walk.margin
#print FlagRecovery.Barrier.Walk.budget
#print FlagRecovery.Barrier.Walk.band
#print FlagRecovery.Barrier.Images
#print FlagRecovery.Barrier.Chain.lift
#print FlagRecovery.Barrier.Address.iid
#print FlagRecovery.Barrier.Address.coded
#print FlagRecovery.Barrier.Chain.Coupling
#print FlagRecovery.Barrier.Chain.Decays
#print FlagRecovery.Barrier.Chain.driftRate
#print FlagRecovery.Barrier.Chain.rawSecond
#print FlagRecovery.Barrier.Chain.second
#print FlagRecovery.Barrier.Irreducible.Strong
#print FlagRecovery.Barrier.Irreducible.RankOneLimit
#print FlagRecovery.Barrier.Projection.directions
