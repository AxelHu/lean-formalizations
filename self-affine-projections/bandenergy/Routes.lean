import Interactions
import FlagCoordinate
import RootLikelihood
import Delays
import LabelledCells
import BoundaryInformation
import SourceAbsoluteContinuity
import CommonTarget
import ComparisonOfLaws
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
  let targets : List Name := [`Interactions, `FlagCoordinate, `RootLikelihood, `Delays, `LabelledCells, `BoundaryInformation, `SourceAbsoluteContinuity, `CommonTarget, `ComparisonOfLaws]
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
    (`BandEnergy.coupled_events,
     [`BandEnergy.all_events, `BandEnergy.CoupledTest.compare, `BandEnergy.couple, `BandEnergy.couple_initial, `BandEnergy.Budget.test, `BandEnergy.Reading.stability, `BandEnergy.Reading.upper, `BandEnergy.Reading.dominated, `BandEnergy.clip_test, `BandEnergy.rms, `BandEnergy.Tree.error_control, `BandEnergy.bounded_windows, `BandEnergy.Cut.bridge, `BandEnergy.boundary_estimate, `BandEnergy.loss_kl, `BandEnergy.Tree.deficit, `BandEnergy.charge, `BandEnergy.View.layer_test, `BandEnergy.View.layer_loss], [`BandEnergy.Tree.uniform, `BandEnergy.Tree.projected, `BandEnergy.source_ac]),
    (`BandEnergy.Reading.dominated,
     [`BandEnergy.View.layer_test, `BandEnergy.domination, `BandEnergy.Scheme.step_pos], [`BandEnergy.Tree.uniform, `BandEnergy.Tree.deficit]),
    (`BandEnergy.Tree.error_control,
     [`BandEnergy.Cut.bridge, `BandEnergy.mismatch, `BandEnergy.repair_drop, `BandEnergy.bounded_windows], [`BandEnergy.Reading.dominated]),
    (`BandEnergy.source_ac,
     [`BandEnergy.from_ring, `BandEnergy.Experiment.bound, `BandEnergy.finite_event, `BandEnergy.Tree.source_bound, `BandEnergy.Tree.estimate, `BandEnergy.Tree.projected, `BandEnergy.Tree.uniform, `BandEnergy.Tree.deficit, `BandEnergy.View.layer_loss, `BandEnergy.View.layer_test, `BandEnergy.charge, `BandEnergy.update, `BandEnergy.normalize, `BandEnergy.cost, `BandEnergy.bounded_windows, `BandEnergy.Cut.bridge, `BandEnergy.word_comparison, `BandEnergy.mismatch, `BandEnergy.boundary_estimate, `BandEnergy.repair_bound, `BandEnergy.repair_drop, `BandEnergy.separate, `BandEnergy.loss_kl], [`BandEnergy.Shear.differential, `BandEnergy.multilayer]),
    (`BandEnergy.Tree.deficit,
     [`BandEnergy.total_charge, `BandEnergy.charge, `BandEnergy.Tree.increment, `BandEnergy.View.layer_loss, `BandEnergy.update, `BandEnergy.restore], [`BandEnergy.word_comparison]),
    (`BandEnergy.Tree.uniform,
     [`BandEnergy.View.layer_test, `BandEnergy.domination], [`BandEnergy.repair_bound]),
    (`BandEnergy.Cut.bridge,
     [`BandEnergy.word_comparison, `BandEnergy.boundary_estimate, `BandEnergy.repair_drop, `BandEnergy.mismatch, `BandEnergy.contraction], [`BandEnergy.Tree.deficit]),
    (`BandEnergy.boundary_drop,
     [`BandEnergy.repair_drop, `BandEnergy.separate], [`BandEnergy.repair_bound]),
    (`BandEnergy.multilayer,
     [`BandEnergy.row_bound, `BandEnergy.energy_le, `BandEnergy.balance, `BandEnergy.row_layer, `BandEnergy.layer_scale, `BandEnergy.layer_mono], [`BandEnergy.Shear.difference]),
    (`BandEnergy.Shear.differential,
     [`BandEnergy.Shear.two_points, `BandEnergy.Shear.det_move, `BandEnergy.Shear.difference, `BandEnergy.Shear.cofactor, `BandEnergy.Shear.solve, `BandEnergy.Shear.residual, `BandEnergy.Shear.det_extend], [`BandEnergy.balance, `BandEnergy.source_ac])]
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

#check BandEnergy.source_ac
#check BandEnergy.Experiment.bound
#check BandEnergy.Tree.source_bound
#check BandEnergy.Tree.estimate
#check BandEnergy.Tree.projected
#check BandEnergy.Tree.deficit
#check BandEnergy.Tree.uniform
#check BandEnergy.Tree.event_bound
#check BandEnergy.View.layer_loss
#check BandEnergy.View.layer_test
#check BandEnergy.charge
#check BandEnergy.bounded_windows
#check BandEnergy.Cut.bridge
#check BandEnergy.word_comparison
#check BandEnergy.boundary_estimate
#check BandEnergy.boundary_drop
#check BandEnergy.repair_drop
#check BandEnergy.large_cells
#check BandEnergy.from_ring
#check BandEnergy.balance
#check BandEnergy.energy_le
#check BandEnergy.row_bound
#check BandEnergy.multilayer
#check BandEnergy.profile_exact
#check BandEnergy.profile_equal
#check BandEnergy.profile_le
#check BandEnergy.Shear.difference
#check BandEnergy.Shear.two_points
#check BandEnergy.Shear.differential
#check BandEnergy.Reading.dominated
#check BandEnergy.Reading.stability
#check BandEnergy.Tree.error_control
#check BandEnergy.Budget.test
#check BandEnergy.couple
#check BandEnergy.all_events
#check BandEnergy.coupled_events
#print BandEnergy.View
#print BandEnergy.Tree
#print BandEnergy.Tree.Test
#print BandEnergy.Tree.delay
#print BandEnergy.Cut
#print BandEnergy.Cut.geometry
#print BandEnergy.Experiment
#print BandEnergy.profile
#print BandEnergy.kernel
#print BandEnergy.Shear.move
#print BandEnergy.Shear.extend
#print BandEnergy.Shear.phase
#print BandEnergy.Scheme
#print BandEnergy.Reading
#print BandEnergy.Budget
#print BandEnergy.Budget.cost
#print BandEnergy.CoupledTest
#print axioms BandEnergy.coupled_events
