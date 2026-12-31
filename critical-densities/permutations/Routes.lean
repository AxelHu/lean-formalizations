import GeometricResponse
import RowPerturbation
import WordInteraction
import ResidualVariance
import SliceConstants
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
  let targets : List Name := [`GeometricResponse, `RowPerturbation, `WordInteraction, `ResidualVariance, `SliceConstants]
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
    (`PermutationGap.certified,
     [`PermutationGap.enclosure, `PermutationGap.certified_low, `PermutationGap.certified_high, `PermutationGap.dispersion_range, `PermutationGap.dispersion_finite, `PermutationGap.centre, `PermutationGap.variance_range, `PermutationGap.variance_succ, `PermutationGap.common_response, `PermutationGap.PairBound.response, `PermutationGap.PairBound.push, `PermutationGap.compare_rows, `PermutationGap.Stationary.uniform, `PermutationGap.osc_mean, `PermutationGap.near_mean, `PermutationGap.Stationary.integrate, `PermutationGap.Stationary.average, `PermutationGap.gap_meas, `PermutationGap.gap_response, `PermutationGap.reading_response, `PermutationGap.log_span_cone, `PermutationGap.log_span, `PermutationGap.upper_total, `PermutationGap.lower_total, `PermutationGap.wave_sq, `PermutationGap.second], [`PermutationGap.mixed_interval, `PermutationGap.finite_interval]),
    (`PermutationGap.mixed_interval,
     [`PermutationGap.flip, `PermutationGap.prefix_gap, `PermutationGap.log_gap, `PermutationGap.value1, `PermutationGap.matrix_column, `PermutationGap.value_move, `PermutationGap.row_product, `PermutationGap.propagate_pair, `PermutationGap.PairBound.response, `PermutationGap.starts, `PermutationGap.PairBound.push, `PermutationGap.column_bound], [`PermutationGap.certified, `PermutationGap.lower_total, `PermutationGap.upper_total]),
    (`PermutationGap.empty_response,
     [`PermutationGap.flip, `PermutationGap.log_gap], [`PermutationGap.certified]),
    (`PermutationGap.upper_boundary,
     [`PermutationGap.tail_sum, `PermutationGap.upper_mass, `PermutationGap.first, `PermutationGap.second], [`PermutationGap.certified]),
    (`PermutationGap.scaled_squares,
     [`PermutationGap.upper_total, `PermutationGap.lower_total], [`PermutationGap.dispersion_range]),
    (`PermutationGap.finite_interval,
     [`PermutationGap.factor_range, `PermutationGap.totals], [`PermutationGap.certified])]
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

#check PermutationGap.certified
#check PermutationGap.dispersion_finite
#check PermutationGap.dispersion_range
#check PermutationGap.mixed_interval
#check PermutationGap.empty_response
#check PermutationGap.gap_response
#check PermutationGap.compare_rows
#check PermutationGap.upper_boundary
#check PermutationGap.lower_mass
#check PermutationGap.error_mass
#check PermutationGap.scaled_squares
#check PermutationGap.wave_range
#check PermutationGap.totals
#check PermutationGap.finite_interval
#print PermutationGap.Row
#print PermutationGap.move
#print PermutationGap.Column
#print PermutationGap.stepColumn
#print PermutationGap.gap
#print PermutationGap.reading
#print PermutationGap.ratio
#print PermutationGap.residual
#print PermutationGap.dispersion
#print PermutationGap.Stationary
#print PermutationGap.Test
#print PermutationGap.Responsive
#print PermutationGap.mean
#print PermutationGap.variance
#print PermutationGap.logEntry
#print PermutationGap.matrix
#print PermutationGap.letter
#print PermutationGap.mixed
#print PermutationGap.lower
#print PermutationGap.upper
#print PermutationGap.lscale
#print PermutationGap.uscale
#print PermutationGap.factor
#print axioms PermutationGap.certified
