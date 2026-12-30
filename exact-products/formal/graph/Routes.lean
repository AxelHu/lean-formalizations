import LocalOrders
import GraphMeasures
import GraphDimension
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
  let targets : List Name := [`LocalOrders, `GraphMeasures, `GraphDimension]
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
    (`DimensionLift.sample,
     [`DimensionLift.graph_addition, `DimensionLift.compare_balls, `DimensionLift.conditional, `DimensionLift.conditional_positive, `DimensionLift.Adds.to_logs, `DimensionLift.on_piece, `DimensionLift.at_denominator, `DimensionLift.common_part, `DimensionLift.addition, `DimensionLift.Above.cancel, `DimensionLift.Below.cancel, `DimensionLift.controls_iff, `DimensionLift.fibre_measurable, `DimensionLift.exact_iff, `DimensionLift.lower_iff, `DimensionLift.upper_iff], []),
    (`DimensionLift.graph_addition,
     [`DimensionLift.addition, `DimensionLift.compare_balls, `DimensionLift.compare_event, `DimensionLift.on_piece, `DimensionLift.common_part, `DimensionLift.at_denominator, `DimensionLift.Adds.change, `DimensionLift.Controls.trans], [`DimensionLift.conditional, `DimensionLift.lower_iff, `DimensionLift.upper_iff]),
    (`DimensionLift.common_part,
     [`DimensionLift.at_denominator], [`DimensionLift.compare_balls]),
    (`DimensionLift.exact_iff,
     [`DimensionLift.lower_iff, `DimensionLift.upper_iff, `DimensionLift.absorb, `DimensionLift.power_test], [`DimensionLift.compare_balls, `DimensionLift.at_denominator])]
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

#check DimensionLift.addition
#check DimensionLift.compare_balls
#check DimensionLift.at_denominator
#check DimensionLift.common_part
#check DimensionLift.graph_addition
#check DimensionLift.conditional
#check DimensionLift.conditional_positive
#check DimensionLift.exact_iff
#check DimensionLift.sample
#check DimensionLift.LogAddition.at_value
#print DimensionLift.small
#print DimensionLift.mass
#print DimensionLift.ratio
#print DimensionLift.LogAddition
#print DimensionLift.Exact
#print DimensionLift.LowerAtLeast
#print DimensionLift.UpperAtMost
#print DimensionLift.Controls
#print axioms DimensionLift.sample
