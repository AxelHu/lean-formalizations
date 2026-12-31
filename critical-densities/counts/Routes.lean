import LogLevels
import EntropyLimit
import Approximation
import LatticeLabels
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
  let targets : List Name := [`LogLevels, `EntropyLimit, `Approximation, `LatticeLabels]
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
    (`Histogram.conditional_limit,
     [`Histogram.exact_shift, `Histogram.columns, `Histogram.one_cell, `Histogram.histogram_limit, `Histogram.build, `Histogram.Refresh.cap, `Histogram.cap_scale, `Histogram.scale_order, `Histogram.entropy_limit, `Histogram.Profile.truncate, `Histogram.Profile.log_error, `Histogram.Profile.accumulated, `Histogram.Profile.drift, `Histogram.one_step, `Histogram.clip_step], [`Histogram.Profile.compare, `Histogram.difference]),
    (`Histogram.Profile.compare,
     [`Histogram.Profile.int_cost, `Histogram.cost_lipschitz, `Histogram.clip_order], [`Histogram.Profile.integrable_log]),
    (`Histogram.Profile.integrable_log,
     [`Histogram.Profile.log_error, `Histogram.Profile.accumulated, `Histogram.Profile.drift, `Histogram.clip_stable], [`Histogram.difference]),
    (`Histogram.difference,
     [], [`Histogram.conditional_limit])]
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

#check Histogram.conditional_limit
#check Histogram.difference
#check Histogram.exact_shift
#check Histogram.histogram_limit
#check Histogram.entropy_limit
#check Histogram.Profile.truncate
#check Histogram.Profile.integrable_log
#check Histogram.Profile.compare
#check Histogram.cost_lipschitz
#print Histogram.Refresh
#print Histogram.Location
#print Histogram.Profile
#print Histogram.rate
#print Histogram.allowance
#print Histogram.ball
#print Histogram.remainder
#print Histogram.clip
#print Histogram.cost
#print Histogram.clipped
#print Histogram.entropy
#print Histogram.reference
#print Histogram.spread
#print Histogram.discrete
#print axioms Histogram.conditional_limit
