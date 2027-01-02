import Lean.Util.CollectAxioms
import JBField
import JBSeries
import JBWindows
import JBCut
import JBObstruction

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `JBField,
    `JBSeries,
    `JBWindows,
    `JBCut,
    `JBObstruction
  ]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      modules := modules + 1
      let mut count := 0
      for n in data.constNames do
        let some info := env.checked.get.find? n | throwError "missing {n}"
        if info.isUnsafe then throwError "unsafe {n}"
        match info with
        | .axiomInfo _ => throwError "local axiom {n}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect n).run env).run state
        state := st
      proofs := proofs + count
      logInfo m!"AUDIT {mod} {count} proof constants"
  unless modules == targets.length do throwError "module count {modules}/{targets.length}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"PASS {modules} modules / {proofs} proof constants / {state.axioms}"

#check JetBases.Sites.ltOne
#check JetBases.Sites.anti
#check JetBases.Sites.zero
#check JetBases.trunc_at_order
#check JetBases.BoundedAt.point
#check JetBases.trunc_succ_zero
#check JetBases.origin_forced
#check JetBases.envelope_X_pow
#check JetBases.Envelope.adjoin
#check JetBases.Envelope.rootPower
#check JetBases.Envelope.term
#check JetBases.taylor_sum
#check JetBases.taylor_tail
#check JetBases.poly_bound
#check JetBases.poly_whitney
#check JetBases.earlier_succ
#check JetBases.envelope_probe
#check JetBases.zero_coeff_probe
#check JetBases.vanishing_translate
#check JetBases.vanishing_site
#check JetBases.lower_prod
#check JetBases.lower_gap
#check JetBases.lower_earlier
#check JetBases.probe_peak
#check JetBases.drop_whitney
#check JetBases.drop_equal
#check JetBases.drop_small
#check JetBases.Controlled.maps
#check JetBases.jet_difference
#check JetBases.force_at_probe
#check JetBases.no_finite_input
#check JetBases.no_value_lift_exp

#print axioms JetBases.Sites.ltOne
#print axioms JetBases.Sites.anti
#print axioms JetBases.Sites.zero
#print axioms JetBases.trunc_at_order
#print axioms JetBases.BoundedAt.point
#print axioms JetBases.trunc_succ_zero
#print axioms JetBases.origin_forced
#print axioms JetBases.envelope_X_pow
#print axioms JetBases.Envelope.adjoin
#print axioms JetBases.Envelope.rootPower
#print axioms JetBases.Envelope.term
#print axioms JetBases.taylor_sum
#print axioms JetBases.taylor_tail
#print axioms JetBases.poly_bound
#print axioms JetBases.poly_whitney
#print axioms JetBases.earlier_succ
#print axioms JetBases.envelope_probe
#print axioms JetBases.zero_coeff_probe
#print axioms JetBases.vanishing_translate
#print axioms JetBases.vanishing_site
#print axioms JetBases.lower_prod
#print axioms JetBases.lower_gap
#print axioms JetBases.lower_earlier
#print axioms JetBases.probe_peak
#print axioms JetBases.drop_whitney
#print axioms JetBases.drop_equal
#print axioms JetBases.drop_small
#print axioms JetBases.Controlled.maps
#print axioms JetBases.jet_difference
#print axioms JetBases.force_at_probe
#print axioms JetBases.no_finite_input
#print axioms JetBases.no_value_lift_exp
