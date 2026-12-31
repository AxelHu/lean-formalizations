import GeometricInput
import ChannelEstimates
import Likelihood
import RayleighMoments
import InformationFraction
import ProjectionLoss
import PrefixDecoding
import EntropyCurve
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
  let targets : List Name := [`GeometricInput, `ChannelEstimates, `Likelihood, `RayleighMoments, `InformationFraction, `ProjectionLoss, `PrefixDecoding, `EntropyCurve]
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
    (`CriticalReadout.Channel.directional_limit,
     [`CriticalReadout.Channel.variance_loss, `CriticalReadout.Channel.information_limit, `CriticalReadout.Channel.estimate, `CriticalReadout.Law.local_estimate, `CriticalReadout.Law.spread_eq, `CriticalReadout.Channel.fisher_score, `CriticalReadout.Law.posterior_score, `CriticalReadout.remaining_formula, `CriticalReadout.OrthogonalNoise.residual, `CriticalReadout.Rayleigh.centered_second, `CriticalReadout.Rayleigh.mean, `CriticalReadout.Rayleigh.second], [`CriticalReadout.strict_letter, `CriticalReadout.word_information]),
    (`CriticalReadout.word_information,
     [`CriticalReadout.Channel.fisher_score, `CriticalReadout.ratio_deriv, `CriticalReadout.ratio_zero, `CriticalReadout.Law.tilt_step], [`CriticalReadout.Rayleigh.mean]),
    (`CriticalReadout.strict_letter,
     [`CriticalReadout.Lift.varies, `CriticalReadout.strong_scale, `CriticalReadout.rank_scale, `CriticalReadout.product_scale, `CriticalReadout.Lift.bounded, `FlagRecovery.Barrier.Irreducible.no_annulus, `CriticalReadout.gram], [`CriticalReadout.Channel.variance_loss]),
    (`CriticalReadout.strict_retained,
     [`CriticalReadout.retained], [`CriticalReadout.strict_letter]),
    (`CriticalReadout.Channel.prefix_limit,
     [`CriticalReadout.Channel.decoding_limit, `CriticalReadout.Channel.decoding_bounds, `CriticalReadout.Channel.gap_control, `CriticalReadout.Law.miss_control, `CriticalReadout.Law.guess_upper, `CriticalReadout.Law.guess_lower, `CriticalReadout.GapRule.close, `CriticalReadout.Envelope.decodes, `CriticalReadout.Envelope.unlikely], [`CriticalReadout.strict_letter, `CriticalReadout.Channel.information_limit]),
    (`CriticalReadout.Envelope.prefix_cost,
     [`CriticalReadout.Envelope.log_bounds], [`CriticalReadout.Envelope.decodes]),
    (`CriticalReadout.Shape.classical_formula,
     [`CriticalReadout.Shape.quotient], [`CriticalReadout.Shape.average_deriv]),
    (`CriticalReadout.Shape.curvature,
     [`CriticalReadout.Shape.value_deriv, `CriticalReadout.Shape.slope_deriv, `CriticalReadout.Shape.local_deriv, `CriticalReadout.Shape.average_deriv, `CriticalReadout.Shape.density_deriv], [`CriticalReadout.Shape.classical_formula]),
    (`CriticalReadout.Shape.first,
     [`CriticalReadout.Shape.value_deriv, `CriticalReadout.Shape.slope_zero], [`CriticalReadout.Shape.curvature])]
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

#check CriticalReadout.Channel.directional_limit
#check CriticalReadout.word_information
#check CriticalReadout.strict_letter
#check CriticalReadout.strict_retained
#check CriticalReadout.Channel.prefix_limit
#check CriticalReadout.Envelope.prefix_cost
#check CriticalReadout.Shape.classical_formula
#check CriticalReadout.Shape.curvature
#check CriticalReadout.Shape.first
#check CriticalReadout.retained_tangent
#check CriticalReadout.retained_normal
#check CriticalReadout.OrthogonalNoise.residual
#check CriticalReadout.Rayleigh.second
#check CriticalReadout.Rayleigh.mean
#check CriticalReadout.Lift.varies
#check CriticalReadout.Channel.estimate
#check CriticalReadout.Channel.decoding_bounds
#print CriticalReadout.Rayleigh
#print CriticalReadout.OrthogonalNoise
#print CriticalReadout.Channel.drift
#print CriticalReadout.Channel.twins
#print CriticalReadout.Channel.draw
#print CriticalReadout.Channel.fisher
#print CriticalReadout.Channel.info
#print CriticalReadout.remaining
#print CriticalReadout.retained
#print CriticalReadout.Lift
#print CriticalReadout.Law.avg
#print CriticalReadout.Envelope
#print CriticalReadout.GapRule
#print CriticalReadout.Channel.optimal
#print CriticalReadout.Shape.value
#print CriticalReadout.Shape.density
#print CriticalReadout.Shape.phi
#print axioms CriticalReadout.Channel.directional_limit
