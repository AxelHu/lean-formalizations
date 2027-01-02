import Lean.Util.CollectAxioms
import FJRegular
import FJChords
import FJDefect
import FJProjection
import FJThrough
import FJImage
import FJStep
import FJTail
import FJDecay
import FJSites
import FJBalance
import FJPulse

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `FJRegular,
    `FJChords,
    `FJDefect,
    `FJProjection,
    `FJThrough,
    `FJImage,
    `FJStep,
    `FJTail,
    `FJDecay,
    `FJSites,
    `FJBalance,
    `FJPulse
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

#check FlatJets.RegularNull.vector
#check FlatJets.RegularNull.jet_order
#check FlatJets.RegularNull.jet
#check FlatJets.Chord.kill
#check FlatJets.HasChords.regular
#check FlatJets.residual_apply
#check FlatJets.residual_zero
#check FlatJets.RegularNull.last
#check FlatJets.RegularNull.next
#check FlatJets.RegularNull.projected_order
#check FlatJets.through_self
#check FlatJets.through_contDiff
#check FlatJets.through_derivative
#check FlatJets.RegularNull.flat
#check FlatJets.RegularNull.carry
#check FlatJets.positive_witness
#check FlatJets.Propagation.Chain.move
#check FlatJets.Propagation.Chain.segment
#check FlatJets.Propagation.Chain.flat_finite
#check FlatJets.Propagation.Chain.flat_tail
#check FlatJets.Propagation.chain_of_derivative_bounds
#check FlatJets.Propagation.decay
#check FlatJets.Sites.fails
#check FlatJets.Sites.near
#check FlatJets.Sites.target_choice
#check FlatJets.Sites.safe_choice
#check FlatJets.Sites.safe_distance
#check FlatJets.Sites.Free.complement
#check FlatJets.Sites.Safe.clear
#check FlatJets.Sites.placement
#check FlatJets.Pulses.bounds
#check FlatJets.Pulses.diameter
#check FlatJets.Pulses.product_cost

#print axioms FlatJets.RegularNull.vector
#print axioms FlatJets.RegularNull.jet_order
#print axioms FlatJets.RegularNull.jet
#print axioms FlatJets.Chord.kill
#print axioms FlatJets.HasChords.regular
#print axioms FlatJets.residual_apply
#print axioms FlatJets.residual_zero
#print axioms FlatJets.RegularNull.last
#print axioms FlatJets.RegularNull.next
#print axioms FlatJets.RegularNull.projected_order
#print axioms FlatJets.through_self
#print axioms FlatJets.through_contDiff
#print axioms FlatJets.through_derivative
#print axioms FlatJets.RegularNull.flat
#print axioms FlatJets.RegularNull.carry
#print axioms FlatJets.positive_witness
#print axioms FlatJets.Propagation.Chain.move
#print axioms FlatJets.Propagation.Chain.segment
#print axioms FlatJets.Propagation.Chain.flat_finite
#print axioms FlatJets.Propagation.Chain.flat_tail
#print axioms FlatJets.Propagation.chain_of_derivative_bounds
#print axioms FlatJets.Propagation.decay
#print axioms FlatJets.Sites.fails
#print axioms FlatJets.Sites.near
#print axioms FlatJets.Sites.target_choice
#print axioms FlatJets.Sites.safe_choice
#print axioms FlatJets.Sites.safe_distance
#print axioms FlatJets.Sites.Free.complement
#print axioms FlatJets.Sites.Safe.clear
#print axioms FlatJets.Sites.placement
#print axioms FlatJets.Pulses.bounds
#print axioms FlatJets.Pulses.diameter
#print axioms FlatJets.Pulses.product_cost
