import Lean.Util.CollectAxioms
import PDLayer
import PDFill
import PDGreedy
import PDGroups
import PDFrostman
import PDVitali
import PDSmall
import PDIndices
import PDReplica
import PDThird
import PDPowerMass
import PDRepeated
import PDWitness
import PDJoint

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `PDLayer,
    `PDFill,
    `PDGreedy,
    `PDGroups,
    `PDFrostman,
    `PDVitali,
    `PDSmall,
    `PDIndices,
    `PDReplica,
    `PDThird,
    `PDPowerMass,
    `PDRepeated,
    `PDWitness,
    `PDJoint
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

#check ProductRates.sum_layers
#check ProductRates.Cost.nonneg
#check ProductRates.Cost.sum_mono
#check ProductRates.Cost.sum_le
#check ProductRates.Cost.paid
#check ProductRates.take_first
#check ProductRates.fill_layers
#check ProductRates.greedy
#check ProductRates.partial_group
#check ProductRates.count_sum
#check ProductRates.group_fill
#check ProductRates.group_sum
#check ProductRates.all_groups
#check ProductRates.not_light
#check ProductRates.enlarge_failure
#check ProductRates.closed_light
#check ProductRates.regular_iUnion
#check ProductRates.measurable_regular
#check ProductRates.dominated_light
#check ProductRates.positive_failure
#check ProductRates.diam_larger
#check ProductRates.heavy_family
#check ProductRates.hausdorff_bad
#check ProductRates.dim_bad
#check ProductRates.dim_positive_inter
#check ProductRates.le_full_of_regular
#check ProductRates.le_positive_of_regular
#check ProductRates.all_regular_zero
#check ProductRates.regular_positive
#check ProductRates.regular_full
#check ProductRates.copy_event
#check ProductRates.sq_bound
#check ProductRates.three_balls
#check ProductRates.approach
#check ProductRates.full_regular_or_zero
#check ProductRates.positive_regular_or_zero
#check ProductRates.repeat_second
#check ProductRates.third_power
#check ProductRates.copy_many
#check ProductRates.share_mul
#check ProductRates.many_bound
#check ProductRates.repeated_balls
#check ProductRates.repeat_many
#check ProductRates.copy_with_witness
#check ProductRates.witness_mul
#check ProductRates.witness_bound
#check ProductRates.joint_balls
#check ProductRates.joint_repeat

#print axioms ProductRates.sum_layers
#print axioms ProductRates.Cost.nonneg
#print axioms ProductRates.Cost.sum_mono
#print axioms ProductRates.Cost.sum_le
#print axioms ProductRates.Cost.paid
#print axioms ProductRates.take_first
#print axioms ProductRates.fill_layers
#print axioms ProductRates.greedy
#print axioms ProductRates.partial_group
#print axioms ProductRates.count_sum
#print axioms ProductRates.group_fill
#print axioms ProductRates.group_sum
#print axioms ProductRates.all_groups
#print axioms ProductRates.not_light
#print axioms ProductRates.enlarge_failure
#print axioms ProductRates.closed_light
#print axioms ProductRates.regular_iUnion
#print axioms ProductRates.measurable_regular
#print axioms ProductRates.dominated_light
#print axioms ProductRates.positive_failure
#print axioms ProductRates.diam_larger
#print axioms ProductRates.heavy_family
#print axioms ProductRates.hausdorff_bad
#print axioms ProductRates.dim_bad
#print axioms ProductRates.dim_positive_inter
#print axioms ProductRates.le_full_of_regular
#print axioms ProductRates.le_positive_of_regular
#print axioms ProductRates.all_regular_zero
#print axioms ProductRates.regular_positive
#print axioms ProductRates.regular_full
#print axioms ProductRates.copy_event
#print axioms ProductRates.sq_bound
#print axioms ProductRates.three_balls
#print axioms ProductRates.approach
#print axioms ProductRates.full_regular_or_zero
#print axioms ProductRates.positive_regular_or_zero
#print axioms ProductRates.repeat_second
#print axioms ProductRates.third_power
#print axioms ProductRates.copy_many
#print axioms ProductRates.share_mul
#print axioms ProductRates.many_bound
#print axioms ProductRates.repeated_balls
#print axioms ProductRates.repeat_many
#print axioms ProductRates.copy_with_witness
#print axioms ProductRates.witness_mul
#print axioms ProductRates.witness_bound
#print axioms ProductRates.joint_balls
#print axioms ProductRates.joint_repeat
