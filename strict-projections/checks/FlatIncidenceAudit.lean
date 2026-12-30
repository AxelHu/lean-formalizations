import FlatIncidence
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the whole namespace. Only
compiler-generated recursion helpers of total definitions may be partial. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FlatIncidence).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        if ci.isPartial then
          let .str parent "_unsafe_rec" := name | throwError "partial {name}"
          let some (.defnInfo body) := env.checked.get.find? parent |
            throwError "no definition for {name}"
          unless body.safety == .safe do throwError "non-total {parent}"
          logInfo m!"compiler auxiliary: {name}"
        else
          for dep in ci.getUsedConstantsAsSet do
            if let .str _ "_unsafe_rec" := dep then
              throwError "{name} uses compiler auxiliary {dep}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      count := count+n
      proof := proof+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 11 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms FlatIncidence.Bin.charge
#print axioms FlatIncidence.Bin.selected_mass
#print axioms FlatIncidence.Bin.tangent
#print axioms FlatIncidence.Bin.chance_pos
#print axioms FlatIncidence.Bin.chance_cost
#print axioms FlatIncidence.Bin.conditional
#print axioms FlatIncidence.Variation.marginal
#print axioms FlatIncidence.Variation.kernel_change
#print axioms FlatIncidence.Variation.stability
#print axioms FlatIncidence.Variation.refine_two
#print axioms FlatIncidence.Bin.sampled_pos
#print axioms FlatIncidence.Bin.as_sum
#print axioms FlatIncidence.Bin.pair_mass
#print axioms FlatIncidence.Bin.pair_chain
#print axioms FlatIncidence.Bin.coarsen
#print axioms FlatIncidence.Bin.list_cost
#print axioms FlatIncidence.Bin.motion_cost
#print axioms FlatIncidence.Bin.motion_mass
#print axioms FlatIncidence.Bin.mass_le
#print axioms FlatIncidence.Schubert.score_eq
#print axioms FlatIncidence.Schubert.strict_iff
#print axioms FlatIncidence.Schubert.closed_iff
#print axioms FlatIncidence.Schubert.monotone
#print axioms FlatIncidence.Schubert.strict_optimum
#print axioms FlatIncidence.Schubert.closed_optimum
#print axioms FlatIncidence.Schubert.stratum
#print axioms FlatIncidence.Schubert.map_inf
#print axioms FlatIncidence.Schubert.shrink
#print axioms FlatIncidence.Schubert.nested
#print axioms FlatIncidence.Schubert.incidence
#print axioms FlatIncidence.Schubert.list_cover
#print axioms FlatIncidence.RankProfile.largest
#print axioms FlatIncidence.RankProfile.smallest
#print axioms FlatIncidence.RankProfile.rank_bound
#print axioms FlatIncidence.RankProfile.witness
#print axioms FlatIncidence.Readings.scalar_gain
#print axioms FlatIncidence.Readings.scalar_upper
#print axioms FlatIncidence.Readings.gain_if_active
#print axioms FlatIncidence.Readings.add_active
#print axioms FlatIncidence.Readings.general_position
#print axioms FlatIncidence.Marker.width
#print axioms FlatIncidence.Marker.available
#print axioms FlatIncidence.Marker.first_gap
