import CommonInput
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
    if (`CommonInput).isPrefixOf mod then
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
  unless m == 12 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms CommonInput.Cover.schedule
#print axioms CommonInput.Cover.label_bound
#print axioms CommonInput.Cover.harmonic_pos
#print axioms CommonInput.Cover.harmonic_log
#print axioms CommonInput.Cover.index_cost
#print axioms CommonInput.Cover.log_index
#print axioms CommonInput.Cover.greedy_partition
#print axioms CommonInput.Visible.proj_self
#print axioms CommonInput.Visible.proj_zero_iff
#print axioms CommonInput.Visible.off_equal_iff
#print axioms CommonInput.Visible.restrict_kernel
#print axioms CommonInput.Visible.orthogonal_image
#print axioms CommonInput.Visible.read_on_span
#print axioms CommonInput.Visible.proj_move
#print axioms CommonInput.Visible.erase_twice
#print axioms CommonInput.Visible.frame_left
#print axioms CommonInput.Visible.frame_on_range
#print axioms CommonInput.Visible.frame_project
#print axioms CommonInput.Visible.terminal_kernel
#print axioms CommonInput.Visible.push_agreement
#print axioms CommonInput.Visible.descend_linear
#print axioms CommonInput.Visible.descend_affine
#print axioms CommonInput.Rigid.conserved
#print axioms CommonInput.Rigid.test_of_close
#print axioms CommonInput.Rigid.second_difference
#print axioms CommonInput.Rigid.small_row
#print axioms CommonInput.Rigid.lost_part
#print axioms CommonInput.Rigid.gap
#print axioms CommonInput.Rigid.same_space
#print axioms CommonInput.Rigid.stack
#print axioms CommonInput.Rigid.separated_limit
#print axioms CommonInput.Rigid.eventual_kernel
#print axioms CommonInput.Information.regroup
#print axioms CommonInput.Information.fiber_tail
#print axioms CommonInput.Information.coarse_high
#print axioms CommonInput.Information.coarse_low
