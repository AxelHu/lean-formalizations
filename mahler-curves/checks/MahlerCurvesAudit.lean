import MahlerCurves
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check all included modules of the family. Only
compiler-generated recursion helpers of total definitions may be partial. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MahlerCurves).isPrefixOf mod then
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
  unless m == 34 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"


#print axioms MahlerCurves.orthogonal_pivot
#print axioms MahlerCurves.pivot_error_span
#print axioms MahlerCurves.gram_det
#print axioms MahlerCurves.sqVol_eq
#print axioms MahlerCurves.sqVol_nonneg
#print axioms MahlerCurves.sqVol_pos
#print axioms MahlerCurves.sqVol_reindex
#print axioms MahlerCurves.sqVol_fin
#print axioms MahlerCurves.pivot_min
#print axioms MahlerCurves.sqVol_contract
#print axioms MahlerCurves.sqVol_change
#print axioms MahlerCurves.integral_change
#print axioms MahlerCurves.sqVol_orthogonal
#print axioms MahlerCurves.sqVol_one
#print axioms MahlerCurves.discrete_down
#print axioms MahlerCurves.hull_rank
#print axioms MahlerCurves.rank_le
#print axioms MahlerCurves.rows_mem
#print axioms MahlerCurves.rows_span
#print axioms MahlerCurves.real_rows_span
#print axioms MahlerCurves.rows_independent
#print axioms MahlerCurves.basis_vol
#print axioms MahlerCurves.disc_eq
#print axioms MahlerCurves.disc_pos
#print axioms MahlerCurves.disc_frame
#print axioms MahlerCurves.IntPairing.down
#print axioms MahlerCurves.pos_int_one
#print axioms MahlerCurves.discrete_of_norm
#print axioms MahlerCurves.IntPairing.discrete
#print axioms MahlerCurves.IntPairing.integer
#print axioms MahlerCurves.IntPairing.disc_nat
#print axioms MahlerCurves.IntPairing.one_le
#print axioms MahlerCurves.disc_bot
#print axioms MahlerCurves.independent_of_sqVol
#print axioms MahlerCurves.out_zero
#print axioms MahlerCurves.out_bound
#print axioms MahlerCurves.out_sub
#print axioms MahlerCurves.out_orth
#print axioms MahlerCurves.out_self
#print axioms MahlerCurves.out_killed
#print axioms MahlerCurves.out_mem
#print axioms MahlerCurves.extend_disc
#print axioms MahlerCurves.low_mem
#print axioms MahlerCurves.high_mem
#print axioms MahlerCurves.low_le
#print axioms MahlerCurves.basis_split
#print axioms MahlerCurves.disc_contract
#print axioms MahlerCurves.IntPairing.by_rank
#print axioms MahlerCurves.IntPairing.optimum
#print axioms MahlerCurves.Optimal.upper
#print axioms MahlerCurves.Optimal.residual
#print axioms MahlerCurves.Optimal.stable
#print axioms MahlerCurves.Optimal.inside
#print axioms MahlerCurves.Optimal.transport
#print axioms MahlerCurves.integral_form
#print axioms MahlerCurves.pair_int
#print axioms MahlerCurves.pair_square
#print axioms MahlerCurves.fst_norm
#print axioms MahlerCurves.snd_norm
#print axioms MahlerCurves.column_rank
#print axioms MahlerCurves.plane_rank
#print axioms MahlerCurves.col_formula
#print axioms MahlerCurves.col_high
#print axioms MahlerCurves.col_degree
#print axioms MahlerCurves.col_injective
#print axioms MahlerCurves.col_integer
#print axioms MahlerCurves.AB_zero
#print axioms MahlerCurves.kernel_mem
#print axioms MahlerCurves.kernel_integral
#print axioms MahlerCurves.mahler_sq_le_coeff
#print axioms MahlerCurves.mahler_sq_le_range
#print axioms MahlerCurves.monic_multiple_lower
#print axioms MahlerCurves.realPoly_mul
#print axioms MahlerCurves.real_leading
#print axioms MahlerCurves.measure_one
#print axioms MahlerCurves.col_energy
#print axioms MahlerCurves.Common.factor
#print axioms MahlerCurves.Common.residual
#print axioms MahlerCurves.Common.span_dvd
#print axioms MahlerCurves.entry_apply
#print axioms MahlerCurves.top_index
#print axioms MahlerCurves.TopIndex.lower
#print axioms MahlerCurves.entry_discrete
#print axioms MahlerCurves.TopIndex.rank
#print axioms MahlerCurves.TopIndex.step
#print axioms MahlerCurves.Common.column
#print axioms MahlerCurves.Common.first_axis
#print axioms MahlerCurves.Common.pair_split
#print axioms MahlerCurves.translate_high
#print axioms MahlerCurves.translate_eq
#print axioms MahlerCurves.translate_integral
#print axioms MahlerCurves.translate_norm
#print axioms MahlerCurves.shift_first
#print axioms MahlerCurves.shift_second
#print axioms MahlerCurves.shift_norm
#print axioms MahlerCurves.shift_mem
#print axioms MahlerCurves.coeffRow_zero
#print axioms MahlerCurves.col_times
#print axioms MahlerCurves.first_times
#print axioms MahlerCurves.second_times
#print axioms MahlerCurves.independent_translates
#print axioms MahlerCurves.translate_rank
#print axioms MahlerCurves.rank_impossible
#print axioms MahlerCurves.Common.rigid
#print axioms MahlerCurves.Common.regular_row
#print axioms MahlerCurves.code_integral
#print axioms MahlerCurves.code_injective
#print axioms MahlerCurves.readAt_eq
#print axioms MahlerCurves.readAt_sum
#print axioms MahlerCurves.read_of_reading
#print axioms MahlerCurves.cross
#print axioms MahlerCurves.vanishes
#print axioms MahlerCurves.graph_eq
#print axioms MahlerCurves.minor_closed
#print axioms MahlerCurves.denominator
#print axioms MahlerCurves.Retained.weaken
#print axioms MahlerCurves.mixed_minor
#print axioms MahlerCurves.select_regular
#print axioms MahlerCurves.select
#print axioms MahlerCurves.group_sum
#print axioms MahlerCurves.Law.le_mass
#print axioms MahlerCurves.Law.mass_le
#print axioms MahlerCurves.Law.entropy_nonneg
#print axioms MahlerCurves.Law.entropy_mono
#print axioms MahlerCurves.log_cost
#print axioms MahlerCurves.Law.change
#print axioms MahlerCurves.weight_pos
#print axioms MahlerCurves.price_pos
#print axioms MahlerCurves.mass_join
#print axioms MahlerCurves.Law.per_cell
#print axioms MahlerCurves.Law.decoder
#print axioms MahlerCurves.tilt_pos
#print axioms MahlerCurves.tilt_ratio
#print axioms MahlerCurves.disp_mem
#print axioms MahlerCurves.in_disps
#print axioms MahlerCurves.price_le
#print axioms MahlerCurves.Laplace.disp_bound
#print axioms MahlerCurves.Laplace.comparison
#print axioms MahlerCurves.mg_diff
#print axioms MahlerCurves.quadratic_upper
#print axioms MahlerCurves.Law.hoeffding
#print axioms MahlerCurves.row_bound
#print axioms MahlerCurves.prod_law
#print axioms MahlerCurves.centre_formula
#print axioms MahlerCurves.laplace_words
#print axioms MahlerCurves.out_pair
#print axioms MahlerCurves.Laplace.project
#print axioms MahlerCurves.disps_sub
#print axioms MahlerCurves.Lift.gap_nn
#print axioms MahlerCurves.Lift.finite
#print axioms MahlerCurves.eval_integer
#print axioms MahlerCurves.dvd_integer
#print axioms MahlerCurves.primitive_spec
#print axioms MahlerCurves.common_transcendental
#print axioms MahlerCurves.exists_larger
#print axioms MahlerCurves.mass_sum
#print axioms MahlerCurves.entropy_pull
#print axioms MahlerCurves.mass_both
#print axioms MahlerCurves.both_law
#print axioms MahlerCurves.entropy_both
#print axioms MahlerCurves.iid_law
#print axioms MahlerCurves.append_read
#print axioms MahlerCurves.append_obs
#print axioms MahlerCurves.append_iid
#print axioms MahlerCurves.rate_subadditive
#print axioms MahlerCurves.rate_tendsto
#print axioms MahlerCurves.point_H
#print axioms MahlerCurves.base_pos
#print axioms MahlerCurves.cost_continuous
#print axioms MahlerCurves.cost_limit
#print axioms MahlerCurves.LatticeInput.ceiling
#print axioms MahlerCurves.end_bound
#print axioms MahlerCurves.Lift.comparison
#print axioms MahlerCurves.Lift.records
#print axioms MahlerCurves.join_const
#print axioms MahlerCurves.mass_id
#print axioms MahlerCurves.Lift.product
#print axioms MahlerCurves.Lift.word_bound
#print axioms MahlerCurves.Lift.rate_bound
#print axioms MahlerCurves.single_curve
#print axioms MahlerCurves.small_cost
#print axioms MahlerCurves.general_threshold
#print axioms MahlerCurves.uniform_law
#print axioms MahlerCurves.question_1_5
#print axioms MahlerCurves.initial_collapse
#print axioms MahlerCurves.code_diameter
#print axioms MahlerCurves.Lift.initial
#print axioms MahlerCurves.Lift.initial_entropy
#print axioms MahlerCurves.exact_transcendental
