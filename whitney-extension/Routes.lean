import Lean.Util.CollectAxioms
import WHWeight
import WHClip
import WHCost
import WHMatch
import WHTranslate
import WHTerms
import WHCap
import WHDescendant
import WHComparison
import WHSharp
import WHLeibniz
import WHPropagation
import WHBang
import WHSpike
import WHMonomial
import WHNecessity
import WHKernel
import WHCharges
import WHDyadic
import WHFromAvg
import WHDual
import WHWitness
import WHMajorant
import WHPenalty
import WHEnvelope
import WHRoofAvg
import WHDiagonal
import WHTransfer
import WHSelection
import WHIntegral
import WHGauge
import WHAssociated
import WHScaleChoice
import WHBeurling
import WHCommon
import WHStrict
import WHPositive
import WHSigns
import WHPlateau

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `WHWeight,
    `WHClip,
    `WHCost,
    `WHMatch,
    `WHTranslate,
    `WHTerms,
    `WHCap,
    `WHDescendant,
    `WHComparison,
    `WHSharp,
    `WHLeibniz,
    `WHPropagation,
    `WHBang,
    `WHSpike,
    `WHMonomial,
    `WHNecessity,
    `WHKernel,
    `WHCharges,
    `WHDyadic,
    `WHFromAvg,
    `WHDual,
    `WHWitness,
    `WHMajorant,
    `WHPenalty,
    `WHEnvelope,
    `WHRoofAvg,
    `WHDiagonal,
    `WHTransfer,
    `WHSelection,
    `WHIntegral,
    `WHGauge,
    `WHAssociated,
    `WHScaleChoice,
    `WHBeurling,
    `WHCommon,
    `WHStrict,
    `WHPositive,
    `WHSigns,
    `WHPlateau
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

#check MixedWhitney.least_le
#check MixedWhitney.le_least
#check MixedWhitney.least_spec
#check MixedWhitney.Weight.M_succ
#check MixedWhitney.Weight.M_pos
#check MixedWhitney.Weight.tail_summable
#check MixedWhitney.Weight.R_pos
#check MixedWhitney.Weight.R_decomp
#check MixedWhitney.Weight.R_anti
#check MixedWhitney.Weight.R_limit
#check MixedWhitney.Weight.R_count
#check MixedWhitney.Weight.exists_tail
#check MixedWhitney.Weight.order_lt
#check MixedWhitney.Weight.order_min
#check MixedWhitney.Weight.order_mono
#check MixedWhitney.Weight.order_limit
#check MixedWhitney.Weight.L_le
#check MixedWhitney.Weight.L_le_M
#check MixedWhitney.Weight.L_pos
#check MixedWhitney.Weight.Z_pos
#check MixedWhitney.Weight.Z_le
#check MixedWhitney.Weight.Z_le_one
#check MixedWhitney.Weight.d_pos
#check MixedWhitney.Weight.d_mono
#check MixedWhitney.Weight.d_mono_scale
#check MixedWhitney.Weight.D_pos
#check MixedWhitney.Weight.D_succ
#check MixedWhitney.Weight.D_mono_scale
#check MixedWhitney.Weight.D_mul
#check MixedWhitney.Weight.d_summable
#check MixedWhitney.Weight.length_sum
#check MixedWhitney.Weight.d_lower
#check MixedWhitney.Weight.factorial_le
#check MixedWhitney.Weight.prefix_cost
#check MixedWhitney.Weight.suffix_product
#check MixedWhitney.Weight.fixed_cost
#check MixedWhitney.Weight.cost
#check MixedWhitney.Weight.sandwich
#check MixedWhitney.Weight.eligible
#check MixedWhitney.Weight.each
#check MixedWhitney.Weight.simultaneous
#check MixedWhitney.Weight.matching_term
#check MixedWhitney.mon_nonneg
#check MixedWhitney.translate
#check MixedWhitney.shift_control
#check MixedWhitney.exp_le_four
#check MixedWhitney.eta_small
#check MixedWhitney.geom_cost
#check MixedWhitney.geom_block
#check MixedWhitney.Weight.term_bound
#check MixedWhitney.Weight.peak
#check MixedWhitney.Weight.high_degrees
#check MixedWhitney.Weight.common_bound
#check MixedWhitney.Weight.read_derivative
#check MixedWhitney.Weight.cap_pos
#check MixedWhitney.Weight.cap_shape
#check MixedWhitney.Weight.cap_compare
#check MixedWhitney.Weight.level_pos
#check MixedWhitney.Weight.L_product
#check MixedWhitney.Weight.endpoint_comparison
#check MixedWhitney.Weight.tau_pos
#check MixedWhitney.Weight.desc_pos
#check MixedWhitney.Weight.S_pos
#check MixedWhitney.Weight.tau_rectangle
#check MixedWhitney.Weight.desc_le_min
#check MixedWhitney.Weight.min_le_desc
#check MixedWhitney.Weight.S_le_L
#check MixedWhitney.Weight.L_le_S_exact
#check MixedWhitney.Weight.L_le_S
#check MixedWhitney.Weight.block_incompatible
#check MixedWhitney.Weight.next_tail_obstruction
#check MixedWhitney.Weight.normalize
#check MixedWhitney.Weight.original_comparison
#check MixedWhitney.Weight.sharp_witness
#check MixedWhitney.Weight.sharp_comparison
#check MixedWhitney.Weight.leibniz
#check MixedWhitney.Weight.cancellation
#check MixedWhitney.Weight.error_limit
#check MixedWhitney.Propagation.Chain.move
#check MixedWhitney.Propagation.Chain.segment
#check MixedWhitney.Propagation.Chain.sign_finite
#check MixedWhitney.tower_smooth
#check MixedWhitney.Weight.sum_steps
#check MixedWhitney.Weight.prefix_decay
#check MixedWhitney.Weight.upper_decay
#check MixedWhitney.Weight.decay
#check MixedWhitney.spike_zero
#check MixedWhitney.spike_mono
#check MixedWhitney.spike_tower
#check MixedWhitney.spike_diff
#check MixedWhitney.spike_nonneg
#check MixedWhitney.abs_difference
#check MixedWhitney.Weight.spike_max
#check MixedWhitney.Weight.positive_spike_bound
#check MixedWhitney.Weight.short_tail
#check MixedWhitney.Weight.spike_read
#check MixedWhitney.Weight.prefix_tower_estimate
#check MixedWhitney.Weight.positive_tower_estimate
#check MixedWhitney.Weight.positive_estimate
#check MixedWhitney.lp_nonneg
#check MixedWhitney.lp_small
#check MixedWhitney.lp_large
#check MixedWhitney.beta_small
#check MixedWhitney.beta_large
#check MixedWhitney.lp_beta
#check MixedWhitney.beta_nonneg
#check MixedWhitney.beta_le
#check MixedWhitney.beta_mono
#check MixedWhitney.log_two_sides
#check MixedWhitney.beta_jump
#check MixedWhitney.beta_doubling
#check MixedWhitney.log_monomial
#check MixedWhitney.lp_prefix
#check MixedWhitney.Weight.beta_summable
#check MixedWhitney.Weight.lp_summable
#check MixedWhitney.Weight.omega_nonneg
#check MixedWhitney.Weight.K_nonneg
#check MixedWhitney.Weight.omega_upper
#check MixedWhitney.Weight.omega_le
#check MixedWhitney.Weight.omega_mono
#check MixedWhitney.Weight.omega_bound
#check MixedWhitney.Weight.K_jump
#check MixedWhitney.avg_succ
#check MixedWhitney.telescope_upper
#check MixedWhitney.telescope_lower
#check MixedWhitney.telescope_limit
#check MixedWhitney.Weight.avg_le_K
#check MixedWhitney.Weight.avg_summable
#check MixedWhitney.finite_charge
#check MixedWhitney.summable_of_avg
#check MixedWhitney.Weight.K_le_of_avg
#check MixedWhitney.Weight.K_tail
#check MixedWhitney.Weight.K_clip
#check MixedWhitney.Weight.lower_by_index
#check MixedWhitney.Weight.upper_log_test
#check MixedWhitney.Weight.dual_test
#check MixedWhitney.Weight.test_pos
#check MixedWhitney.Weight.test_cap
#check MixedWhitney.Weight.dual_witness
#check MixedWhitney.Majorant.coeff_le
#check MixedWhitney.Majorant.le_coeff
#check MixedWhitney.Majorant.coeff_zero
#check MixedWhitney.Majorant.quot_pos
#check MixedWhitney.Majorant.quot_mono
#check MixedWhitney.Majorant.log_prod_quot
#check MixedWhitney.Majorant.majorizes
#check MixedWhitney.Majorant.toWeight_cost
#check MixedWhitney.Majorant.toWeight_le
#check MixedWhitney.Weight.reduced_nonneg
#check MixedWhitney.Weight.reduced_zero
#check MixedWhitney.Weight.reduced_le
#check MixedWhitney.Weight.eventually_reduced
#check MixedWhitney.Selection.scale_pos
#check MixedWhitney.Selection.scale_mono
#check MixedWhitney.Selection.penalties
#check MixedWhitney.Selection.Allowance.term_le
#check MixedWhitney.Selection.Allowance.major
#check MixedWhitney.Selection.Allowance.roof_le
#check MixedWhitney.Selection.budget_sum
#check MixedWhitney.Selection.Allowance.roof_avg
#check MixedWhitney.Selection.choose_index
#check MixedWhitney.Selection.geometric_absorb
#check MixedWhitney.Selection.transfer
#check MixedWhitney.Selection.full_bound
#check MixedWhitney.Selection.allowance_smaller
#check MixedWhitney.Selection.site_pos
#check MixedWhitney.Selection.select_weight
#check MixedWhitney.BMT.block_lower
#check MixedWhitney.BMT.avg_integral
#check MixedWhitney.BMT.Condition.avg_bound
#check MixedWhitney.BMT.Gauge.double_all
#check MixedWhitney.BMT.Gauge.dilate
#check MixedWhitney.BMT.Gauge.seq_eq
#check MixedWhitney.BMT.Gauge.seq_pos
#check MixedWhitney.BMT.Gauge.seq_zero
#check MixedWhitney.BMT.Gauge.seq_anti
#check MixedWhitney.BMT.associated_scale
#check MixedWhitney.BMT.Gauge.absorb
#check MixedWhitney.BMT.weighted_avg
#check MixedWhitney.BMT.Condition.power_bound
#check MixedWhitney.BMT.Condition.target_M
#check MixedWhitney.BMT.Condition.target_cost
#check MixedWhitney.BMT.comparison
#check MixedWhitney.BMT.Condition.any_scale
#check MixedWhitney.BMT.Condition.strict_bound
#check MixedWhitney.BMT.Condition.roumieu
#check MixedWhitney.ex_scale
#check MixedWhitney.BMT.Beurling.discrete
#check MixedWhitney.BMT.Condition.beurling
#check MixedWhitney.BMT.strict_source
#check MixedWhitney.Selection.split_constants
#check MixedWhitney.Selection.interpolate
#check MixedWhitney.Selection.common_weight
#check MixedWhitney.BMT.Condition.family
#check MixedWhitney.BMT.Condition.strict
#check MixedWhitney.Weight.majorant_bound
#check MixedWhitney.Weight.majorant_smaller
#check MixedWhitney.Weight.corner_mono
#check MixedWhitney.Weight.corner_jump
#check MixedWhitney.Weight.comparable_prefix
#check MixedWhitney.Weight.allowed_count
#check MixedWhitney.Weight.lower_loss
#check MixedWhitney.Weight.plateau
#check MixedWhitney.Weight.plateau_bound
#check MixedWhitney.Weight.M_zero
#check MixedWhitney.Weight.L_zero

#print axioms MixedWhitney.least_le
#print axioms MixedWhitney.le_least
#print axioms MixedWhitney.least_spec
#print axioms MixedWhitney.Weight.M_succ
#print axioms MixedWhitney.Weight.M_pos
#print axioms MixedWhitney.Weight.tail_summable
#print axioms MixedWhitney.Weight.R_pos
#print axioms MixedWhitney.Weight.R_decomp
#print axioms MixedWhitney.Weight.R_anti
#print axioms MixedWhitney.Weight.R_limit
#print axioms MixedWhitney.Weight.R_count
#print axioms MixedWhitney.Weight.exists_tail
#print axioms MixedWhitney.Weight.order_lt
#print axioms MixedWhitney.Weight.order_min
#print axioms MixedWhitney.Weight.order_mono
#print axioms MixedWhitney.Weight.order_limit
#print axioms MixedWhitney.Weight.L_le
#print axioms MixedWhitney.Weight.L_le_M
#print axioms MixedWhitney.Weight.L_pos
#print axioms MixedWhitney.Weight.Z_pos
#print axioms MixedWhitney.Weight.Z_le
#print axioms MixedWhitney.Weight.Z_le_one
#print axioms MixedWhitney.Weight.d_pos
#print axioms MixedWhitney.Weight.d_mono
#print axioms MixedWhitney.Weight.d_mono_scale
#print axioms MixedWhitney.Weight.D_pos
#print axioms MixedWhitney.Weight.D_succ
#print axioms MixedWhitney.Weight.D_mono_scale
#print axioms MixedWhitney.Weight.D_mul
#print axioms MixedWhitney.Weight.d_summable
#print axioms MixedWhitney.Weight.length_sum
#print axioms MixedWhitney.Weight.d_lower
#print axioms MixedWhitney.Weight.factorial_le
#print axioms MixedWhitney.Weight.prefix_cost
#print axioms MixedWhitney.Weight.suffix_product
#print axioms MixedWhitney.Weight.fixed_cost
#print axioms MixedWhitney.Weight.cost
#print axioms MixedWhitney.Weight.sandwich
#print axioms MixedWhitney.Weight.eligible
#print axioms MixedWhitney.Weight.each
#print axioms MixedWhitney.Weight.simultaneous
#print axioms MixedWhitney.Weight.matching_term
#print axioms MixedWhitney.mon_nonneg
#print axioms MixedWhitney.translate
#print axioms MixedWhitney.shift_control
#print axioms MixedWhitney.exp_le_four
#print axioms MixedWhitney.eta_small
#print axioms MixedWhitney.geom_cost
#print axioms MixedWhitney.geom_block
#print axioms MixedWhitney.Weight.term_bound
#print axioms MixedWhitney.Weight.peak
#print axioms MixedWhitney.Weight.high_degrees
#print axioms MixedWhitney.Weight.common_bound
#print axioms MixedWhitney.Weight.read_derivative
#print axioms MixedWhitney.Weight.cap_pos
#print axioms MixedWhitney.Weight.cap_shape
#print axioms MixedWhitney.Weight.cap_compare
#print axioms MixedWhitney.Weight.level_pos
#print axioms MixedWhitney.Weight.L_product
#print axioms MixedWhitney.Weight.endpoint_comparison
#print axioms MixedWhitney.Weight.tau_pos
#print axioms MixedWhitney.Weight.desc_pos
#print axioms MixedWhitney.Weight.S_pos
#print axioms MixedWhitney.Weight.tau_rectangle
#print axioms MixedWhitney.Weight.desc_le_min
#print axioms MixedWhitney.Weight.min_le_desc
#print axioms MixedWhitney.Weight.S_le_L
#print axioms MixedWhitney.Weight.L_le_S_exact
#print axioms MixedWhitney.Weight.L_le_S
#print axioms MixedWhitney.Weight.block_incompatible
#print axioms MixedWhitney.Weight.next_tail_obstruction
#print axioms MixedWhitney.Weight.normalize
#print axioms MixedWhitney.Weight.original_comparison
#print axioms MixedWhitney.Weight.sharp_witness
#print axioms MixedWhitney.Weight.sharp_comparison
#print axioms MixedWhitney.Weight.leibniz
#print axioms MixedWhitney.Weight.cancellation
#print axioms MixedWhitney.Weight.error_limit
#print axioms MixedWhitney.Propagation.Chain.move
#print axioms MixedWhitney.Propagation.Chain.segment
#print axioms MixedWhitney.Propagation.Chain.sign_finite
#print axioms MixedWhitney.tower_smooth
#print axioms MixedWhitney.Weight.sum_steps
#print axioms MixedWhitney.Weight.prefix_decay
#print axioms MixedWhitney.Weight.upper_decay
#print axioms MixedWhitney.Weight.decay
#print axioms MixedWhitney.spike_zero
#print axioms MixedWhitney.spike_mono
#print axioms MixedWhitney.spike_tower
#print axioms MixedWhitney.spike_diff
#print axioms MixedWhitney.spike_nonneg
#print axioms MixedWhitney.abs_difference
#print axioms MixedWhitney.Weight.spike_max
#print axioms MixedWhitney.Weight.positive_spike_bound
#print axioms MixedWhitney.Weight.short_tail
#print axioms MixedWhitney.Weight.spike_read
#print axioms MixedWhitney.Weight.prefix_tower_estimate
#print axioms MixedWhitney.Weight.positive_tower_estimate
#print axioms MixedWhitney.Weight.positive_estimate
#print axioms MixedWhitney.lp_nonneg
#print axioms MixedWhitney.lp_small
#print axioms MixedWhitney.lp_large
#print axioms MixedWhitney.beta_small
#print axioms MixedWhitney.beta_large
#print axioms MixedWhitney.lp_beta
#print axioms MixedWhitney.beta_nonneg
#print axioms MixedWhitney.beta_le
#print axioms MixedWhitney.beta_mono
#print axioms MixedWhitney.log_two_sides
#print axioms MixedWhitney.beta_jump
#print axioms MixedWhitney.beta_doubling
#print axioms MixedWhitney.log_monomial
#print axioms MixedWhitney.lp_prefix
#print axioms MixedWhitney.Weight.beta_summable
#print axioms MixedWhitney.Weight.lp_summable
#print axioms MixedWhitney.Weight.omega_nonneg
#print axioms MixedWhitney.Weight.K_nonneg
#print axioms MixedWhitney.Weight.omega_upper
#print axioms MixedWhitney.Weight.omega_le
#print axioms MixedWhitney.Weight.omega_mono
#print axioms MixedWhitney.Weight.omega_bound
#print axioms MixedWhitney.Weight.K_jump
#print axioms MixedWhitney.avg_succ
#print axioms MixedWhitney.telescope_upper
#print axioms MixedWhitney.telescope_lower
#print axioms MixedWhitney.telescope_limit
#print axioms MixedWhitney.Weight.avg_le_K
#print axioms MixedWhitney.Weight.avg_summable
#print axioms MixedWhitney.finite_charge
#print axioms MixedWhitney.summable_of_avg
#print axioms MixedWhitney.Weight.K_le_of_avg
#print axioms MixedWhitney.Weight.K_tail
#print axioms MixedWhitney.Weight.K_clip
#print axioms MixedWhitney.Weight.lower_by_index
#print axioms MixedWhitney.Weight.upper_log_test
#print axioms MixedWhitney.Weight.dual_test
#print axioms MixedWhitney.Weight.test_pos
#print axioms MixedWhitney.Weight.test_cap
#print axioms MixedWhitney.Weight.dual_witness
#print axioms MixedWhitney.Majorant.coeff_le
#print axioms MixedWhitney.Majorant.le_coeff
#print axioms MixedWhitney.Majorant.coeff_zero
#print axioms MixedWhitney.Majorant.quot_pos
#print axioms MixedWhitney.Majorant.quot_mono
#print axioms MixedWhitney.Majorant.log_prod_quot
#print axioms MixedWhitney.Majorant.majorizes
#print axioms MixedWhitney.Majorant.toWeight_cost
#print axioms MixedWhitney.Majorant.toWeight_le
#print axioms MixedWhitney.Weight.reduced_nonneg
#print axioms MixedWhitney.Weight.reduced_zero
#print axioms MixedWhitney.Weight.reduced_le
#print axioms MixedWhitney.Weight.eventually_reduced
#print axioms MixedWhitney.Selection.scale_pos
#print axioms MixedWhitney.Selection.scale_mono
#print axioms MixedWhitney.Selection.penalties
#print axioms MixedWhitney.Selection.Allowance.term_le
#print axioms MixedWhitney.Selection.Allowance.major
#print axioms MixedWhitney.Selection.Allowance.roof_le
#print axioms MixedWhitney.Selection.budget_sum
#print axioms MixedWhitney.Selection.Allowance.roof_avg
#print axioms MixedWhitney.Selection.choose_index
#print axioms MixedWhitney.Selection.geometric_absorb
#print axioms MixedWhitney.Selection.transfer
#print axioms MixedWhitney.Selection.full_bound
#print axioms MixedWhitney.Selection.allowance_smaller
#print axioms MixedWhitney.Selection.site_pos
#print axioms MixedWhitney.Selection.select_weight
#print axioms MixedWhitney.BMT.block_lower
#print axioms MixedWhitney.BMT.avg_integral
#print axioms MixedWhitney.BMT.Condition.avg_bound
#print axioms MixedWhitney.BMT.Gauge.double_all
#print axioms MixedWhitney.BMT.Gauge.dilate
#print axioms MixedWhitney.BMT.Gauge.seq_eq
#print axioms MixedWhitney.BMT.Gauge.seq_pos
#print axioms MixedWhitney.BMT.Gauge.seq_zero
#print axioms MixedWhitney.BMT.Gauge.seq_anti
#print axioms MixedWhitney.BMT.associated_scale
#print axioms MixedWhitney.BMT.Gauge.absorb
#print axioms MixedWhitney.BMT.weighted_avg
#print axioms MixedWhitney.BMT.Condition.power_bound
#print axioms MixedWhitney.BMT.Condition.target_M
#print axioms MixedWhitney.BMT.Condition.target_cost
#print axioms MixedWhitney.BMT.comparison
#print axioms MixedWhitney.BMT.Condition.any_scale
#print axioms MixedWhitney.BMT.Condition.strict_bound
#print axioms MixedWhitney.BMT.Condition.roumieu
#print axioms MixedWhitney.ex_scale
#print axioms MixedWhitney.BMT.Beurling.discrete
#print axioms MixedWhitney.BMT.Condition.beurling
#print axioms MixedWhitney.BMT.strict_source
#print axioms MixedWhitney.Selection.split_constants
#print axioms MixedWhitney.Selection.interpolate
#print axioms MixedWhitney.Selection.common_weight
#print axioms MixedWhitney.BMT.Condition.family
#print axioms MixedWhitney.BMT.Condition.strict
#print axioms MixedWhitney.Weight.majorant_bound
#print axioms MixedWhitney.Weight.majorant_smaller
#print axioms MixedWhitney.Weight.corner_mono
#print axioms MixedWhitney.Weight.corner_jump
#print axioms MixedWhitney.Weight.comparable_prefix
#print axioms MixedWhitney.Weight.allowed_count
#print axioms MixedWhitney.Weight.lower_loss
#print axioms MixedWhitney.Weight.plateau
#print axioms MixedWhitney.Weight.plateau_bound
#print axioms MixedWhitney.Weight.M_zero
#print axioms MixedWhitney.Weight.L_zero
