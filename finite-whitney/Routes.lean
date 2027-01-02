import Lean.Util.CollectAxioms
import FWResidual
import FWTrace
import FWEigen
import FWDeterminant
import FWMonomials
import FWDistances
import FWVolume
import FWCost
import FWCertificate
import FWDepth
import FWPotential
import FWCluster
import FWIterate
import FWDenominator
import FWFekete
import FWLagrange
import FWGrowth
import FWPeak
import FWChebyshev
import FWReflection
import FWBernstein
import FWEscape
import FWAmplify
import FWScore
import FWExtremal
import FWThreshold
import FWReading
import FWChain
import FWTubes
import FWPower
import FWDivided
import FWTrim
import FWPairing
import FWUniform
import FWVariational
import FWLabels
import FWSorted
import FWLastGap
import FWEnvelope
import FWSwing
import FWReplace
import FWCentral
import FWProbe

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `FWResidual,
    `FWTrace,
    `FWEigen,
    `FWDeterminant,
    `FWMonomials,
    `FWDistances,
    `FWVolume,
    `FWCost,
    `FWCertificate,
    `FWDepth,
    `FWPotential,
    `FWCluster,
    `FWIterate,
    `FWDenominator,
    `FWFekete,
    `FWLagrange,
    `FWGrowth,
    `FWPeak,
    `FWChebyshev,
    `FWReflection,
    `FWBernstein,
    `FWEscape,
    `FWAmplify,
    `FWScore,
    `FWExtremal,
    `FWThreshold,
    `FWReading,
    `FWChain,
    `FWTubes,
    `FWPower,
    `FWDivided,
    `FWTrim,
    `FWPairing,
    `FWUniform,
    `FWVariational,
    `FWLabels,
    `FWSorted,
    `FWLastGap,
    `FWEnvelope,
    `FWSwing,
    `FWReplace,
    `FWCentral,
    `FWProbe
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

#check FiniteWhitney.gram_pos
#check FiniteWhitney.cost_nonneg
#check FiniteWhitney.cost_sq
#check FiniteWhitney.sample_residual
#check FiniteWhitney.cost_represents
#check FiniteWhitney.gap_nonneg
#check FiniteWhitney.gap_controls
#check FiniteWhitney.gap_le_iff
#check FiniteWhitney.defect_trace
#check FiniteWhitney.gap_form
#check FiniteWhitney.gap_pullback
#check FiniteWhitney.defect_sum
#check FiniteWhitney.defect_nonneg
#check FiniteWhitney.defect_controls
#check FiniteWhitney.recovery_controls_defect
#check FiniteWhitney.recovery_psd
#check FiniteWhitney.recovery_cap
#check FiniteWhitney.eval_cap
#check FiniteWhitney.prod_loss
#check FiniteWhitney.sum_loss
#check FiniteWhitney.det_ratio_trace_bound
#check FiniteWhitney.doubles_iff
#check FiniteWhitney.sample_bound
#check FiniteWhitney.determinant_of_bounds
#check FiniteWhitney.words_card
#check FiniteWhitney.monomial_dot
#check FiniteWhitney.feature_dot
#check FiniteWhitney.liftWord_inj
#check FiniteWhitney.inclusion_orthogonal
#check FiniteWhitney.entry_eq
#check FiniteWhitney.samples_gram
#check FiniteWhitney.samples_inclusion
#check FiniteWhitney.distanceTest_iff
#check FiniteWhitney.inclusion_eval
#check FiniteWhitney.distanceTest_estimate
#check FiniteWhitney.distanceTest_of_estimates
#check FiniteWhitney.pick_rows
#check FiniteWhitney.bound_coordinates
#check FiniteWhitney.row_spread
#check FiniteWhitney.finite_observations
#check FiniteWhitney.entry_square
#check FiniteWhitney.cost_ranges
#check FiniteWhitney.ranges_homogeneous
#check FiniteWhitney.features_continuous
#check FiniteWhitney.select_certificate
#check FiniteWhitney.certificate_norming
#check FiniteWhitney.depth_le
#check FiniteWhitney.depth_min
#check FiniteWhitney.depth_mono
#check FiniteWhitney.depth_nearer
#check FiniteWhitney.depth_three
#check FiniteWhitney.row_envelope
#check FiniteWhitney.depth_product
#check FiniteWhitney.Cluster.has_point
#check FiniteWhitney.Cluster.transfer
#check FiniteWhitney.Cluster.step
#check FiniteWhitney.cluster_of_products
#check FiniteWhitney.remove_clipping
#check FiniteWhitney.potential_iteration
#check FiniteWhitney.potential_subpower
#check FiniteWhitney.witness_product
#check FiniteWhitney.choose_step
#check FiniteWhitney.denominator
#check FiniteWhitney.volumeSq_congr
#check FiniteWhitney.volumeSq_pos
#check FiniteWhitney.inj_of_volumeSq
#check FiniteWhitney.volumeSq_split
#check FiniteWhitney.volumeSq_continuous
#check FiniteWhitney.replace_one
#check FiniteWhitney.fekete
#check FiniteWhitney.small_sum_of_products
#check FiniteWhitney.lagrange_derivatives
#check FiniteWhitney.derivative_growth
#check FiniteWhitney.markov_growth
#check FiniteWhitney.left_peak
#check FiniteWhitney.peak_shift
#check FiniteWhitney.T_bounded
#check FiniteWhitney.T_node
#check FiniteWhitney.extrema_anti
#check FiniteWhitney.sign_denominator
#check FiniteWhitney.denominator_ratio
#check FiniteWhitney.bound_endpoint
#check FiniteWhitney.extrema_flip
#check FiniteWhitney.odd_extrema_ne
#check FiniteWhitney.nodal_split_at_zero
#check FiniteWhitney.nodal_deriv_zero
#check FiniteWhitney.nodal_tail_derivative
#check FiniteWhitney.chebyshev_at_zero
#check FiniteWhitney.derivative_sum
#check FiniteWhitney.bernstein_odd
#check FiniteWhitney.bernstein_center
#check FiniteWhitney.escape_interval
#check FiniteWhitney.polynomial_peak
#check FiniteWhitney.amplified_degree
#check FiniteWhitney.amplified_value
#check FiniteWhitney.amplified_slope
#check FiniteWhitney.degree_budget
#check FiniteWhitney.uniform_amplification
#check FiniteWhitney.score_split
#check FiniteWhitney.maximize
#check FiniteWhitney.Maximizes.positive
#check FiniteWhitney.Maximizes.injective
#check FiniteWhitney.Maximizes.deletion
#check FiniteWhitney.Maximizes.replacement
#check FiniteWhitney.Maximizes.insertion
#check FiniteWhitney.erase_nodes
#check FiniteWhitney.extremal_set
#check FiniteWhitney.remove_constant
#check FiniteWhitney.sharp_threshold
#check FiniteWhitney.root_inequalities
#check FiniteWhitney.reads_of_polynomial
#check FiniteWhitney.products_of_reading
#check FiniteWhitney.markov_of_reading
#check FiniteWhitney.half_radius
#check FiniteWhitney.radius_nested
#check FiniteWhitney.drift_ball
#check FiniteWhitney.iterate_tubes
#check FiniteWhitney.tube_deeper
#check FiniteWhitney.depth_bound
#check FiniteWhitney.comparison_factor
#check FiniteWhitney.rootPoly_add
#check FiniteWhitney.rootPoly_monic
#check FiniteWhitney.divided_add
#check FiniteWhitney.divided_sub
#check FiniteWhitney.divided_constant_mul
#check FiniteWhitney.divided_cancel
#check FiniteWhitney.divided_step
#check FiniteWhitney.divided_cancel_all
#check FiniteWhitney.divided_at_extra
#check FiniteWhitney.allDist_nonneg
#check FiniteWhitney.abs_eval_rootPoly
#check FiniteWhitney.divided_lower
#check FiniteWhitney.divided_vanish
#check FiniteWhitney.retain_nearest
#check FiniteWhitney.delete_nearest
#check FiniteWhitney.divided_upper
#check FiniteWhitney.simultaneous_pairing
#check FiniteWhitney.uniform_finite_witness
#check FiniteWhitney.gram_solve
#check FiniteWhitney.reward_residual
#check FiniteWhitney.inverse_variational
#check FiniteWhitney.inverse_energy_antitone
#check FiniteWhitney.blockRow_action
#check FiniteWhitney.blockRow_factor
#check FiniteWhitney.labelledTest_quadratic
#check FiniteWhitney.labelledTest_hermitian
#check FiniteWhitney.demand_hermitian
#check FiniteWhitney.demand_quadratic
#check FiniteWhitney.labelledTest_iff
#check FiniteWhitney.DistanceTail.of_sorted
#check FiniteWhitney.DistanceTail.price_mono
#check FiniteWhitney.DistanceTail.upper_block
#check FiniteWhitney.DistanceTail.lower_block
#check FiniteWhitney.DistanceTail.retained
#check FiniteWhitney.DistanceTail.terminal
#check FiniteWhitney.DistanceTail.last_gap
#check FiniteWhitney.scale_identity
#check FiniteWhitney.DistanceTail.uniform_price
#check FiniteWhitney.raised_add
#check FiniteWhitney.raised_min
#check FiniteWhitney.raised_actual
#check FiniteWhitney.raised_bounds
#check FiniteWhitney.raised_after_delete
#check FiniteWhitney.raised_replicate
#check FiniteWhitney.swing_deleted
#check FiniteWhitney.swing_divided
#check FiniteWhitney.near_error
#check FiniteWhitney.concentrated_lower
#check FiniteWhitney.allDist_add
#check FiniteWhitney.allDist_nsmul
#check FiniteWhitney.allDist_unit
#check FiniteWhitney.reduce_extra
#check FiniteWhitney.uncenter
#check FiniteWhitney.central_price
#check FiniteWhitney.far_price
#check FiniteWhitney.probe_price
#check FiniteWhitney.probe_estimates

#print axioms FiniteWhitney.gram_pos
#print axioms FiniteWhitney.cost_nonneg
#print axioms FiniteWhitney.cost_sq
#print axioms FiniteWhitney.sample_residual
#print axioms FiniteWhitney.cost_represents
#print axioms FiniteWhitney.gap_nonneg
#print axioms FiniteWhitney.gap_controls
#print axioms FiniteWhitney.gap_le_iff
#print axioms FiniteWhitney.defect_trace
#print axioms FiniteWhitney.gap_form
#print axioms FiniteWhitney.gap_pullback
#print axioms FiniteWhitney.defect_sum
#print axioms FiniteWhitney.defect_nonneg
#print axioms FiniteWhitney.defect_controls
#print axioms FiniteWhitney.recovery_controls_defect
#print axioms FiniteWhitney.recovery_psd
#print axioms FiniteWhitney.recovery_cap
#print axioms FiniteWhitney.eval_cap
#print axioms FiniteWhitney.prod_loss
#print axioms FiniteWhitney.sum_loss
#print axioms FiniteWhitney.det_ratio_trace_bound
#print axioms FiniteWhitney.doubles_iff
#print axioms FiniteWhitney.sample_bound
#print axioms FiniteWhitney.determinant_of_bounds
#print axioms FiniteWhitney.words_card
#print axioms FiniteWhitney.monomial_dot
#print axioms FiniteWhitney.feature_dot
#print axioms FiniteWhitney.liftWord_inj
#print axioms FiniteWhitney.inclusion_orthogonal
#print axioms FiniteWhitney.entry_eq
#print axioms FiniteWhitney.samples_gram
#print axioms FiniteWhitney.samples_inclusion
#print axioms FiniteWhitney.distanceTest_iff
#print axioms FiniteWhitney.inclusion_eval
#print axioms FiniteWhitney.distanceTest_estimate
#print axioms FiniteWhitney.distanceTest_of_estimates
#print axioms FiniteWhitney.pick_rows
#print axioms FiniteWhitney.bound_coordinates
#print axioms FiniteWhitney.row_spread
#print axioms FiniteWhitney.finite_observations
#print axioms FiniteWhitney.entry_square
#print axioms FiniteWhitney.cost_ranges
#print axioms FiniteWhitney.ranges_homogeneous
#print axioms FiniteWhitney.features_continuous
#print axioms FiniteWhitney.select_certificate
#print axioms FiniteWhitney.certificate_norming
#print axioms FiniteWhitney.depth_le
#print axioms FiniteWhitney.depth_min
#print axioms FiniteWhitney.depth_mono
#print axioms FiniteWhitney.depth_nearer
#print axioms FiniteWhitney.depth_three
#print axioms FiniteWhitney.row_envelope
#print axioms FiniteWhitney.depth_product
#print axioms FiniteWhitney.Cluster.has_point
#print axioms FiniteWhitney.Cluster.transfer
#print axioms FiniteWhitney.Cluster.step
#print axioms FiniteWhitney.cluster_of_products
#print axioms FiniteWhitney.remove_clipping
#print axioms FiniteWhitney.potential_iteration
#print axioms FiniteWhitney.potential_subpower
#print axioms FiniteWhitney.witness_product
#print axioms FiniteWhitney.choose_step
#print axioms FiniteWhitney.denominator
#print axioms FiniteWhitney.volumeSq_congr
#print axioms FiniteWhitney.volumeSq_pos
#print axioms FiniteWhitney.inj_of_volumeSq
#print axioms FiniteWhitney.volumeSq_split
#print axioms FiniteWhitney.volumeSq_continuous
#print axioms FiniteWhitney.replace_one
#print axioms FiniteWhitney.fekete
#print axioms FiniteWhitney.small_sum_of_products
#print axioms FiniteWhitney.lagrange_derivatives
#print axioms FiniteWhitney.derivative_growth
#print axioms FiniteWhitney.markov_growth
#print axioms FiniteWhitney.left_peak
#print axioms FiniteWhitney.peak_shift
#print axioms FiniteWhitney.T_bounded
#print axioms FiniteWhitney.T_node
#print axioms FiniteWhitney.extrema_anti
#print axioms FiniteWhitney.sign_denominator
#print axioms FiniteWhitney.denominator_ratio
#print axioms FiniteWhitney.bound_endpoint
#print axioms FiniteWhitney.extrema_flip
#print axioms FiniteWhitney.odd_extrema_ne
#print axioms FiniteWhitney.nodal_split_at_zero
#print axioms FiniteWhitney.nodal_deriv_zero
#print axioms FiniteWhitney.nodal_tail_derivative
#print axioms FiniteWhitney.chebyshev_at_zero
#print axioms FiniteWhitney.derivative_sum
#print axioms FiniteWhitney.bernstein_odd
#print axioms FiniteWhitney.bernstein_center
#print axioms FiniteWhitney.escape_interval
#print axioms FiniteWhitney.polynomial_peak
#print axioms FiniteWhitney.amplified_degree
#print axioms FiniteWhitney.amplified_value
#print axioms FiniteWhitney.amplified_slope
#print axioms FiniteWhitney.degree_budget
#print axioms FiniteWhitney.uniform_amplification
#print axioms FiniteWhitney.score_split
#print axioms FiniteWhitney.maximize
#print axioms FiniteWhitney.Maximizes.positive
#print axioms FiniteWhitney.Maximizes.injective
#print axioms FiniteWhitney.Maximizes.deletion
#print axioms FiniteWhitney.Maximizes.replacement
#print axioms FiniteWhitney.Maximizes.insertion
#print axioms FiniteWhitney.erase_nodes
#print axioms FiniteWhitney.extremal_set
#print axioms FiniteWhitney.remove_constant
#print axioms FiniteWhitney.sharp_threshold
#print axioms FiniteWhitney.root_inequalities
#print axioms FiniteWhitney.reads_of_polynomial
#print axioms FiniteWhitney.products_of_reading
#print axioms FiniteWhitney.markov_of_reading
#print axioms FiniteWhitney.half_radius
#print axioms FiniteWhitney.radius_nested
#print axioms FiniteWhitney.drift_ball
#print axioms FiniteWhitney.iterate_tubes
#print axioms FiniteWhitney.tube_deeper
#print axioms FiniteWhitney.depth_bound
#print axioms FiniteWhitney.comparison_factor
#print axioms FiniteWhitney.rootPoly_add
#print axioms FiniteWhitney.rootPoly_monic
#print axioms FiniteWhitney.divided_add
#print axioms FiniteWhitney.divided_sub
#print axioms FiniteWhitney.divided_constant_mul
#print axioms FiniteWhitney.divided_cancel
#print axioms FiniteWhitney.divided_step
#print axioms FiniteWhitney.divided_cancel_all
#print axioms FiniteWhitney.divided_at_extra
#print axioms FiniteWhitney.allDist_nonneg
#print axioms FiniteWhitney.abs_eval_rootPoly
#print axioms FiniteWhitney.divided_lower
#print axioms FiniteWhitney.divided_vanish
#print axioms FiniteWhitney.retain_nearest
#print axioms FiniteWhitney.delete_nearest
#print axioms FiniteWhitney.divided_upper
#print axioms FiniteWhitney.simultaneous_pairing
#print axioms FiniteWhitney.uniform_finite_witness
#print axioms FiniteWhitney.gram_solve
#print axioms FiniteWhitney.reward_residual
#print axioms FiniteWhitney.inverse_variational
#print axioms FiniteWhitney.inverse_energy_antitone
#print axioms FiniteWhitney.blockRow_action
#print axioms FiniteWhitney.blockRow_factor
#print axioms FiniteWhitney.labelledTest_quadratic
#print axioms FiniteWhitney.labelledTest_hermitian
#print axioms FiniteWhitney.demand_hermitian
#print axioms FiniteWhitney.demand_quadratic
#print axioms FiniteWhitney.labelledTest_iff
#print axioms FiniteWhitney.DistanceTail.of_sorted
#print axioms FiniteWhitney.DistanceTail.price_mono
#print axioms FiniteWhitney.DistanceTail.upper_block
#print axioms FiniteWhitney.DistanceTail.lower_block
#print axioms FiniteWhitney.DistanceTail.retained
#print axioms FiniteWhitney.DistanceTail.terminal
#print axioms FiniteWhitney.DistanceTail.last_gap
#print axioms FiniteWhitney.scale_identity
#print axioms FiniteWhitney.DistanceTail.uniform_price
#print axioms FiniteWhitney.raised_add
#print axioms FiniteWhitney.raised_min
#print axioms FiniteWhitney.raised_actual
#print axioms FiniteWhitney.raised_bounds
#print axioms FiniteWhitney.raised_after_delete
#print axioms FiniteWhitney.raised_replicate
#print axioms FiniteWhitney.swing_deleted
#print axioms FiniteWhitney.swing_divided
#print axioms FiniteWhitney.near_error
#print axioms FiniteWhitney.concentrated_lower
#print axioms FiniteWhitney.allDist_add
#print axioms FiniteWhitney.allDist_nsmul
#print axioms FiniteWhitney.allDist_unit
#print axioms FiniteWhitney.reduce_extra
#print axioms FiniteWhitney.uncenter
#print axioms FiniteWhitney.central_price
#print axioms FiniteWhitney.far_price
#print axioms FiniteWhitney.probe_price
#print axioms FiniteWhitney.probe_estimates
