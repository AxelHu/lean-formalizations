import PassageFoundations
import FiniteGeometry
import BarrierEstimates
import IndependentCoding
import PositiveWords
import PersistentDirections
import OperatorGrowth
import EllipticCase
import IntegralCarrier
import MinimalOrbit
import RelativeGains
import ReplacementDrift
import TriangularProducts
import UpperControls
import FirstHits
import IteratedGains
import WordExcursions
import ExteriorCosts
import GaugedCovers
import RealDimension
import VisibleLabels
import AveragedSeries
import ObservationModuli
import EuclideanVolumes
import SimultaneousRates
import ComplexPowers
import FiniteCriterion
import JointSpectrum
import RenewalReports
import RenewalWords
import RenewalReading
import RenewalDraws
import RenewalMoments
import RenewalClock
import RenewalPositions
import RenewalLoss
import RenewalIndependent
import RenewalProducts
import RenewalConditioning
import RenewalPairs
import RenewalDrift
import RenewalIncrements
import RenewalSlopes
import RenewalCollisions
import RenewalMerged
import RenewalReturnLaw
import RenewalApplications
import RenewalRelations
import RenewalSeparatorClock
import RenewalWindowData
import RenewalWindowShift
import RenewalWindowRate
import RenewalWindows
import RenewalSemigroup
import RenewalWindowRelations
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check all mathematical modules and inspect the project declarations used in their proofs. -/

open Lean
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut audit : CollectAxioms.State := {}
  let mut count := 0
  let mut decls := 0
  let mut modules := 0
  let targets : List Name := [
    `PassageFoundations,
    `FiniteGeometry,
    `BarrierEstimates,
    `IndependentCoding,
    `PositiveWords,
    `PersistentDirections,
    `OperatorGrowth,
    `EllipticCase,
    `IntegralCarrier,
    `MinimalOrbit,
    `RelativeGains,
    `ReplacementDrift,
    `TriangularProducts,
    `UpperControls,
    `FirstHits,
    `IteratedGains,
    `WordExcursions,
    `ExteriorCosts,
    `GaugedCovers,
    `RealDimension,
    `VisibleLabels,
    `AveragedSeries,
    `ObservationModuli,
    `EuclideanVolumes,
    `SimultaneousRates,
    `ComplexPowers,
    `FiniteCriterion,
    `JointSpectrum,
    `RenewalReports,
    `RenewalWords,
    `RenewalReading,
    `RenewalDraws,
    `RenewalMoments,
    `RenewalClock,
    `RenewalPositions,
    `RenewalLoss,
    `RenewalIndependent,
    `RenewalProducts,
    `RenewalConditioning,
    `RenewalPairs,
    `RenewalDrift,
    `RenewalIncrements,
    `RenewalSlopes,
    `RenewalCollisions,
    `RenewalMerged,
    `RenewalReturnLaw,
    `RenewalApplications,
    `RenewalRelations,
    `RenewalSeparatorClock,
    `RenewalWindowData,
    `RenewalWindowShift,
    `RenewalWindowRate,
    `RenewalWindows,
    `RenewalSemigroup,
    `RenewalWindowRelations]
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
    (`FlagRecovery.Barrier.Passage.all_directions,
     [`FlagRecovery.Barrier.Passage.bridges, `FlagRecovery.Barrier.Passage.nonzero_bridge, `FlagRecovery.Barrier.Passage.escape, `FlagRecovery.Barrier.Irreducible.Strong.escape, `FlagRecovery.Barrier.Passage.nearby_directions, `FlagRecovery.Barrier.Passage.general_position, `FlagRecovery.Barrier.Passage.thick_position, `FlagRecovery.Barrier.Passage.survives_some, `FlagRecovery.Barrier.Passage.sum_charge, `FlagRecovery.Barrier.Passage.Bridges.compare, `FlagRecovery.Barrier.Passage.Bridges.thin_word, `FlagRecovery.Barrier.Passage.pay_once, `FlagRecovery.Barrier.Passage.pay_prefix, `FlagRecovery.Barrier.Passage.compact_lower], [`FlagRecovery.Barrier.Passage.Sustained.downside]),
    (`FlagRecovery.Barrier.Passage.positive_block,
     [`FlagRecovery.Barrier.Passage.thin_strip, `FlagRecovery.Barrier.Passage.live_geometric, `FlagRecovery.Barrier.Passage.miss_word, `FlagRecovery.Barrier.Passage.Sustained.downside, `FlagRecovery.Barrier.Passage.Sustained.upside, `FlagRecovery.Barrier.Passage.upper_pay], [`FlagRecovery.Barrier.Passage.all_directions]),
    (`FlagRecovery.Barrier.Passage.first_passage,
     [`FlagRecovery.Barrier.Passage.all_directions, `FlagRecovery.Barrier.Passage.sustained, `FlagRecovery.Barrier.Passage.height_lower, `FlagRecovery.Barrier.Passage.uniform_rise, `FlagRecovery.Barrier.Passage.all_unbounded, `FlagRecovery.Barrier.Passage.positive_block, `FlagRecovery.Barrier.Passage.no_positive_block, `FlagRecovery.Barrier.Passage.positive_rate, `FlagRecovery.Barrier.Passage.log_dominates], [`FlagRecovery.Barrier.Passage.harmonic_form, `FlagRecovery.Barrier.Walk.survival]),
    (`FlagRecovery.Barrier.Passage.harmonic_form,
     [`FlagRecovery.Barrier.Passage.quad_lower, `FlagRecovery.Barrier.Passage.fixed_average, `FlagRecovery.Barrier.Passage.level_bound, `FlagRecovery.Barrier.Passage.level_eval, `FlagRecovery.Barrier.Passage.persistence_lower], []),
    (`FlagRecovery.Barrier.Passage.rigidity,
     [`FlagRecovery.Barrier.Passage.shell_invariant, `FlagRecovery.Barrier.Passage.equations_backwards, `FlagRecovery.Barrier.Passage.onto_invariant, `FlagRecovery.Barrier.Passage.shift_inj, `FlagRecovery.Barrier.Passage.twoSided_of_set, `FlagRecovery.Barrier.Passage.invert, `FlagRecovery.Barrier.Irreducible.Strong.escape], [`FlagRecovery.Barrier.Passage.fixed_average]),
    (`FlagRecovery.Barrier.Passage.noncompact_passage,
     [`FlagRecovery.Barrier.Passage.first_passage, `FlagRecovery.Barrier.Passage.all_directions, `FlagRecovery.Barrier.Passage.harmonic_form, `FlagRecovery.Barrier.Passage.peak_on, `FlagRecovery.Barrier.Passage.at_maximum, `FlagRecovery.Barrier.Passage.rigidity], [`FlagRecovery.Barrier.Walk.survival]),
    (`FlagRecovery.Barrier.Passage.twoSided_iff,
     [`FlagRecovery.Barrier.Passage.TwoSided.harmonic, `FlagRecovery.Barrier.Passage.TwoSided.persists, `FlagRecovery.Barrier.Passage.harmonic_form, `FlagRecovery.Barrier.Passage.TwoSided.isometry, `FlagRecovery.Barrier.Passage.peak_on, `FlagRecovery.Barrier.Passage.pull_into_shell, `FlagRecovery.Barrier.Passage.equations_backwards, `FlagRecovery.Barrier.Passage.Elliptic.twoSided], [`FlagRecovery.Barrier.Passage.first_passage]),
    (`FlagRecovery.Barrier.Passage.elliptic_obstruction,
     [`FlagRecovery.Barrier.Passage.Elliptic.twoSided, `FlagRecovery.Barrier.Passage.no_exit], [`FlagRecovery.Barrier.Passage.first_passage]),
    (`FlagRecovery.Barrier.Passage.rate_rescale,
     [`FlagRecovery.Barrier.Passage.rate_limit, `FlagRecovery.Barrier.Passage.logmean_subadd, `FlagRecovery.Barrier.Passage.logmean_floor, `FlagRecovery.Barrier.Passage.logmean_rescale, `FlagRecovery.Barrier.Passage.scaled_mean], []),
    (`FlagRecovery.Barrier.Passage.exponential_passage,
     [`FlagRecovery.Barrier.Passage.laplace_derivative, `FlagRecovery.Barrier.Passage.laplace_strict, `FlagRecovery.Barrier.Passage.comp_log, `FlagRecovery.Barrier.Passage.op_on], [`FlagRecovery.Barrier.Passage.first_passage, `FlagRecovery.Barrier.Passage.all_directions, `FlagRecovery.Barrier.Passage.harmonic_form]),
    (`FlagRecovery.Barrier.Passage.entropy_passage,
     [`FlagRecovery.Barrier.Passage.rate_rescale, `FlagRecovery.Barrier.Passage.finite_test, `FlagRecovery.Barrier.Passage.exponential_passage, `FlagRecovery.Barrier.Passage.strong_rescale, `FlagRecovery.Barrier.Passage.twoSided_iff, `FlagRecovery.Barrier.Passage.noncompact_passage], []),
    (`FlagRecovery.Barrier.Passage.cover_by_forms,
     [`FlagRecovery.Barrier.Passage.cap_zero, `FlagRecovery.Barrier.Passage.split_vector, `FlagRecovery.Barrier.Passage.cap_project, `FlagRecovery.Barrier.Passage.lift_eval, `FlagRecovery.Barrier.Passage.lift_bound, `FlagRecovery.Barrier.Passage.tube, `FlagRecovery.Barrier.Passage.grid], []),
    (`FlagRecovery.Barrier.Passage.stopped_cover,
     [`FlagRecovery.Barrier.Passage.Reached.combine, `FlagRecovery.Barrier.Passage.give_up, `FlagRecovery.Barrier.Passage.pay_image, `FlagRecovery.Barrier.Passage.image_cost, `FlagRecovery.Barrier.Passage.cover_by_forms, `FlagRecovery.Barrier.Passage.cap_image, `FlagRecovery.Barrier.Passage.weighted_step, `FlagRecovery.Barrier.Passage.Cost.all], [`FlagRecovery.Barrier.Passage.entropy_passage]),
    (`FlagRecovery.Barrier.Passage.Cheap.carrier,
     [`FlagRecovery.Barrier.Passage.Cheap.compact_null, `FlagRecovery.Barrier.Passage.hausdorff_zero], []),
    (`FlagRecovery.Barrier.Passage.Stationary.cheap,
     [`FlagRecovery.Barrier.Row.tight, `FlagRecovery.Barrier.Passage.stopped_cover], [`FlagRecovery.Barrier.Passage.entropy_passage, `FlagRecovery.Barrier.Address.series_stationary]),
    (`FlagRecovery.Barrier.Passage.Stationary.null_carrier,
     [`FlagRecovery.Barrier.Passage.form_finite, `FlagRecovery.Barrier.Passage.pull_injective, `FlagRecovery.Barrier.Passage.entropy_passage, `FlagRecovery.Barrier.Passage.Stationary.cheap, `FlagRecovery.Barrier.Passage.Cheap.carrier], [`FlagRecovery.Barrier.Images.singular, `FlagRecovery.Barrier.Address.series_stationary]),
    (`FlagRecovery.Barrier.Passage.series_carrier,
     [`FlagRecovery.Barrier.Address.series_stationary, `FlagRecovery.Barrier.Address.iid_prepend, `FlagRecovery.Barrier.Address.series_limit, `FlagRecovery.Barrier.Passage.Stationary.null_carrier], [`FlagRecovery.Barrier.Row.singular_affine]),
    (`FlagRecovery.Barrier.Passage.holder_parts,
     [`FlagRecovery.Barrier.Passage.small_image], [`FlagRecovery.Barrier.Passage.volume_image]),
    (`FlagRecovery.Barrier.Passage.singular_observation,
     [`FlagRecovery.Barrier.Passage.series_carrier, `FlagRecovery.Barrier.Passage.volume_image, `FlagRecovery.Barrier.Passage.local_image, `FlagRecovery.Barrier.Passage.small_image], []),
    (`FlagRecovery.Barrier.Passage.singular_distance,
     [`FlagRecovery.Barrier.Passage.singular_observation, `FlagRecovery.Barrier.Passage.cover_by_forms, `FlagRecovery.Barrier.Passage.all_directions, `FlagRecovery.Barrier.Passage.exponential_passage, `FlagRecovery.Barrier.Passage.twoSided_iff, `FlagRecovery.Barrier.Address.series_stationary], [`FlagRecovery.Barrier.Walk.survival, `FlagRecovery.Barrier.Row.singular_affine]),
    (`FlagRecovery.Barrier.Passage.LeastOrbit.same_piece,
     [`FlagRecovery.Barrier.Passage.LeastOrbit.positions, `FlagRecovery.Barrier.Passage.LeastOrbit.strong, `FlagRecovery.Barrier.Passage.finite_of_loops, `FlagRecovery.Barrier.Passage.covered_by_one, `FlagRecovery.Barrier.Passage.Aligns.select, `FlagRecovery.Barrier.Passage.Aligns.ratio, `FlagRecovery.Barrier.Passage.Aligns.charge_word, `FlagRecovery.Barrier.Passage.ratio_prefix, `FlagRecovery.Barrier.Passage.thick_in_target, `FlagRecovery.Barrier.Passage.nearby_images], [`FlagRecovery.Barrier.Passage.all_directions]),
    (`FlagRecovery.Barrier.Passage.LeastOrbit.oscillation,
     [`FlagRecovery.Barrier.Passage.LeastOrbit.same_piece, `FlagRecovery.Barrier.Passage.LeastOrbit.relative, `FlagRecovery.Barrier.Passage.gain_budget, `FlagRecovery.Barrier.Passage.trip_back], [`FlagRecovery.Barrier.Passage.sustained]),
    (`FlagRecovery.Barrier.Passage.simple_response,
     [`FlagRecovery.Barrier.Passage.least_orbit, `FlagRecovery.Barrier.Passage.LeastOrbit.drift, `FlagRecovery.Barrier.Passage.LeastOrbit.tests, `FlagRecovery.Barrier.Passage.LeastOrbit.oscillation, `FlagRecovery.Barrier.Passage.NearDrift.bias, `FlagRecovery.Barrier.Passage.Descent.moments, `FlagRecovery.Barrier.Passage.fourth_by_tests], [`FlagRecovery.Barrier.Passage.first_passage]),
    (`FlagRecovery.Barrier.Passage.Extension.response,
     [`FlagRecovery.Barrier.Passage.Fourth.maximal, `FlagRecovery.Barrier.Passage.edge_split, `FlagRecovery.Barrier.Passage.joined_fourth, `FlagRecovery.Barrier.Passage.Extension.walk_est, `FlagRecovery.Barrier.Passage.Extension.logs], []),
    (`FlagRecovery.Barrier.Passage.response,
     [`FlagRecovery.Barrier.Passage.response_dim, `FlagRecovery.Barrier.Passage.extension_of_subspace, `FlagRecovery.Barrier.Passage.split_dims, `FlagRecovery.Barrier.Passage.Extension.response, `FlagRecovery.Barrier.Passage.simple_response, `FlagRecovery.Barrier.Passage.subquotient_log], [`FlagRecovery.Barrier.Passage.all_directions, `FlagRecovery.Barrier.Passage.harmonic_form]),
    (`FlagRecovery.Barrier.Passage.UpperRate.op,
     [`FlagRecovery.Barrier.Passage.control_at_rate, `FlagRecovery.Barrier.Passage.response, `FlagRecovery.Barrier.Passage.adjusted_cost, `FlagRecovery.Barrier.Passage.finite_test, `FlagRecovery.Barrier.Passage.Law.avg_center], [`FlagRecovery.Barrier.Passage.entropy_passage]),
    (`FlagRecovery.Barrier.Passage.UpperRate.sup,
     [`FlagRecovery.Barrier.Passage.Control.sup], []),
    (`FlagRecovery.Barrier.Passage.Control.window,
     [`FlagRecovery.Barrier.Passage.Control.powered, `FlagRecovery.Barrier.Passage.Control.half, `FlagRecovery.Barrier.Passage.price_to_lower, `FlagRecovery.Barrier.Passage.Fourth.all_lengths, `FlagRecovery.Barrier.Passage.Law.price_bound], [`FlagRecovery.Barrier.Passage.Control.fourth]),
    (`FlagRecovery.Barrier.Passage.one_word,
     [`FlagRecovery.Barrier.Passage.Crosses.saving, `FlagRecovery.Barrier.Passage.Control.passage, `FlagRecovery.Barrier.Passage.UpperRate.op, `FlagRecovery.Barrier.Passage.Control.window, `FlagRecovery.Barrier.Passage.live_restart], [`FlagRecovery.Barrier.Passage.first_passage]),
    (`FlagRecovery.Barrier.Passage.Stationary.saving_carrier,
     [`FlagRecovery.Barrier.Passage.Savings.crosses, `FlagRecovery.Barrier.Passage.one_word, `FlagRecovery.Barrier.Passage.weighted_rate, `FlagRecovery.Barrier.Passage.Stationary.cheap], [`FlagRecovery.Barrier.Passage.entropy_passage]),
    (`FlagRecovery.Barrier.Passage.saving_distance,
     [`FlagRecovery.Barrier.Passage.saving_observation, `FlagRecovery.Barrier.Passage.series_saving_carrier, `FlagRecovery.Barrier.Passage.Stationary.saving_carrier, `FlagRecovery.Barrier.Passage.volume_image], [`FlagRecovery.Barrier.Passage.entropy_passage]),
    (`FlagRecovery.Barrier.Passage.Control.deep,
     [`FlagRecovery.Barrier.Passage.frontier_gain, `FlagRecovery.Barrier.Passage.Control.fourth, `FlagRecovery.Barrier.Passage.Control.window, `FlagRecovery.Barrier.Passage.no_harmonic_loss, `FlagRecovery.Barrier.Passage.one_deep_step, `FlagRecovery.Barrier.Passage.depth_four], [`FlagRecovery.Barrier.Passage.Control.passage]),
    (`FlagRecovery.Barrier.Passage.op_excursions,
     [`FlagRecovery.Barrier.Passage.Excursions.negative, `FlagRecovery.Barrier.Passage.Deep.realized, `FlagRecovery.Barrier.Passage.Control.excursions_iff, `FlagRecovery.Barrier.Passage.almost_hits, `FlagRecovery.Barrier.Passage.live_mass, `FlagRecovery.Barrier.Passage.Control.deep, `FlagRecovery.Barrier.Passage.response], [`FlagRecovery.Barrier.Passage.one_word]),
    (`FlagRecovery.Barrier.Passage.fractional_depth,
     [`FlagRecovery.Barrier.Passage.fractional_control, `FlagRecovery.Barrier.Passage.UpperRate.scale, `FlagRecovery.Barrier.Passage.UpperRate.add, `FlagRecovery.Barrier.Passage.UpperRate.strict, `FlagRecovery.Barrier.Passage.volume_ratio, `FlagRecovery.Barrier.Passage.Control.deep], []),
    (`FlagRecovery.Barrier.Passage.adjacent_cover,
     [`FlagRecovery.Barrier.Passage.both_tube, `FlagRecovery.Barrier.Passage.cap_project, `FlagRecovery.Barrier.Passage.grid_price], [`FlagRecovery.Barrier.Passage.cover_by_forms]),
    (`FlagRecovery.Barrier.Passage.FractionalSavings.uniform_carrier,
     [`FlagRecovery.Barrier.Passage.Stationary.priced_stop, `FlagRecovery.Barrier.Passage.Stationary.small_gauge, `FlagRecovery.Barrier.Passage.fractional_depth, `FlagRecovery.Barrier.Passage.balance, `FlagRecovery.Barrier.Passage.adjacent_gap, `FlagRecovery.Barrier.Passage.adjacent_cover, `FlagRecovery.Barrier.Passage.priced_image, `FlagRecovery.Barrier.Passage.gauge_null, `FlagRecovery.Barrier.Passage.SmallGauge.carrier, `FlagRecovery.Barrier.Passage.form_nontrivial], [`FlagRecovery.Barrier.Passage.Stationary.null_carrier]),
    (`FlagRecovery.Barrier.Passage.strict_carrier,
     [`FlagRecovery.Barrier.Passage.UpperRate.any_barrier, `FlagRecovery.Barrier.Passage.fixed_balance, `FlagRecovery.Barrier.Passage.Stationary.small_gauge], []),
    (`FlagRecovery.Barrier.Passage.ObservedSavings.deep,
     [`FlagRecovery.Barrier.Passage.observed_ratio, `FlagRecovery.Barrier.Passage.signal_weight, `FlagRecovery.Barrier.Passage.observed_control, `FlagRecovery.Barrier.Passage.conditional_chain, `FlagRecovery.Barrier.Passage.UpperRate.wordSum, `FlagRecovery.Barrier.Passage.scalar_rate], []),
    (`FlagRecovery.Barrier.Passage.ObservedSavings.common,
     [`FlagRecovery.Barrier.Passage.ObservedSavings.deep, `FlagRecovery.Barrier.Passage.JointStationary.uniform, `FlagRecovery.Barrier.Passage.JointStationary.stop, `FlagRecovery.Barrier.Passage.Screen.combine, `FlagRecovery.Barrier.Passage.conditional_sum, `FlagRecovery.Barrier.Passage.UniformContent.common, `FlagRecovery.Barrier.Passage.UniformContent.compact, `FlagRecovery.Barrier.Passage.gauge_null], [`FlagRecovery.Barrier.Passage.FractionalSavings.uniform_carrier]),
    (`FlagRecovery.Barrier.Passage.JointStationary.strict,
     [`FlagRecovery.Barrier.Passage.UpperRate.any_barrier, `FlagRecovery.Barrier.Passage.JointStationary.uniform], []),
    (`FlagRecovery.Barrier.Passage.conditional_series,
     [`FlagRecovery.Barrier.Passage.marked_series, `FlagRecovery.Barrier.Passage.CommonNullSet.conditional, `FlagRecovery.Barrier.Passage.ObservedSavings.common, `FlagRecovery.Barrier.Passage.joint_stationary], []),
    (`FlagRecovery.Barrier.Passage.average_limit,
     [`FlagRecovery.Barrier.Passage.decaying_cylinders, `FlagRecovery.Barrier.Passage.UpperRate.cylinder_fourth, `FlagRecovery.Barrier.Passage.Law.avg_reverse, `FlagRecovery.Barrier.Passage.eventual_upper, `FlagRecovery.Barrier.Passage.cylinder_increment], [`FlagRecovery.Barrier.Passage.UpperRate.any_barrier]),
    (`FlagRecovery.Barrier.Passage.average_gauge,
     [`FlagRecovery.Barrier.Passage.convergent_gauge, `FlagRecovery.Barrier.Passage.Converges.stationary, `FlagRecovery.Barrier.Passage.average_limit, `FlagRecovery.Barrier.Passage.FractionalSavings.uniform_carrier, `FlagRecovery.Barrier.Passage.invariant_ae], [`FlagRecovery.Barrier.Passage.series_saving_carrier]),
    (`FlagRecovery.Barrier.Passage.average_conditional,
     [`FlagRecovery.Barrier.Passage.convergent_marks, `FlagRecovery.Barrier.Passage.Converges.joint, `FlagRecovery.Barrier.Passage.average_limit, `FlagRecovery.Barrier.Passage.ObservedSavings.common, `FlagRecovery.Barrier.Passage.CommonNullSet.conditional, `FlagRecovery.Barrier.Passage.invariant_ae], [`FlagRecovery.Barrier.Passage.conditional_series]),
    (`FlagRecovery.Barrier.Passage.modulus_parts,
     [`FlagRecovery.Barrier.Passage.ModulusOn.null, `FlagRecovery.Barrier.Passage.gauge_spend, `FlagRecovery.Barrier.Passage.wave_spend, `FlagRecovery.Barrier.Passage.wave_increment, `FlagRecovery.Barrier.Passage.wave_ratio, `FlagRecovery.Barrier.Passage.modulus_mesh], [`FlagRecovery.Barrier.Passage.holder_parts]),
    (`FlagRecovery.Barrier.Passage.average_observation,
     [`FlagRecovery.Barrier.Passage.holder_gauge, `FlagRecovery.Barrier.Passage.average_gauge, `FlagRecovery.Barrier.Passage.modulus_parts], [`FlagRecovery.Barrier.Passage.series_saving_carrier]),
    (`FlagRecovery.Barrier.Passage.conditional_observation,
     [`FlagRecovery.Barrier.Passage.holder_gauge, `FlagRecovery.Barrier.Passage.average_conditional, `FlagRecovery.Barrier.Passage.modulus_parts, `FlagRecovery.Barrier.Passage.CommonNullSet.conditional], [`FlagRecovery.Barrier.Passage.conditional_series]),
    (`FlagRecovery.Barrier.Passage.euclidean_volume,
     [`FlagRecovery.Barrier.Passage.pull_compare, `FlagRecovery.Barrier.Passage.axial_exact, `FlagRecovery.Barrier.Passage.remove_clip, `FlagRecovery.Barrier.Passage.stretch_bound, `FlagRecovery.Barrier.Passage.switch_affine, `FlagRecovery.Barrier.Passage.evaluation_bound, `FlagRecovery.Barrier.Passage.coordinate_volume, `FlagRecovery.Barrier.Passage.principal_norm], []),
    (`FlagRecovery.Barrier.Passage.singular_test,
     [`FlagRecovery.Barrier.Passage.euclidean_volume, `FlagRecovery.Barrier.Passage.singular_cost, `FlagRecovery.Barrier.Passage.pull_cylinder, `FlagRecovery.Barrier.Passage.volume_rate], []),
    (`FlagRecovery.Barrier.Passage.SingularSavings.carrier,
     [`FlagRecovery.Barrier.Passage.singular_test, `FlagRecovery.Barrier.Passage.FractionalSavings.uniform_carrier, `FlagRecovery.Barrier.Passage.euclidean_volume], []),
    (`FlagRecovery.Barrier.Passage.visible_series,
     [`FlagRecovery.Barrier.Passage.VisibleSavings.common, `FlagRecovery.Barrier.Passage.visible_test, `FlagRecovery.Barrier.Passage.first_rate, `FlagRecovery.Barrier.Passage.one_volume, `FlagRecovery.Barrier.Passage.CommonNullSet.conditional, `FlagRecovery.Barrier.Passage.average_limit, `FlagRecovery.Barrier.Passage.Converges.joint, `FlagRecovery.Barrier.Passage.ObservedSavings.deep, `FlagRecovery.Barrier.Passage.euclidean_volume], [`FlagRecovery.Barrier.Passage.conditional_series]),
    (`FlagRecovery.Barrier.Passage.Control.interval_moment,
     [`FlagRecovery.Barrier.Passage.Fourth.maximal, `FlagRecovery.Barrier.Passage.edge_sub, `FlagRecovery.Barrier.Passage.fourth_to_first, `FlagRecovery.Barrier.Passage.Control.fourth], []),
    (`FlagRecovery.Barrier.Passage.logarithm_window,
     [`FlagRecovery.Barrier.Passage.positive_error, `FlagRecovery.Barrier.Passage.UpperRate.realized, `FlagRecovery.Barrier.Passage.Control.on_blocks, `FlagRecovery.Barrier.Passage.whole_window, `FlagRecovery.Barrier.Passage.all_intervals], [`FlagRecovery.Barrier.Passage.Control.deep]),
    (`FlagRecovery.Barrier.Passage.singular_window,
     [`FlagRecovery.Barrier.Passage.volume_window, `FlagRecovery.Barrier.Passage.euclidean_volume, `FlagRecovery.Barrier.Passage.WindowRate.sub, `FlagRecovery.Barrier.Passage.logarithm_window, `FlagRecovery.Barrier.Passage.singular_difference], []),
    (`FlagRecovery.Barrier.Passage.WindowRate.limit,
     [], []),
    (`FlagRecovery.Barrier.Passage.joint_excursions,
     [`FlagRecovery.Barrier.Passage.joint_control, `FlagRecovery.Barrier.Passage.UpperRate.sum_terms, `FlagRecovery.Barrier.Passage.UpperRate.max_terms, `FlagRecovery.Barrier.Passage.UpperRate.sup, `FlagRecovery.Barrier.Passage.Control.excursions_iff, `FlagRecovery.Barrier.Passage.response], []),
    (`FlagRecovery.Barrier.Passage.joint_window,
     [`FlagRecovery.Barrier.Passage.joint_control, `FlagRecovery.Barrier.Passage.positive_error, `FlagRecovery.Barrier.Passage.UpperRate.realized, `FlagRecovery.Barrier.Passage.all_intervals], [`FlagRecovery.Barrier.Passage.Control.deep]),
    (`FlagRecovery.Barrier.Passage.complex_small_power,
     [`FlagRecovery.Barrier.Passage.complexMatrix_power_limit, `FlagRecovery.Barrier.Passage.complexMatrix_embedding, `FlagRecovery.Barrier.Passage.spectral_small_power], []),
    (`FlagRecovery.Barrier.Passage.contracting_spectral,
     [`FlagRecovery.Barrier.Passage.complex_small_power, `FlagRecovery.Barrier.Passage.prod_copies, `FlagRecovery.Barrier.Passage.prod_append], []),
    (`FlagRecovery.Barrier.Passage.zero_growth_criterion,
     [`FlagRecovery.Barrier.Passage.finite_word_criterion, `FlagRecovery.Barrier.Passage.binary_growth, `FlagRecovery.Barrier.Passage.logarithm_window, `FlagRecovery.Barrier.Passage.op_excursions, `FlagRecovery.Barrier.Passage.logLower_of_hits, `FlagRecovery.Barrier.Passage.normLower_of_hits, `FlagRecovery.Barrier.Passage.contracting_spectral, `FlagRecovery.Barrier.Passage.complex_small_power, `FlagRecovery.Barrier.Passage.prod_copies], []),
    (`FlagRecovery.Barrier.Passage.recurrent_unit_iff,
     [`FlagRecovery.Barrier.Passage.unit_visits_force, `FlagRecovery.Barrier.Passage.logarithm_window, `FlagRecovery.Barrier.Passage.op_excursions, `FlagRecovery.Barrier.Passage.normLower_of_hits], []),
    (`FlagRecovery.Barrier.Passage.negative_drift,
     [`FlagRecovery.Barrier.Passage.binary_growth, `FlagRecovery.Barrier.Passage.scale_sublinear], []),
    (`FlagRecovery.Barrier.Passage.positive_drift,
     [`FlagRecovery.Barrier.Passage.binary_growth, `FlagRecovery.Barrier.Passage.scale_sublinear], []),
    (`FlagRecovery.Barrier.Passage.joint_spectral_eventually,
     [`FlagRecovery.Barrier.Passage.log_gelfand_real, `FlagRecovery.Barrier.Passage.log_gelfand_complex, `FlagRecovery.Barrier.Passage.prod_copies], []),
    (`FlagRecovery.Barrier.Passage.joint_spectral_words,
     [`FlagRecovery.Barrier.Passage.joint_spectral_eventually, `FlagRecovery.Barrier.Passage.logRadius_le_log_norm], []),
    (`FlagRecovery.Barrier.Passage.joint_spectral_excursions,
     [`FlagRecovery.Barrier.Passage.joint_spectral_words, `FlagRecovery.Barrier.Passage.joint_excursions, `FlagRecovery.Barrier.Passage.log_gelfand_complex, `FlagRecovery.Barrier.Passage.joint_spectral_eventually, `FlagRecovery.Barrier.Passage.logRadius_le_log_norm], []),
    (`Renewal.Blocks.separator,
      [`Renewal.bijective_run, `Renewal.Blocks.return_finite, `Renewal.Blocks.return_limit, `Renewal.Blocks.raw_identity, `Renewal.Blocks.raw_le, `Renewal.Blocks.raw_eq_iff, `Renewal.Blocks.raw_loss], []),
    (`Renewal.Blocks.return_finite,
      [`Renewal.merged_finite, `Renewal.Blocks.law_finite, `Renewal.Blocks.duration_real, `Renewal.price, `Renewal.head_emit], []),
    (`Renewal.Blocks.return_positive,
      [`Renewal.merged_positive, `Renewal.merged_atom, `Renewal.Blocks.law_positive, `Renewal.Blocks.mass_pos], []),
    (`Renewal.Blocks.return_atom,
      [`Renewal.merged_atom, `Renewal.mergeLaw], []),
    (`Renewal.Blocks.return_clock,
      [`Renewal.merged_position, `Renewal.Blocks.clock, `Renewal.Blocks.burden, `Renewal.convert_both, `Renewal.decode], []),
    (`Renewal.Blocks.raw_identity,
      [`Renewal.Blocks.raw_limit, `Renewal.Blocks.return_clock, `Renewal.Blocks.return_limit, `Renewal.Blocks.carry, `Renewal.Blocks.raw_finite, `Renewal.rate_limit], [`Renewal.free_rate]),
    (`Renewal.rate_limit,
      [`Renewal.product_subadditive, `Renewal.draw_append, `Renewal.Report.both_cost], []),
    (`Renewal.merged_position,
      [`Renewal.observed, `Renewal.draw_map, `Renewal.embed_product, `Renewal.H_product], []),
    (`Renewal.Blocks.raw_eq_iff,
      [`Renewal.Blocks.raw_identity, `Renewal.free_rate_iff, `Renewal.free_entropy, `Renewal.collision_loss, `Renewal.charge_pos], []),
    (`Renewal.Blocks.raw_loss,
      [`Renewal.Blocks.raw_identity, `Renewal.collision_loss, `Renewal.rate_le_slope, `Renewal.collision_head, `Renewal.charge_pos], [`Renewal.free_rate]),
    (`Renewal.collision_head,
      [`Renewal.visible_loss, `Renewal.charge_scale, `Renewal.probability_cons, `Renewal.uncertainty_monotone, `Renewal.Report.pair_lower], []),
    (`Renewal.slope_decreases,
      [`Renewal.Report.predict_post, `Renewal.Report.both_cost, `Renewal.marked_cost, `Renewal.draw_append], []),
    (`Renewal.uncertainty_limit,
      [`Renewal.slope_limit, `Renewal.rate_le_slope, `Renewal.slope_le_mean, `Renewal.slope_decreases], []),
    (`Renewal.Blocks.return_window,
      [`Renewal.collision_window, `Renewal.collision_head], [`Renewal.rate_le_slope]),
    (`Renewal.Blocks.raw_regroup,
      [`Renewal.every_loss, `Renewal.one_entropy, `Renewal.excess_monotone, `Renewal.Blocks.raw_identity], []),
    (`Renewal.Blocks.raw_eq_injective,
      [`Renewal.Blocks.raw_eq_iff, `Renewal.all_lengths_iff, `Renewal.distinguish, `Renewal.interchange], []),
    (`Renewal.different_lengths_loss,
      [`Renewal.interchange, `Renewal.distinguish, `Renewal.charge_equal, `Renewal.collision_loss, `Renewal.probability_append], []),
    (`Renewal.commuting_loss,
      [`Renewal.charge_equal, `Renewal.collision_loss, `Renewal.probability_append], []),
    (`Renewal.Blocks.separator_mismatch,
      [`Renewal.Blocks.raw_preserving, `Renewal.draw_take, `Renewal.merged_position, `Renewal.suffixes_iff, `Renewal.suffix_lengths, `Renewal.convert_both, `Renewal.price], [`Renewal.Blocks.burden]),
    (`Renewal.Blocks.separator_clock,
      [`Renewal.Blocks.separator_mismatch, `Renewal.Blocks.fluctuation, `Renewal.Blocks.first_moment, `Renewal.Blocks.square_moment], []),
    (`Renewal.bijective_run_iff,
      [`Renewal.bijective_run, `Renewal.bijective_branch], []),
    (`Renewal.Report.compare_increments,
      [`Renewal.Report.predict_post, `Renewal.Report.equivalent_cost], []),
    (`Renewal.Window.translate,
      [`Renewal.Report.compare_increments, `Renewal.Window.frame_step, `Renewal.Window.frame_coarse, `Renewal.draw_append, `Renewal.Report.both_cost], [`Renewal.marked_cost]),
    (`Renewal.Window.chain,
      [`Renewal.Window.d, `Renewal.Window.view, `Renewal.draw_cost, `Renewal.H_product], [`Renewal.marked_cost]),
    (`Renewal.Window.pack,
      [`Renewal.Window.chain, `Renewal.Window.translate, `Renewal.Window.nonneg], [`Renewal.slope_decreases]),
    (`Renewal.Window.local_le,
      [`Renewal.Window.pack, `Renewal.product_subadditive], [`Renewal.rate_le_slope]),
    (`Renewal.Window.loss_sup,
      [`Renewal.Window.loss_lub, `Renewal.Window.local_le, `Renewal.Window.chain, `Renewal.rate_limit], [`Renewal.slope_decreases, `Renewal.uncertainty_limit]),
    (`Renewal.Window.collision_local,
      [`Renewal.Window.first_difference, `Renewal.Report.pair_lower, `Renewal.Window.view_finite], [`Renewal.marked_cost]),
    (`Renewal.Window.collision_window,
      [`Renewal.Window.collision_local, `Renewal.Window.pack], [`Renewal.collision_window, `Renewal.rate_le_slope]),
    (`Renewal.Window.collision_loss,
      [`Renewal.Window.collision_local, `Renewal.Window.local_le], [`Renewal.collision_loss, `Renewal.marked_cost]),
    (`Renewal.Window.free_rate_iff,
      [`Renewal.Window.collision_loss, `Renewal.Window.entropy_at_length, `Renewal.Window.positive_words, `Renewal.charge_pos], [`Renewal.free_rate_iff, `Renewal.slope_decreases]),
    (`Renewal.Window.semigroup,
      [`Renewal.Window.product_eq, `Renewal.Window.faithful, `Renewal.Window.act_value, `Renewal.Window.loss_sup, `Renewal.Window.free_rate_iff, `Renewal.Window.collision_loss, `Renewal.Window.collision_window], [`Renewal.slope_decreases, `Renewal.bijective_run]),
    (`Renewal.Window.view_value,
      [`Renewal.Window.view_eq, `Renewal.Window.faithful], []),
    (`Renewal.Window.value_cons,
      [`Renewal.Window.value], []),
    (`Renewal.Window.injective_iff,
      [`Renewal.Window.full_support_iff, `Renewal.all_lengths_iff], [`Renewal.free_rate_iff]),
    (`Renewal.Window.different_lengths_loss,
      [`Renewal.Window.collision_loss, `Renewal.interchange, `Renewal.distinguish, `Renewal.charge_equal], [`Renewal.different_lengths_loss]),
    (`Renewal.Window.commuting_loss,
      [`Renewal.Window.collision_loss, `Renewal.probability_append, `Renewal.charge_equal], [`Renewal.commuting_loss]),
    (`Renewal.Window.residual_prefix,
      [`Renewal.Window.entropy_at_length, `Renewal.residual_lower], [`Renewal.collision_loss]),
    (`Renewal.Window.fixed_block,
      [`Renewal.Window.entropy_at_length, `Renewal.Window.collision_loss, `Renewal.residual_lower, `Renewal.excess_monotone], [`Renewal.collision_loss])]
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

#check FlagRecovery.Barrier.Passage.all_directions
#check FlagRecovery.Barrier.Passage.positive_block
#check FlagRecovery.Barrier.Passage.first_passage
#check FlagRecovery.Barrier.Passage.harmonic_form
#check FlagRecovery.Barrier.Passage.rigidity
#check FlagRecovery.Barrier.Passage.noncompact_passage
#check FlagRecovery.Barrier.Passage.twoSided_iff
#check FlagRecovery.Barrier.Passage.elliptic_obstruction
#check FlagRecovery.Barrier.Passage.rate_rescale
#check FlagRecovery.Barrier.Passage.exponential_passage
#check FlagRecovery.Barrier.Passage.entropy_passage
#check FlagRecovery.Barrier.Passage.cover_by_forms
#check FlagRecovery.Barrier.Passage.stopped_cover
#check FlagRecovery.Barrier.Passage.Cheap.carrier
#check FlagRecovery.Barrier.Passage.Stationary.cheap
#check FlagRecovery.Barrier.Passage.Stationary.null_carrier
#check FlagRecovery.Barrier.Passage.series_carrier
#check FlagRecovery.Barrier.Passage.holder_parts
#check FlagRecovery.Barrier.Passage.singular_observation
#check FlagRecovery.Barrier.Passage.singular_distance
#check FlagRecovery.Barrier.Passage.LeastOrbit.same_piece
#check FlagRecovery.Barrier.Passage.LeastOrbit.oscillation
#check FlagRecovery.Barrier.Passage.simple_response
#check FlagRecovery.Barrier.Passage.Extension.response
#check FlagRecovery.Barrier.Passage.response
#check FlagRecovery.Barrier.Passage.UpperRate.op
#check FlagRecovery.Barrier.Passage.UpperRate.sup
#check FlagRecovery.Barrier.Passage.Control.window
#check FlagRecovery.Barrier.Passage.one_word
#check FlagRecovery.Barrier.Passage.Stationary.saving_carrier
#check FlagRecovery.Barrier.Passage.saving_distance
#check FlagRecovery.Barrier.Passage.Control.deep
#check FlagRecovery.Barrier.Passage.op_excursions
#check FlagRecovery.Barrier.Passage.fractional_depth
#check FlagRecovery.Barrier.Passage.adjacent_cover
#check FlagRecovery.Barrier.Passage.FractionalSavings.uniform_carrier
#check FlagRecovery.Barrier.Passage.strict_carrier
#check FlagRecovery.Barrier.Passage.ObservedSavings.deep
#check FlagRecovery.Barrier.Passage.ObservedSavings.common
#check FlagRecovery.Barrier.Passage.JointStationary.strict
#check FlagRecovery.Barrier.Passage.conditional_series
#check FlagRecovery.Barrier.Passage.average_limit
#check FlagRecovery.Barrier.Passage.average_gauge
#check FlagRecovery.Barrier.Passage.average_conditional
#check FlagRecovery.Barrier.Passage.modulus_parts
#check FlagRecovery.Barrier.Passage.average_observation
#check FlagRecovery.Barrier.Passage.conditional_observation
#check FlagRecovery.Barrier.Passage.euclidean_volume
#check FlagRecovery.Barrier.Passage.singular_test
#check FlagRecovery.Barrier.Passage.SingularSavings.carrier
#check FlagRecovery.Barrier.Passage.visible_series
#print axioms FlagRecovery.Barrier.Passage.visible_series
#check FlagRecovery.Barrier.Passage.Control.interval_moment
#check FlagRecovery.Barrier.Passage.logarithm_window
#check FlagRecovery.Barrier.Passage.singular_window
#check FlagRecovery.Barrier.Passage.WindowRate.limit
#check FlagRecovery.Barrier.Passage.joint_excursions
#check FlagRecovery.Barrier.Passage.joint_window
#print FlagRecovery.Barrier.Passage.Law
#print FlagRecovery.Barrier.Passage.Law.entropy
#print FlagRecovery.Barrier.Passage.prodOp
#print FlagRecovery.Barrier.Passage.opChain
#print FlagRecovery.Barrier.Passage.logmean
#print FlagRecovery.Barrier.Passage.exponent
#print FlagRecovery.Barrier.Passage.rescale
#print FlagRecovery.Barrier.Passage.StrongAction
#print FlagRecovery.Barrier.Irreducible.Strong
#print FlagRecovery.Barrier.Passage.Elliptic
#print FlagRecovery.Barrier.Passage.TwoSided
#print FlagRecovery.Barrier.Passage.BelowOrCritical
#print FlagRecovery.Barrier.Passage.Form
#print FlagRecovery.Barrier.Passage.pull
#print FlagRecovery.Barrier.Passage.Stationary
#print FlagRecovery.Barrier.Passage.law
#print FlagRecovery.Barrier.Address.iid
#print FlagRecovery.Barrier.Address.coded
#print FlagRecovery.Barrier.Passage.SimpleAction
#print FlagRecovery.Barrier.Passage.LeastOrbit
#print FlagRecovery.Barrier.Passage.logOp
#print FlagRecovery.Barrier.Passage.Fourth
#print FlagRecovery.Barrier.Passage.Control
#print FlagRecovery.Barrier.Passage.UpperRate
#print FlagRecovery.Barrier.Passage.replaceLaw
#print FlagRecovery.Barrier.Passage.Crosses
#print FlagRecovery.Barrier.Passage.Deep
#print FlagRecovery.Barrier.Passage.wave
#print FlagRecovery.Barrier.Passage.Excursions
#print FlagRecovery.Barrier.Passage.cylinder
#print FlagRecovery.Barrier.Passage.Savings
#print FlagRecovery.Barrier.Passage.fractionalRate
#print FlagRecovery.Barrier.Passage.exteriorCost
#print FlagRecovery.Barrier.Passage.FractionalSavings
#print FlagRecovery.Barrier.Passage.gauge
#print FlagRecovery.Barrier.Passage.rowMass
#print FlagRecovery.Barrier.Passage.conditionalWeight
#print FlagRecovery.Barrier.Passage.conditionalWord
#print FlagRecovery.Barrier.Passage.conditionalEntropy
#print FlagRecovery.Barrier.Passage.observedRate
#print FlagRecovery.Barrier.Passage.ObservedSavings
#print FlagRecovery.Barrier.Passage.JointStationary
#print FlagRecovery.Barrier.Passage.CommonNullSet
#print FlagRecovery.Barrier.Passage.Converges
#print FlagRecovery.Barrier.Passage.jointSeries
#print FlagRecovery.Barrier.Passage.ModulusOn
#print FlagRecovery.Barrier.Passage.singularProduct
#print FlagRecovery.Barrier.Passage.singularCost
#print FlagRecovery.Barrier.Passage.volumeRate
#print FlagRecovery.Barrier.Passage.singularRate
#print FlagRecovery.Barrier.Passage.SingularSavings
#print FlagRecovery.Barrier.Passage.VisibleSavings
#print FlagRecovery.Barrier.Passage.WindowRate
#print FlagRecovery.Barrier.Passage.jointCost
#print FlagRecovery.Barrier.Passage.jointRate

#print FlagRecovery.Barrier.Passage.complexMatrix
#print FlagRecovery.Barrier.Passage.iteratedScale
#print FlagRecovery.Barrier.Passage.normLower
#print FlagRecovery.Barrier.Passage.logLower
#print FlagRecovery.Barrier.Passage.logRadius
#check FlagRecovery.Barrier.Passage.complex_small_power
#check FlagRecovery.Barrier.Passage.contracting_spectral
#check FlagRecovery.Barrier.Passage.zero_growth_criterion
#print axioms FlagRecovery.Barrier.Passage.zero_growth_criterion
#check FlagRecovery.Barrier.Passage.recurrent_unit_iff
#check FlagRecovery.Barrier.Passage.negative_drift
#check FlagRecovery.Barrier.Passage.positive_drift
#check FlagRecovery.Barrier.Passage.joint_spectral_eventually
#check FlagRecovery.Barrier.Passage.joint_spectral_words
#check FlagRecovery.Barrier.Passage.joint_spectral_excursions
#print axioms FlagRecovery.Barrier.Passage.joint_spectral_excursions

#check Renewal.Blocks.separator
#print axioms Renewal.Blocks.separator
#check Renewal.Blocks.return_finite
#check Renewal.Blocks.return_positive
#check Renewal.Blocks.return_atom
#check Renewal.Blocks.return_clock
#check Renewal.Blocks.raw_identity
#check Renewal.rate_limit
#check Renewal.merged_position
#check Renewal.Blocks.raw_eq_iff
#check Renewal.Blocks.raw_loss
#check Renewal.collision_head
#check Renewal.slope_decreases
#check Renewal.uncertainty_limit
#check Renewal.Blocks.return_window
#check Renewal.Blocks.raw_regroup
#check Renewal.Blocks.raw_eq_injective
#check Renewal.different_lengths_loss
#check Renewal.commuting_loss
#check Renewal.Blocks.separator_mismatch
#check Renewal.Blocks.separator_clock
#check Renewal.bijective_run_iff
#print Renewal.Blocks
#print Renewal.Blocks.raw
#print Renewal.Blocks.law
#print Renewal.Blocks.mass
#print Renewal.Blocks.chance
#print Renewal.alphabet
#print Renewal.run
#print Renewal.branch
#print Renewal.Merged
#print Renewal.mergeLaw
#print Renewal.Blocks.returns
#print Renewal.draw
#print Renewal.probability
#print Renewal.positionBits
#print Renewal.rateBits
#print Renewal.letterH
#print Renewal.bits
#print Renewal.binary
#print Renewal.charge
#print Renewal.FreeAtLengths
#print Renewal.headUncertainty

#check Renewal.Report.compare_increments
#check Renewal.Window.translate
#check Renewal.Window.chain
#check Renewal.Window.pack
#check Renewal.Window.local_le
#check Renewal.Window.loss_sup
#check Renewal.Window.collision_local
#check Renewal.Window.collision_window
#check Renewal.Window.collision_loss
#check Renewal.Window.free_rate_iff
#check Renewal.Window.semigroup
#print axioms Renewal.Window.semigroup
#check Renewal.Window.view_value
#check Renewal.Window.value_cons
#check Renewal.Window.injective_iff
#check Renewal.Window.different_lengths_loss
#check Renewal.Window.commuting_loss
#check Renewal.Window.residual_prefix
#check Renewal.Window.fixed_block
#print axioms Renewal.Window.fixed_block
#print Renewal.Window.view
#print Renewal.Window.d
#print Renewal.Window.FreeOnSupport
#print Renewal.Window.value
#print Renewal.Window.left
#print Renewal.Window.productBits
