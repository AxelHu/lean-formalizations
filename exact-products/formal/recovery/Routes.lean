import IndependentLetters
import ReadingLimits
import OneStepDecoding
import RelativeDecoding
import PosteriorUpdates
import WordRates
import ProductRates
import CostComparison
import ConditionalPairs
import SharedMotion
import ProductContraction
import BinaryExperiments
import LossyObservations
import ResidualTests
import EntropyPolygon
import FiniteRows
import PairEnsembles
import PosteriorDensities
import PosteriorPolygon
import PredictionDepth
import ClippedRows
import FiniteError
import PrefixTransport
import PosteriorConcentration
import ReadableTests
import LateObservations
import TailInformation
import BoundaryCriteria
import ConditionalEntropy
import WalkInformation
import DivergenceProbes
import FibreComparison
import MaskReferences
import MaskedProducts
import BranchInformation
import AdaptiveReading
import StoppedPredictions
import StoppedProducts
import CompactActions
import DiameterMoments
import ErasureIntervals
import SelectionRule
import SelectedLocations
import ExactThinning
import VisibleTape
import FairLetters
import ErasurePrices
import DisplayedPrefixes
import SimultaneousGains
import ResolutionWords
import ResolutionReader
import CommonWitnesses
import OptimalRecords
import ConditionalGains
import RelativeChannels
import RandomProducts
import EssentialRank
import GrowthRates
import InfiniteObservations
import Forecasts
import Agreement
import MinimumRankReading
import ConditionalAtoms
import AffineClassification
import ReverseInformation
import AtomicInverses
import RankIntercept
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
  let targets : List Name := [`IndependentLetters, `ReadingLimits, `OneStepDecoding, `RelativeDecoding, `PosteriorUpdates, `WordRates, `ProductRates, `CostComparison, `ConditionalPairs, `SharedMotion, `ProductContraction, `BinaryExperiments, `LossyObservations, `ResidualTests, `EntropyPolygon, `FiniteRows, `PairEnsembles, `PosteriorDensities, `PosteriorPolygon, `PredictionDepth, `ClippedRows, `FiniteError, `PrefixTransport, `PosteriorConcentration, `ReadableTests, `LateObservations, `TailInformation, `BoundaryCriteria, `ConditionalEntropy, `WalkInformation, `DivergenceProbes, `FibreComparison, `MaskReferences, `MaskedProducts, `BranchInformation, `AdaptiveReading, `StoppedPredictions, `StoppedProducts, `CompactActions, `DiameterMoments, `ErasureIntervals, `SelectionRule, `SelectedLocations, `ExactThinning, `VisibleTape, `FairLetters, `ErasurePrices, `DisplayedPrefixes, `SimultaneousGains, `ResolutionWords, `ResolutionReader, `CommonWitnesses, `OptimalRecords, `ConditionalGains, `RelativeChannels, `RandomProducts, `EssentialRank, `GrowthRates, `InfiniteObservations, `Forecasts, `Agreement, `MinimumRankReading, `ConditionalAtoms, `AffineClassification, `ReverseInformation, `AtomicInverses, `RankIntercept]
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
    (`FlagRecovery.Decoder.decoder_iff,
     [`FlagRecovery.Decoder.decode, `FlagRecovery.Decoder.decode_prediction, `FlagRecovery.Decoder.limit_prediction, `FlagRecovery.Decoder.read_dirac, `FlagRecovery.Decoder.ext_records, `FlagRecovery.Decoder.same_info], []),
    (`FlagRecovery.Decoder.Step.independence,
     [`FlagRecovery.Decoder.Step.cylinder, `FlagRecovery.Decoder.Step.prepend, `FlagRecovery.Decoder.Fresh.transfer, `FlagRecovery.Decoder.Predicted.rectangle, `FlagRecovery.Decoder.ext_cylinders], []),
    (`FlagRecovery.Decoder.Step.recovery_iff,
     [`FlagRecovery.Decoder.Step.independence, `FlagRecovery.Decoder.decode_prediction, `FlagRecovery.Decoder.same_info], []),
    (`FlagRecovery.Decoder.Boundary.one_letter,
     [`FlagRecovery.Decoder.Boundary.step, `FlagRecovery.Decoder.fresh_seed, `FlagRecovery.Decoder.seed_law, `FlagRecovery.Decoder.Step.relative_iff, `FlagRecovery.Decoder.Step.independence, `FlagRecovery.Decoder.given_gap], []),
    (`FlagRecovery.Decoder.Boundary.point_mass,
     [`FlagRecovery.Decoder.Boundary.one_letter, `FlagRecovery.Decoder.dirac_iff, `FlagRecovery.Decoder.posterior_reading], []),
    (`FlagRecovery.Decoder.Boundary.intrinsic,
     [`FlagRecovery.Decoder.Boundary.one_letter, `FlagRecovery.Decoder.remove_seed], []),
    (`FlagRecovery.Decoder.word_info,
     [`FlagRecovery.Decoder.relative_pair, `FlagRecovery.Decoder.relative_embedding, `FlagRecovery.Decoder.Record.next_law, `FlagRecovery.Decoder.Record.transfer, `FlagRecovery.Decoder.pull_cost], []),
    (`FlagRecovery.Decoder.Chart.prefix_info,
     [`FlagRecovery.Decoder.word_info, `FlagRecovery.Decoder.Chart.record, `FlagRecovery.Decoder.fresh_seed, `FlagRecovery.Barrier.Address.iid_prepend], []),
    (`FlagRecovery.Decoder.product_information,
     [`FlagRecovery.Decoder.split_seed, `FlagRecovery.Decoder.split_iid, `FlagRecovery.Decoder.statistic_of_tail, `FlagRecovery.Decoder.merged_tail, `FlagRecovery.Decoder.independent_tail, `FlagRecovery.Decoder.statistic_cost], []),
    (`FlagRecovery.Decoder.Chart.position_info,
     [`FlagRecovery.Decoder.equivariant_word, `FlagRecovery.Decoder.position_step, `FlagRecovery.Decoder.Chart.exact, `FlagRecovery.Decoder.Chart.prefix_info, `FlagRecovery.Decoder.product_information], []),
    (`FlagRecovery.Decoder.Step.zero_test,
     [`FlagRecovery.Decoder.Step.independence, `FlagRecovery.Decoder.decode_prediction, `FlagRecovery.Decoder.sufficient_of_reading], [`FlagRecovery.Decoder.Step.recovery_iff]),
    (`FlagRecovery.Decoder.Chart.recover,
     [`FlagRecovery.Decoder.Step.zero_test, `FlagRecovery.Decoder.dirac_iff, `FlagRecovery.Decoder.Chart.refineStep, `FlagRecovery.Decoder.fresh_seed], []),
    (`FlagRecovery.Decoder.product_excess,
     [`FlagRecovery.Decoder.split_seed, `FlagRecovery.Decoder.independent_tail, `FlagRecovery.Decoder.PairCost.keep_statistic, `FlagRecovery.Decoder.PairCost.retain_cost, `FlagRecovery.Decoder.PairCost.turn_around, `FlagRecovery.Decoder.pull_cost, `FlagRecovery.Decoder.equivariant_word], [`FlagRecovery.Decoder.product_information]),
    (`FlagRecovery.Decoder.Chart.residual,
     [`FlagRecovery.Decoder.product_excess, `FlagRecovery.Decoder.Chart.adjoin, `FlagRecovery.Decoder.PairCost.prefix_excess, `FlagRecovery.Decoder.word_info], [`FlagRecovery.Decoder.Chart.position_info]),
    (`FlagRecovery.Decoder.Chart.exact_test,
     [`FlagRecovery.Decoder.Chart.residual, `FlagRecovery.Decoder.Chart.recover, `FlagRecovery.Decoder.PairCost.keep_statistic, `FlagRecovery.Barrier.Address.iid_prepend], [`FlagRecovery.Decoder.Boundary.one_letter, `FlagRecovery.Decoder.Chart.position_info]),
    (`FlagRecovery.Decoder.PairCost.cross_bound,
     [`FlagRecovery.Decoder.PairCost.tilt_both, `FlagRecovery.Decoder.PairCost.variation, `FlagRecovery.Decoder.PairCost.centred, `FlagRecovery.Decoder.PairCost.two_densities, `FlagRecovery.Decoder.PairCost.rational_kl, `FlagRecovery.Decoder.PairCost.avg_loss, `FlagRecovery.Decoder.PairCost.avg_loss_rev], []),
    (`FlagRecovery.Decoder.PairCost.conditional_bound,
     [`FlagRecovery.Decoder.PairCost.cross_bound, `FlagRecovery.Decoder.PairCost.conditional_kl, `FlagRecovery.Decoder.PairCost.joint_density], []),
    (`FlagRecovery.Decoder.PairCost.resample,
     [`FlagRecovery.Decoder.PairCost.conditional_bound, `FlagRecovery.Decoder.PairCost.mixed, `FlagRecovery.Decoder.PairCost.change_upper, `FlagRecovery.Decoder.PairCost.change_lower, `FlagRecovery.Decoder.joint_posterior], []),
    (`FlagRecovery.Decoder.PairCost.Realizes.transport,
     [`FlagRecovery.Decoder.PairCost.pair_update, `FlagRecovery.Decoder.PairCost.Motion.moved, `FlagRecovery.Decoder.PairCost.Motion.integrate_pushed, `FlagRecovery.Decoder.Record.next_law, `FlagRecovery.Decoder.transform_prediction], []),
    (`FlagRecovery.Decoder.PairCost.Realizes.one_step,
     [`FlagRecovery.Decoder.PairCost.Realizes.transport, `FlagRecovery.Decoder.PairCost.resample], []),
    (`FlagRecovery.Decoder.PairCost.Realizes.finite_time,
     [`FlagRecovery.Decoder.PairCost.Realizes.supersolution, `FlagRecovery.Decoder.PairCost.Realizes.one_step, `FlagRecovery.Decoder.PairCost.Motion.telescope], []),
    (`FlagRecovery.Decoder.PairCost.Realizes.total_cost,
     [`FlagRecovery.Decoder.PairCost.Realizes.supersolution, `FlagRecovery.Decoder.PairCost.Realizes.transport, `FlagRecovery.Decoder.PairCost.conditional_bound], [`FlagRecovery.Decoder.PairCost.Realizes.finite_time]),
    (`FlagRecovery.Decoder.PairCost.Realizes.geometric,
     [`FlagRecovery.Decoder.PairCost.Realizes.total_cost], []),
    (`FlagRecovery.Decoder.PairCost.iid_block,
     [`FlagRecovery.Decoder.PairCost.meanCost_eq, `FlagRecovery.Decoder.PairCost.meanCost_succ, `FlagRecovery.Decoder.PairCost.peel, `FlagRecovery.Decoder.PairCost.intrinsic_source, `FlagRecovery.Decoder.PairCost.Realizes.block, `FlagRecovery.Decoder.PairCost.Realizes.finite_time, `FlagRecovery.Decoder.PairCost.Realizes.transport, `FlagRecovery.Decoder.PairCost.rational_kl, `FlagRecovery.Barrier.Address.iid_prepend], [`FlagRecovery.Decoder.PairCost.Realizes.geometric]),
    (`FlagRecovery.Decoder.PairCost.survival,
     [`FlagRecovery.Decoder.PairCost.experiment_success, `FlagRecovery.Decoder.PairCost.binary_test, `FlagRecovery.Decoder.PairCost.restrict_split, `FlagRecovery.Decoder.PairCost.success, `FlagRecovery.Decoder.PairCost.experiment_kl, `FlagRecovery.Decoder.PairCost.experiment_cost, `FlagRecovery.Decoder.PairCost.mixed], [`FlagRecovery.Decoder.PairCost.resample]),
    (`FlagRecovery.Decoder.PairCost.pair_success,
     [`FlagRecovery.Decoder.PairCost.one_marginal, `FlagRecovery.Decoder.PairCost.dispersion_mono], []),
    (`FlagRecovery.Decoder.PairCost.prefix_survival,
     [`FlagRecovery.Decoder.PairCost.survival, `FlagRecovery.Decoder.PairCost.prefix_excess, `FlagRecovery.Decoder.PairCost.relative_excess, `FlagRecovery.Decoder.word_info], []),
    (`FlagRecovery.Decoder.PairCost.prefix_upper,
     [`FlagRecovery.Decoder.PairCost.forward_prefix, `FlagRecovery.Decoder.PairCost.pushed_cost, `FlagRecovery.Decoder.PairCost.fresh_given, `FlagRecovery.Decoder.PairCost.process, `FlagRecovery.Decoder.PairCost.relative_excess], [`FlagRecovery.Decoder.word_info]),
    (`FlagRecovery.Decoder.PairCost.survival_upper,
     [`FlagRecovery.Decoder.PairCost.survival, `FlagRecovery.Decoder.PairCost.prefix_upper, `FlagRecovery.Decoder.PairCost.drop_given, `FlagRecovery.Decoder.PairCost.fresh_joint], [`FlagRecovery.Decoder.word_info, `FlagRecovery.Decoder.PairCost.resample]),
    (`FlagRecovery.PositionTail.read_tests,
     [`FlagRecovery.PositionTail.joint, `FlagRecovery.PositionTail.test_cylinder, `FlagRecovery.PositionTail.grow, `FlagRecovery.PositionTail.slice_integral, `FlagRecovery.Decoder.decode_prediction], []),
    (`FlagRecovery.PositionTail.tail_test,
     [`FlagRecovery.PositionTail.Late.section_ae, `FlagRecovery.PositionTail.append_head, `FlagRecovery.PositionTail.read_tests], []),
    (`FlagRecovery.PositionTail.chain_cost,
     [`FlagRecovery.PositionTail.refine_cost, `FlagRecovery.Decoder.PairCost.relative_excess, `FlagRecovery.Decoder.PairCost.drop_given], []),
    (`FlagRecovery.PositionTail.rate_chain,
     [`FlagRecovery.PositionTail.rate_ge, `FlagRecovery.PositionTail.residual_ge, `FlagRecovery.PositionTail.chain_cost], []),
    (`FlagRecovery.PositionTail.residual_iff,
     [`FlagRecovery.PositionTail.read_late, `FlagRecovery.PositionTail.tail_test, `FlagRecovery.Decoder.sufficient_of_reading], []),
    (`FlagRecovery.PositionTail.identify,
     [`FlagRecovery.PositionTail.no_deficit, `FlagRecovery.PositionTail.read_late, `FlagRecovery.PositionTail.rate_chain], []),
    (`FlagRecovery.PositionTail.all_events,
     [`FlagRecovery.PositionTail.event_code, `FlagRecovery.PositionTail.late_event, `FlagRecovery.PositionTail.read_late], []),
    (`FlagRecovery.PositionTail.limit_boundary,
     [`FlagRecovery.PositionTail.all_events, `FlagRecovery.PositionTail.of_positions, `FlagRecovery.PositionTail.of_position_limit, `FlagRecovery.PositionTail.action_record], []),
    (`FlagRecovery.PositionTail.finite_boundary,
     [`FlagRecovery.PositionTail.limit_boundary, `FlagRecovery.PositionTail.no_deficit], []),
    (`FlagRecovery.PositionTail.entropy_refine,
     [`FlagRecovery.PositionTail.swap_cost, `FlagRecovery.PositionTail.chain_cost], []),
    (`FlagRecovery.PositionTail.entropy_next,
     [`FlagRecovery.PositionTail.predictive_entropy, `FlagRecovery.Decoder.Record.next_law, `FlagRecovery.Decoder.pull_cost], []),
    (`FlagRecovery.PositionTail.walk_recursion,
     [`FlagRecovery.PositionTail.entropy_refine, `FlagRecovery.PositionTail.entropy_next, `FlagRecovery.PositionTail.entropy_map, `FlagRecovery.PositionTail.mark_record], []),
    (`FlagRecovery.PositionTail.dominates_later,
     [`FlagRecovery.PositionTail.predict_from, `FlagRecovery.PositionTail.rebuild_eq, `FlagRecovery.PositionTail.products_split, `FlagRecovery.Decoder.PairCost.keep_statistic], []),
    (`FlagRecovery.PositionTail.walk_lower,
     [`FlagRecovery.PositionTail.rate_le_step, `FlagRecovery.PositionTail.dominates_later, `FlagRecovery.PositionTail.walk_recursion], []),
    (`FlagRecovery.PositionTail.walk_upper,
     [`FlagRecovery.PositionTail.le_by_walk, `FlagRecovery.PositionTail.walk_lower, `FlagRecovery.PositionTail.close_cost], []),
    (`FlagRecovery.PositionTail.KLTest.upper,
     [`FlagRecovery.PositionTail.KLTest.score_le, `FlagRecovery.PositionTail.KLTest.assess], []),
    (`FlagRecovery.PositionTail.KLTest.Bounds.div_le,
     [`FlagRecovery.PositionTail.KLTest.Bounds.ac, `FlagRecovery.PositionTail.KLTest.assess, `FlagRecovery.PositionTail.KLTest.score_nonneg, `FlagRecovery.PositionTail.KLTest.score_tendsto], []),
    (`FlagRecovery.PositionTail.Mask.posterior_average,
     [`FlagRecovery.PositionTail.Mask.posterior_on, `FlagRecovery.Decoder.joint_posterior], []),
    (`FlagRecovery.PositionTail.Mask.cost,
     [`FlagRecovery.PositionTail.Mask.first_mark, `FlagRecovery.Decoder.PairCost.keep_statistic, `FlagRecovery.Decoder.PairCost.relative_excess], []),
    (`FlagRecovery.PositionTail.Mask.compare_result,
     [`FlagRecovery.PositionTail.Mask.compare, `FlagRecovery.PositionTail.Mask.posterior_average, `FlagRecovery.PositionTail.Mask.posterior_fibre, `FlagRecovery.PositionTail.Mask.reference_probe, `FlagRecovery.PositionTail.Mask.conditional_price, `FlagRecovery.PositionTail.Mask.first_price], []),
    (`FlagRecovery.PositionTail.Mask.probe_bound,
     [`FlagRecovery.PositionTail.Mask.cost, `FlagRecovery.PositionTail.Mask.exp_bound, `FlagRecovery.PositionTail.Mask.compare_result, `FlagRecovery.PositionTail.KLTest.upper], []),
    (`FlagRecovery.PositionTail.Mask.unmask,
     [`FlagRecovery.PositionTail.Mask.keep, `FlagRecovery.PositionTail.rate_ge, `FlagRecovery.PositionTail.Mask.probe_bound, `FlagRecovery.PositionTail.KLTest.Bounds.div_le], []),
    (`FlagRecovery.PositionTail.Mask.masked_upper,
     [`FlagRecovery.PositionTail.Mask.unmask, `FlagRecovery.PositionTail.le_by_walk], []),
    (`FlagRecovery.PositionTail.Mask.pin,
     [`FlagRecovery.PositionTail.Mask.masked_upper, `FlagRecovery.PositionTail.rate_ge, `FlagRecovery.PositionTail.no_deficit], []),
    (`FlagRecovery.PositionTail.Mask.masked_events,
     [`FlagRecovery.PositionTail.Mask.pin, `FlagRecovery.PositionTail.all_events], []),
    (`FlagRecovery.PositionTail.Mask.obstruction,
     [`FlagRecovery.PositionTail.Mask.witness, `FlagRecovery.PositionTail.Mask.protect, `FlagRecovery.PositionTail.walk_lower], []),
    (`FlagRecovery.PositionTail.masked_boundary,
     [`FlagRecovery.PositionTail.Mask.pin, `FlagRecovery.PositionTail.action_record, `FlagRecovery.PositionTail.of_position_limit, `FlagRecovery.PositionTail.Mask.unmask, `FlagRecovery.PositionTail.walk_lower, `FlagRecovery.PositionTail.all_events], []),
    (`FlagRecovery.Polygon.entropy_collision,
     [`FlagRecovery.Polygon.minimal_cost, `FlagRecovery.Polygon.minimizing_pair, `FlagRecovery.Polygon.no_min, `FlagRecovery.Polygon.slope_derivative, `FlagRecovery.Polygon.change_derivative], []),
    (`FlagRecovery.Polygon.uncapped,
     [`FlagRecovery.Polygon.smaller_support, `FlagRecovery.Polygon.move_charge, `FlagRecovery.Polygon.move_total], []),
    (`FlagRecovery.Polygon.empirical,
     [`FlagRecovery.Polygon.entropy_collision, `FlagRecovery.Polygon.row_estimate, `FlagRecovery.Polygon.off_tangent], []),
    (`FlagRecovery.Polygon.Densities.bound,
     [`FlagRecovery.Polygon.uncapped, `FlagRecovery.Polygon.Densities.charge_bound, `FlagRecovery.Polygon.Densities.aggregate], []),
    (`FlagRecovery.Polygon.Rows.estimate,
     [`FlagRecovery.Polygon.Rows.sample, `FlagRecovery.Polygon.two_draws, `FlagRecovery.Polygon.sampled_bound, `FlagRecovery.Polygon.Densities.bound], []),
    (`FlagRecovery.Polygon.Channel.boundary,
     [`FlagRecovery.Polygon.Rows.estimate, `FlagRecovery.Polygon.Channel.loss_identity, `FlagRecovery.Polygon.Channel.pair_fee, `FlagRecovery.Polygon.Channel.edges, `FlagRecovery.Polygon.Channel.normalized], []),
    (`FlagRecovery.Polygon.Mixture.estimate,
     [`FlagRecovery.Polygon.Mixture.channel, `FlagRecovery.Polygon.Mixture.reweight, `FlagRecovery.Polygon.Channel.boundary], []),
    (`FlagRecovery.Polygon.posterior_bound,
     [`FlagRecovery.Polygon.tower_channel, `FlagRecovery.Polygon.information_eq, `FlagRecovery.Polygon.Mixture.estimate, `FlagRecovery.Polygon.average_bound], []),
    (`FlagRecovery.Polygon.polygon,
     [`FlagRecovery.Polygon.posterior_bound, `FlagRecovery.Decoder.joint_posterior, `FlagRecovery.Polygon.Densities.bound], [`FlagRecovery.Decoder.PairCost.resample, `FlagRecovery.Decoder.PairCost.survival]),
    (`FlagRecovery.Polygon.certain,
     [`FlagRecovery.Polygon.real_bound, `FlagRecovery.Polygon.polygon], []),
    (`FlagRecovery.Polygon.prefix_polygon,
     [`FlagRecovery.Polygon.polygon, `FlagRecovery.Decoder.PairCost.prefix_upper], [`FlagRecovery.Decoder.word_info]),
    (`FlagRecovery.Polygon.lower_limit,
     [`FlagRecovery.Polygon.empirical, `FlagRecovery.Polygon.real_bound, `FlagRecovery.Polygon.line, `FlagRecovery.Polygon.tariff_bounds], []),
    (`FlagRecovery.Polygon.depth,
     [`FlagRecovery.Polygon.quantize, `FlagRecovery.Polygon.prefix_limit, `FlagRecovery.Polygon.lower_limit, `FlagRecovery.Polygon.prefix_polygon, `FlagRecovery.Polygon.Trial.prediction, `FlagRecovery.Polygon.fail_le, `FlagRecovery.Decoder.PairCost.pair_success, `FlagRecovery.Decoder.PairCost.prefix_upper, `FlagRecovery.Polygon.entropy_collision, `FlagRecovery.Polygon.two_draws], [`FlagRecovery.Decoder.PairCost.survival, `FlagRecovery.Decoder.PairCost.resample]),
    (`FlagRecovery.Polygon.clipped,
     [`FlagRecovery.Polygon.subprob, `FlagRecovery.Polygon.entropy_collision], []),
    (`FlagRecovery.Polygon.tilted,
     [`FlagRecovery.Polygon.clipped, `FlagRecovery.Polygon.tilted_row, `FlagRecovery.Polygon.major_offer, `FlagRecovery.Polygon.tangent, `FlagRecovery.Polygon.kraft, `FlagRecovery.Polygon.sum_offer, `FlagRecovery.Polygon.pivot_large, `FlagRecovery.Polygon.pivot_small], [`FlagRecovery.Polygon.empirical]),
    (`FlagRecovery.Polygon.finite_error,
     [`FlagRecovery.Polygon.polygon, `FlagRecovery.Polygon.near_one, `FlagRecovery.Polygon.tilt, `FlagRecovery.Polygon.tilted, `FlagRecovery.Polygon.line], [`FlagRecovery.Polygon.empirical]),
    (`FlagRecovery.Polygon.prefix_tail,
     [`FlagRecovery.Polygon.prefix_polygon, `FlagRecovery.Polygon.near_one, `FlagRecovery.Polygon.tilt, `FlagRecovery.Polygon.tilted, `FlagRecovery.Decoder.PairCost.prefix_upper], [`FlagRecovery.Polygon.empirical, `FlagRecovery.Decoder.word_info]),
    (`FlagRecovery.Polygon.prefix_transport,
     [`FlagRecovery.Polygon.prefix_motion, `FlagRecovery.Polygon.join_realizations, `FlagRecovery.Polygon.concatenate_fresh, `FlagRecovery.Polygon.one_integral, `FlagRecovery.Polygon.concatenate_step, `FlagRecovery.Decoder.PairCost.Realizes.transport, `FlagRecovery.Decoder.PairCost.pair_update], []),
    (`FlagRecovery.Polygon.tilt_cost,
     [`FlagRecovery.Polygon.prefix_tail, `FlagRecovery.Polygon.prefix_transport, `FlagRecovery.Decoder.PairCost.compare_complement], [`FlagRecovery.Decoder.PairCost.resample]),
    (`FlagRecovery.Polygon.block_slope,
     [`FlagRecovery.Polygon.tilt_cost, `FlagRecovery.Polygon.half_cost, `FlagRecovery.Polygon.scale_cost, `FlagRecovery.Decoder.PairCost.Realizes.finite_time, `FlagRecovery.Decoder.PairCost.resample, `FlagRecovery.Polygon.slope_error, `FlagRecovery.Polygon.decay_bound], []),
    (`FlagRecovery.Polygon.motion_tail,
     [`FlagRecovery.Polygon.block_slope, `FlagRecovery.Polygon.half_time, `FlagRecovery.Polygon.far_test, `FlagRecovery.Polygon.scale_motion], []),
    (`FlagRecovery.Polygon.iid_tail,
     [`FlagRecovery.Polygon.motion_tail, `FlagRecovery.Decoder.PairCost.intrinsic_source, `FlagRecovery.Decoder.PairCost.meanCost_eq, `FlagRecovery.Decoder.PairCost.meanCost_succ, `FlagRecovery.Decoder.PairCost.peel, `FlagRecovery.Polygon.prefix_transport, `FlagRecovery.Polygon.tilted, `FlagRecovery.Polygon.entropy_collision, `FlagRecovery.Polygon.uncapped, `FlagRecovery.Decoder.PairCost.prefix_upper, `FlagRecovery.Decoder.PairCost.resample], [`FlagRecovery.Decoder.word_info, `FlagRecovery.Polygon.empirical]),
    (`FlagRecovery.Stopped.mixture,
     [`FlagRecovery.Stopped.law_joint, `FlagRecovery.Stopped.integrate, `FlagRecovery.Decoder.PairCost.process], []),
    (`FlagRecovery.Stopped.restart,
     [`FlagRecovery.Stopped.mixture, `FlagRecovery.Stopped.predict, `FlagRecovery.Stopped.change_prior, `FlagRecovery.Decoder.PairCost.drop_given], []),
    (`FlagRecovery.Stopped.branch,
     [`FlagRecovery.Stopped.restart, `FlagRecovery.PositionTail.swap_cost, `FlagRecovery.PositionTail.chain_cost, `FlagRecovery.PositionTail.post_cost], []),
    (`FlagRecovery.Stopped.Plan.information,
     [`FlagRecovery.Stopped.branch, `FlagRecovery.Stopped.Plan.work_next, `FlagRecovery.Stopped.Plan.finite, `FlagRecovery.Stopped.Plan.state_map, `FlagRecovery.Stopped.fixed, `FlagRecovery.PositionTail.post_cost], [`FlagRecovery.Decoder.PairCost.prefix_upper]),
    (`FlagRecovery.Stopped.Plan.residual_zero,
     [`FlagRecovery.Stopped.Plan.unfinished, `FlagRecovery.Stopped.Plan.active], []),
    (`FlagRecovery.Stopped.Plan.agreement,
     [`FlagRecovery.Stopped.Plan.information, `FlagRecovery.Stopped.Plan.residual_zero, `FlagRecovery.Polygon.lower_limit, `FlagRecovery.Polygon.entropy_collision, `FlagRecovery.Polygon.uncapped], [`FlagRecovery.Polygon.prefix_polygon, `FlagRecovery.Decoder.PairCost.prefix_upper]),
    (`FlagRecovery.Stopped.work_le,
     [`FlagRecovery.Stopped.count_le, `FlagRecovery.Stopped.step], []),
    (`FlagRecovery.Stopped.screen,
     [`FlagRecovery.Stopped.work_le, `FlagRecovery.Stopped.state_carries, `FlagRecovery.Stopped.Plan.agreement], []),
    (`FlagRecovery.Stopped.compact_bound,
     [`FlagRecovery.Stopped.long_open, `FlagRecovery.Stopped.support_closed, `FlagRecovery.Stopped.screen, `FlagRecovery.Stopped.branch, `FlagRecovery.Stopped.Plan.residual_zero, `FlagRecovery.Polygon.lower_limit], [`FlagRecovery.Polygon.motion_tail]),
    (`FlagRecovery.Stopped.integrate_tails,
     [`FlagRecovery.Stopped.layer], []),
    (`FlagRecovery.Stopped.moment,
     [`FlagRecovery.Stopped.price_failure, `FlagRecovery.Stopped.evaluate, `FlagRecovery.Stopped.integrate_tails, `FlagRecovery.Stopped.screen], []),
    (`FlagRecovery.Stopped.compact_moment,
     [`FlagRecovery.Stopped.moment, `FlagRecovery.Stopped.support_closed, `FlagRecovery.Stopped.measurable_width, `FlagRecovery.Stopped.le_width, `FlagRecovery.Stopped.Plan.agreement, `FlagRecovery.Polygon.lower_limit, `FlagRecovery.Stopped.Plan.information], [`FlagRecovery.Polygon.motion_tail, `FlagRecovery.Decoder.PairCost.prefix_upper]),
    (`FlagRecovery.Stopped.Markers.more,
     [`FlagRecovery.Stopped.Markers.cost_of_new, `FlagRecovery.Stopped.Markers.charge, `FlagRecovery.Stopped.Markers.Intensity.average, `FlagRecovery.Stopped.Markers.per_site], []),
    (`FlagRecovery.Stopped.Markers.gain,
     [`FlagRecovery.Stopped.Markers.gain_of_isolated, `FlagRecovery.Stopped.Markers.charge, `FlagRecovery.Stopped.Markers.Intensity.average, `FlagRecovery.Stopped.Markers.per_site], []),
    (`FlagRecovery.Stopped.Markers.libraries,
     [`FlagRecovery.Stopped.Markers.tune, `FlagRecovery.Stopped.Markers.crossing, `FlagRecovery.Stopped.Markers.more, `FlagRecovery.Stopped.Markers.gain, `FlagRecovery.Stopped.Markers.charge, `FlagRecovery.Stopped.Markers.per_site], []),
    (`FlagRecovery.Erasure.rule,
     [`FlagRecovery.Erasure.gaps.stable, `FlagRecovery.Erasure.settled_of, `FlagRecovery.Erasure.right_decisions], []),
    (`FlagRecovery.Erasure.exchange,
     [`FlagRecovery.Erasure.rule, `FlagRecovery.Erasure.suffix, `FlagRecovery.Erasure.sparse], []),
    (`FlagRecovery.Erasure.repeats,
     [`FlagRecovery.Erasure.factor, `FlagRecovery.Erasure.stationary, `FlagRecovery.Decoder.split_iid], []),
    (`FlagRecovery.Erasure.fixed_sites_null,
     [`FlagRecovery.Erasure.entry, `FlagRecovery.Erasure.blocked, `FlagRecovery.Erasure.interval_cost, `FlagRecovery.Erasure.repeats], []),
    (`FlagRecovery.Erasure.exact_level,
     [`FlagRecovery.Erasure.site_positive, `FlagRecovery.Erasure.fixed_sites_null, `FlagRecovery.Erasure.portion, `FlagRecovery.Erasure.continuous_mass], []),
    (`FlagRecovery.Erasure.Kit.tune,
     [`FlagRecovery.Erasure.Kit.local_test, `FlagRecovery.Erasure.Kit.regular, `FlagRecovery.Erasure.Kit.avoids, `FlagRecovery.Erasure.Kit.realizes, `FlagRecovery.Erasure.exact_level, `FlagRecovery.Erasure.prefix_mass, `FlagRecovery.Decoder.split_iid], [`FlagRecovery.Stopped.Markers.tune]),
    (`FlagRecovery.Erasure.Kit.unchanged,
     [`FlagRecovery.Erasure.Kit.same_candidate, `FlagRecovery.Erasure.Kit.insert_word, `FlagRecovery.Erasure.Kit.rigid, `FlagRecovery.Erasure.glue_tail], []),
    (`FlagRecovery.Erasure.Kit.record,
     [`FlagRecovery.Erasure.Kit.delete_ok, `FlagRecovery.Erasure.Kit.reinsert_ok, `FlagRecovery.Erasure.Kit.regular, `FlagRecovery.Erasure.Kit.reinsert_map, `FlagRecovery.Erasure.mask_twice, `FlagRecovery.Decoder.PairCost.peel], []),
    (`FlagRecovery.Erasure.Kit.fair,
     [`FlagRecovery.Erasure.Kit.symmetry, `FlagRecovery.Erasure.Kit.same_sections, `FlagRecovery.Erasure.Kit.unchanged, `FlagRecovery.Erasure.Kit.half, `FlagRecovery.Erasure.factor, `FlagRecovery.Erasure.Kit.incompatible], []),
    (`FlagRecovery.Erasure.Kit.signals,
     [`FlagRecovery.Erasure.Kit.fair, `FlagRecovery.Erasure.Share.posterior_lower, `FlagRecovery.Erasure.Kit.unpublished], []),
    (`FlagRecovery.Erasure.entropy_price,
     [`FlagRecovery.Erasure.conditional_upper, `FlagRecovery.Erasure.atom_upper, `FlagRecovery.PositionTail.KLTest.Bounds.div_le, `FlagRecovery.Decoder.PairCost.conditional_kl], []),
    (`FlagRecovery.Erasure.Kit.information,
     [`FlagRecovery.Erasure.Kit.budget, `FlagRecovery.Erasure.Kit.signals, `FlagRecovery.Erasure.entropy_price, `FlagRecovery.PositionTail.entropy_refine], []),
    (`FlagRecovery.Erasure.Kit.prefix_fair,
     [`FlagRecovery.Erasure.Kit.prefix_update, `FlagRecovery.Erasure.Kit.after_preimage, `FlagRecovery.Erasure.Kit.half, `FlagRecovery.Erasure.Kit.past_clear, `FlagRecovery.Erasure.Kit.reinsert_ok], []),
    (`FlagRecovery.Erasure.Kit.several,
     [`FlagRecovery.Erasure.Kit.episode, `FlagRecovery.Erasure.Kit.unique_prefix, `FlagRecovery.Erasure.Kit.prefix_fair, `FlagRecovery.Erasure.Share.posterior_lower, `FlagRecovery.Erasure.opposite], []),
    (`FlagRecovery.Erasure.wide_finite,
     [`FlagRecovery.Erasure.modulus, `FlagRecovery.Erasure.same_start], []),
    (`FlagRecovery.Erasure.scan_price,
     [`FlagRecovery.Erasure.scan, `FlagRecovery.Erasure.count_reads, `FlagRecovery.Erasure.cast_length], []),
    (`FlagRecovery.Erasure.upper,
     [`FlagRecovery.Erasure.scan_price, `FlagRecovery.Erasure.scan_record, `FlagRecovery.Erasure.first_independent, `FlagRecovery.Stopped.Plan.agreement, `FlagRecovery.Stopped.price_failure, `FlagRecovery.Polygon.lower_limit, `FlagRecovery.Polygon.entropy_collision, `FlagRecovery.Stopped.branch], [`FlagRecovery.Stopped.compact_bound, `FlagRecovery.Decoder.PairCost.prefix_upper]),
    (`FlagRecovery.Erasure.common_depth,
     [`FlagRecovery.Erasure.margins, `FlagRecovery.Erasure.glue_agree, `FlagRecovery.Erasure.modulus], []),
    (`FlagRecovery.Erasure.lower,
     [`FlagRecovery.Erasure.Kit.record, `FlagRecovery.Erasure.Kit.information, `FlagRecovery.Erasure.Kit.several, `FlagRecovery.Erasure.Kit.tune, `FlagRecovery.Erasure.balanced, `FlagRecovery.Erasure.pays_far, `FlagRecovery.Erasure.common_depth, `FlagRecovery.Erasure.distinct_tapes], [`FlagRecovery.Stopped.Markers.tune]),
    (`FlagRecovery.Erasure.ceiling,
     [`FlagRecovery.Erasure.upper, `FlagRecovery.Erasure.wide_finite, `FlagRecovery.Stopped.Plan.agreement, `FlagRecovery.Stopped.Plan.information], []),
    (`FlagRecovery.Erasure.attain,
     [`FlagRecovery.Erasure.lower, `FlagRecovery.Erasure.upper, `FlagRecovery.Erasure.wide_finite, `FlagRecovery.Erasure.price_units, `FlagRecovery.Erasure.scan_price, `FlagRecovery.Erasure.Kit.several, `FlagRecovery.Erasure.Kit.prefix_fair, `FlagRecovery.Erasure.Kit.tune, `FlagRecovery.Erasure.Kit.record, `FlagRecovery.Erasure.Kit.information, `FlagRecovery.Erasure.Kit.symmetry, `FlagRecovery.Erasure.exact_level, `FlagRecovery.Erasure.opposite, `FlagRecovery.Erasure.prefix_mass, `FlagRecovery.Erasure.entropy_price, `FlagRecovery.Stopped.Plan.agreement, `FlagRecovery.Stopped.price_failure, `FlagRecovery.PositionTail.KLTest.Bounds.div_le, `FlagRecovery.Polygon.entropy_collision], [`FlagRecovery.Stopped.Markers.libraries, `FlagRecovery.Stopped.compact_bound, `FlagRecovery.Polygon.motion_tail]),
    (`FlagRecovery.Increments.concave,
     [`FlagRecovery.Increments.add_letter, `FlagRecovery.Increments.decreasing, `FlagRecovery.Increments.shift_loses, `FlagRecovery.Increments.upper_given, `FlagRecovery.Decoder.PairCost.fresh_given], []),
    (`FlagRecovery.Increments.monoid_gains,
     [`FlagRecovery.Increments.gains, `FlagRecovery.Increments.decreasing, `FlagRecovery.Increments.gain_zero, `FlagRecovery.Decoder.product_excess], []),
    (`FlagRecovery.Increments.monoid_test,
     [`FlagRecovery.Increments.monoid_gains, `FlagRecovery.Decoder.Chart.recover, `FlagRecovery.Decoder.Step.zero_test, `FlagRecovery.Decoder.read_dirac], [`FlagRecovery.Decoder.Chart.position_info]),
    (`FlagRecovery.Increments.averaged,
     [`FlagRecovery.Increments.condition_with, `FlagRecovery.Increments.mixture_eq, `FlagRecovery.Increments.rebase, `FlagRecovery.Increments.record_n, `FlagRecovery.Decoder.equivariant_word, `FlagRecovery.Increments.value_map], []),
    (`FlagRecovery.Increments.affineRank,
     [`FlagRecovery.Increments.dimension_map, `FlagRecovery.Increments.affine_linear, `FlagRecovery.Increments.undo, `FlagRecovery.Increments.inner_rank, `FlagRecovery.Increments.outer_rank], []),
    (`FlagRecovery.Increments.wait_geometric,
     [`FlagRecovery.Increments.wait_multiple, `FlagRecovery.Increments.wait_add], []),
    (`FlagRecovery.Increments.geometric,
     [`FlagRecovery.Increments.essential, `FlagRecovery.Increments.wait_geometric, `FlagRecovery.Increments.floor_bound, `FlagRecovery.Increments.compare_gain, `FlagRecovery.Increments.value_return, `FlagRecovery.Increments.averaged, `FlagRecovery.Increments.value_limit], []),
    (`FlagRecovery.Increments.linear_growth,
     [`FlagRecovery.Increments.essential, `FlagRecovery.Increments.gains, `FlagRecovery.Increments.floor_bound, `FlagRecovery.Increments.wait_sum, `FlagRecovery.Increments.compare_gain], []),
    (`FlagRecovery.Increments.exhaustive,
     [`FlagRecovery.Increments.project, `FlagRecovery.Increments.bounds_limit, `FlagRecovery.Increments.read_probe, `FlagRecovery.PositionTail.KLTest.Bounds.div_le], []),
    (`FlagRecovery.Increments.entropy_words,
     [`FlagRecovery.Increments.sequence_bound, `FlagRecovery.Increments.exhaustive], []),
    (`FlagRecovery.Increments.finite_entropy,
     [`FlagRecovery.Increments.linear_growth, `FlagRecovery.Increments.zero_of_words, `FlagRecovery.Increments.entropy_words], []),
    (`FlagRecovery.Increments.entropy_budget,
     [`FlagRecovery.Increments.linear_growth, `FlagRecovery.Increments.entropy_words], []),
    (`FlagRecovery.Increments.atomic_limit,
     [`FlagRecovery.Increments.match_forecast, `FlagRecovery.Increments.graph_ac, `FlagRecovery.Increments.forecast_law, `FlagRecovery.Increments.forecast_cond, `FlagRecovery.Increments.forecast_set, `FlagRecovery.Increments.reading_all], []),
    (`FlagRecovery.Increments.agreement,
     [`FlagRecovery.Increments.atomic_limit, `FlagRecovery.Increments.flip_products, `FlagRecovery.Polygon.prefix_transport], []),
    (`FlagRecovery.Increments.no_odds,
     [`FlagRecovery.Increments.agreement, `FlagRecovery.Increments.absorbing_cost], []),
    (`FlagRecovery.Increments.rank_reader,
     [`FlagRecovery.Increments.one_point, `FlagRecovery.Increments.one_reader, `FlagRecovery.Increments.no_odds, `FlagRecovery.Increments.cut, `FlagRecovery.Decoder.equivariant_word, `FlagRecovery.Decoder.read_dirac], [`FlagRecovery.Increments.finite_entropy]),
    (`FlagRecovery.Increments.word_reader,
     [`FlagRecovery.Increments.record_n, `FlagRecovery.Increments.rank_reader], []),
    (`FlagRecovery.Increments.atomic_rate,
     [`FlagRecovery.Increments.one_reader, `FlagRecovery.Increments.no_odds, `FlagRecovery.Increments.averaged, `FlagRecovery.Decoder.sufficient_of_reading, `FlagRecovery.Increments.wait_multiple], [`FlagRecovery.Increments.entropy_words]),
    (`FlagRecovery.Increments.pure_law,
     [`FlagRecovery.Increments.hits_map, `FlagRecovery.Increments.propagate, `FlagRecovery.Decoder.PairCost.pair_update, `FlagRecovery.Increments.zero_one, `FlagRecovery.Increments.block_independent, `FlagRecovery.Increments.whole_shift, `FlagRecovery.Increments.cut], [`FlagRecovery.Increments.essential]),
    (`FlagRecovery.Increments.positive_guess,
     [`FlagRecovery.Increments.guesses, `FlagRecovery.Increments.pure_law, `FlagRecovery.Increments.gain_zero, `FlagRecovery.Increments.gains, `FlagRecovery.Increments.value_limit], []),
    (`FlagRecovery.Increments.classification,
     [`FlagRecovery.Increments.positive_guess, `FlagRecovery.Increments.finite_entropy, `FlagRecovery.Increments.atomic_rate, `FlagRecovery.Increments.atom_of_entropy, `FlagRecovery.Increments.succeeds, `FlagRecovery.Increments.word_reader], []),
    (`FlagRecovery.Increments.affine_classification,
     [`FlagRecovery.Increments.classification, `FlagRecovery.Increments.dimension_map, `FlagRecovery.Increments.undo, `FlagRecovery.Increments.essential, `FlagRecovery.Increments.wait_geometric, `FlagRecovery.Increments.compare_gain, `FlagRecovery.Increments.rank_reader, `FlagRecovery.Increments.zero_one, `FlagRecovery.Increments.pure_law, `FlagRecovery.Increments.atomic_limit, `FlagRecovery.Increments.entropy_words, `FlagRecovery.Increments.positive_guess, `FlagRecovery.Increments.succeeds], [`FlagRecovery.Increments.monoid_test, `FlagRecovery.Decoder.Chart.position_info]),
    (`FlagRecovery.Increments.restart_information,
     [`FlagRecovery.Increments.shift_loses, `FlagRecovery.Stopped.predict], [`FlagRecovery.Increments.essential]),
    (`FlagRecovery.Increments.overlap,
     [`FlagRecovery.Increments.restart_information, `FlagRecovery.Increments.inverse_step, `FlagRecovery.Increments.split_prefix, `FlagRecovery.Polygon.prefix_motion], [`FlagRecovery.Increments.entropy_words]),
    (`FlagRecovery.Increments.inverse_sup,
     [`FlagRecovery.Increments.entropy_words, `FlagRecovery.Polygon.prefix_motion], []),
    (`FlagRecovery.Increments.inverse_balance,
     [`FlagRecovery.Increments.overlap, `FlagRecovery.Increments.inverse_sup, `FlagRecovery.Increments.inverse_limit, `FlagRecovery.Increments.gains, `FlagRecovery.Increments.decreasing], [`FlagRecovery.Increments.essential]),
    (`FlagRecovery.Increments.inverse_one,
     [`FlagRecovery.Increments.inverse_balance, `FlagRecovery.Increments.gain_zero], []),
    (`FlagRecovery.Increments.inverse_iff,
     [`FlagRecovery.Increments.inverse_one, `FlagRecovery.Increments.entropy_zero_iff], [`FlagRecovery.Increments.essential]),
    (`FlagRecovery.Increments.inverse_fibres,
     [`FlagRecovery.Increments.inverse_balance, `FlagRecovery.Increments.atomic_fibres, `FlagRecovery.Increments.inverse_atomic, `FlagRecovery.Increments.atom_of_entropy], [`FlagRecovery.Increments.essential]),
    (`FlagRecovery.Increments.passage_event,
     [`FlagRecovery.Increments.rank_steps, `FlagRecovery.Increments.series_cut], []),
    (`FlagRecovery.Increments.passage_mean,
     [`FlagRecovery.Increments.waiting, `FlagRecovery.Increments.passage], []),
    (`FlagRecovery.Increments.surplus_le,
     [`FlagRecovery.Increments.floor_bound, `FlagRecovery.Increments.wait_add, `FlagRecovery.Increments.compare_gain], []),
    (`FlagRecovery.Increments.tape_balance,
     [`FlagRecovery.Increments.inverse_balance, `FlagRecovery.Increments.track, `FlagRecovery.Increments.times], []),
    (`FlagRecovery.Increments.inverse_asymptote,
     [`FlagRecovery.Increments.inverse_partial, `FlagRecovery.Increments.series_cut, `FlagRecovery.Increments.tape_balance], []),
    (`FlagRecovery.Increments.sharp_offset,
     [`FlagRecovery.Increments.surplus_cut, `FlagRecovery.Increments.passage_event, `FlagRecovery.Increments.passage_mean, `FlagRecovery.Increments.waiting_mean, `FlagRecovery.Increments.wait_geometric, `FlagRecovery.Increments.inverse_asymptote, `FlagRecovery.Increments.surplus_le, `FlagRecovery.Increments.inverse_balance], [`FlagRecovery.Increments.affine_classification])]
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

#check FlagRecovery.Decoder.decoder_iff
#check FlagRecovery.Decoder.Step.independence
#check FlagRecovery.Decoder.Step.recovery_iff
#check FlagRecovery.Decoder.Boundary.one_letter
#check FlagRecovery.Decoder.Boundary.point_mass
#check FlagRecovery.Decoder.Boundary.intrinsic
#check FlagRecovery.Decoder.word_info
#check FlagRecovery.Decoder.Chart.prefix_info
#check FlagRecovery.Decoder.product_information
#check FlagRecovery.Decoder.Chart.position_info
#check FlagRecovery.Decoder.Step.zero_test
#check FlagRecovery.Decoder.Chart.recover
#check FlagRecovery.Decoder.product_excess
#check FlagRecovery.Decoder.Chart.residual
#check FlagRecovery.Decoder.Chart.exact_test
#check FlagRecovery.Decoder.PairCost.cross_bound
#check FlagRecovery.Decoder.PairCost.conditional_bound
#check FlagRecovery.Decoder.PairCost.resample
#check FlagRecovery.Decoder.PairCost.Realizes.transport
#check FlagRecovery.Decoder.PairCost.Realizes.one_step
#check FlagRecovery.Decoder.PairCost.Realizes.finite_time
#check FlagRecovery.Decoder.PairCost.Realizes.total_cost
#check FlagRecovery.Decoder.PairCost.Realizes.geometric
#check FlagRecovery.Decoder.PairCost.iid_block
#check FlagRecovery.Decoder.PairCost.survival
#check FlagRecovery.Decoder.PairCost.pair_success
#check FlagRecovery.Decoder.PairCost.prefix_survival
#check FlagRecovery.Decoder.PairCost.prefix_upper
#check FlagRecovery.Decoder.PairCost.survival_upper
#print FlagRecovery.Decoder.info
#print FlagRecovery.Decoder.refined
#print FlagRecovery.Decoder.given
#print FlagRecovery.Decoder.relative
#print FlagRecovery.Decoder.Step
#print FlagRecovery.Decoder.Fresh
#print FlagRecovery.Decoder.Sufficient
#print FlagRecovery.Decoder.Boundary
#print FlagRecovery.Decoder.Record
#print FlagRecovery.Decoder.Chart
#print FlagRecovery.Decoder.letter
#print FlagRecovery.Decoder.marked
#print FlagRecovery.Decoder.position
#print FlagRecovery.Decoder.PairCost.excess
#print FlagRecovery.Decoder.PairCost.dispersion
#print FlagRecovery.Decoder.PairCost.Motion
#print FlagRecovery.Decoder.PairCost.Realizes
#print FlagRecovery.Decoder.PairCost.meanCost
#print FlagRecovery.Decoder.PairCost.experiment
#print FlagRecovery.Decoder.PairCost.event
#print FlagRecovery.Barrier.Address.iid
#check FlagRecovery.PositionTail.read_tests
#check FlagRecovery.PositionTail.tail_test
#check FlagRecovery.PositionTail.chain_cost
#check FlagRecovery.PositionTail.rate_chain
#check FlagRecovery.PositionTail.residual_iff
#check FlagRecovery.PositionTail.identify
#check FlagRecovery.PositionTail.all_events
#check FlagRecovery.PositionTail.limit_boundary
#check FlagRecovery.PositionTail.finite_boundary
#check FlagRecovery.PositionTail.entropy_refine
#check FlagRecovery.PositionTail.entropy_next
#check FlagRecovery.PositionTail.walk_recursion
#check FlagRecovery.PositionTail.dominates_later
#check FlagRecovery.PositionTail.walk_lower
#check FlagRecovery.PositionTail.walk_upper
#check FlagRecovery.PositionTail.KLTest.upper
#check FlagRecovery.PositionTail.KLTest.Bounds.div_le
#check FlagRecovery.PositionTail.Mask.posterior_average
#check FlagRecovery.PositionTail.Mask.cost
#check FlagRecovery.PositionTail.Mask.compare_result
#check FlagRecovery.PositionTail.Mask.probe_bound
#check FlagRecovery.PositionTail.Mask.unmask
#check FlagRecovery.PositionTail.Mask.masked_upper
#check FlagRecovery.PositionTail.Mask.pin
#check FlagRecovery.PositionTail.Mask.masked_events
#check FlagRecovery.PositionTail.Mask.obstruction
#check FlagRecovery.PositionTail.masked_boundary
#print axioms FlagRecovery.PositionTail.masked_boundary
#print FlagRecovery.PositionTail.uniform
#print FlagRecovery.PositionTail.ClosedTests
#print FlagRecovery.PositionTail.view
#print FlagRecovery.PositionTail.Late
#print FlagRecovery.PositionTail.visible
#print FlagRecovery.PositionTail.seen
#print FlagRecovery.PositionTail.tail_event
#print FlagRecovery.PositionTail.rate
#print FlagRecovery.PositionTail.residual
#print FlagRecovery.PositionTail.entropy
#print FlagRecovery.PositionTail.walk_entropy
#print FlagRecovery.PositionTail.KLTest.Bounds
#print FlagRecovery.PositionTail.Mask.SimpleOff
#print FlagRecovery.PositionTail.Mask.value
#print FlagRecovery.PositionTail.Mask.WalkBounds
#check FlagRecovery.Polygon.entropy_collision
#check FlagRecovery.Polygon.uncapped
#check FlagRecovery.Polygon.empirical
#check FlagRecovery.Polygon.Densities.bound
#check FlagRecovery.Polygon.Rows.estimate
#check FlagRecovery.Polygon.Channel.boundary
#check FlagRecovery.Polygon.Mixture.estimate
#check FlagRecovery.Polygon.posterior_bound
#check FlagRecovery.Polygon.polygon
#check FlagRecovery.Polygon.certain
#check FlagRecovery.Polygon.prefix_polygon
#check FlagRecovery.Polygon.lower_limit
#check FlagRecovery.Polygon.depth
#check FlagRecovery.Polygon.clipped
#check FlagRecovery.Polygon.tilted
#check FlagRecovery.Polygon.finite_error
#check FlagRecovery.Polygon.prefix_tail
#check FlagRecovery.Polygon.prefix_transport
#check FlagRecovery.Polygon.tilt_cost
#check FlagRecovery.Polygon.block_slope
#check FlagRecovery.Polygon.motion_tail
#check FlagRecovery.Polygon.iid_tail
#check FlagRecovery.Stopped.mixture
#check FlagRecovery.Stopped.restart
#check FlagRecovery.Stopped.branch
#check FlagRecovery.Stopped.Plan.information
#check FlagRecovery.Stopped.Plan.residual_zero
#check FlagRecovery.Stopped.Plan.agreement
#check FlagRecovery.Stopped.work_le
#check FlagRecovery.Stopped.screen
#check FlagRecovery.Stopped.compact_bound
#check FlagRecovery.Stopped.integrate_tails
#check FlagRecovery.Stopped.moment
#check FlagRecovery.Stopped.compact_moment
#check FlagRecovery.Stopped.Markers.more
#check FlagRecovery.Stopped.Markers.gain
#check FlagRecovery.Stopped.Markers.libraries
#check FlagRecovery.Erasure.rule
#check FlagRecovery.Erasure.exchange
#check FlagRecovery.Erasure.repeats
#check FlagRecovery.Erasure.fixed_sites_null
#check FlagRecovery.Erasure.exact_level
#check FlagRecovery.Erasure.Kit.tune
#check FlagRecovery.Erasure.Kit.unchanged
#check FlagRecovery.Erasure.Kit.record
#check FlagRecovery.Erasure.Kit.fair
#check FlagRecovery.Erasure.Kit.signals
#check FlagRecovery.Erasure.entropy_price
#check FlagRecovery.Erasure.Kit.information
#check FlagRecovery.Erasure.Kit.prefix_fair
#check FlagRecovery.Erasure.Kit.several
#check FlagRecovery.Erasure.wide_finite
#check FlagRecovery.Erasure.scan_price
#check FlagRecovery.Erasure.upper
#check FlagRecovery.Erasure.common_depth
#check FlagRecovery.Erasure.lower
#check FlagRecovery.Erasure.ceiling
#check FlagRecovery.Erasure.attain
#print axioms FlagRecovery.Stopped.compact_moment
#print FlagRecovery.Stopped.Plan
#print FlagRecovery.Stopped.Plan.steps
#print FlagRecovery.Stopped.Plan.state
#print FlagRecovery.Stopped.Plan.work
#print FlagRecovery.Stopped.long
#print FlagRecovery.Stopped.width
#print FlagRecovery.Stopped.Markers.Greedy
#print FlagRecovery.Stopped.Markers.Intensity
#print FlagRecovery.Polygon.line
#print FlagRecovery.Polygon.tariff
#print FlagRecovery.Polygon.Trial
#print FlagRecovery.Polygon.Rows
#print axioms FlagRecovery.Erasure.attain
#print axioms FlagRecovery.Erasure.ceiling
#print FlagRecovery.Erasure.witnesses
#print FlagRecovery.Erasure.cost
#print FlagRecovery.Erasure.wide
#print FlagRecovery.Erasure.bit
#print FlagRecovery.Erasure.far
#print FlagRecovery.Erasure.cylinder
#print FlagRecovery.Erasure.begins
#print FlagRecovery.Erasure.Kit
#print FlagRecovery.Erasure.Kit.showAt
#print FlagRecovery.Erasure.Kit.pays
#print FlagRecovery.Erasure.mark
#check FlagRecovery.Increments.concave
#check FlagRecovery.Increments.monoid_gains
#check FlagRecovery.Increments.monoid_test
#check FlagRecovery.Increments.averaged
#check FlagRecovery.Increments.affineRank
#check FlagRecovery.Increments.wait_geometric
#check FlagRecovery.Increments.geometric
#check FlagRecovery.Increments.linear_growth
#check FlagRecovery.Increments.exhaustive
#check FlagRecovery.Increments.entropy_words
#check FlagRecovery.Increments.finite_entropy
#check FlagRecovery.Increments.entropy_budget
#check FlagRecovery.Increments.atomic_limit
#check FlagRecovery.Increments.agreement
#check FlagRecovery.Increments.no_odds
#check FlagRecovery.Increments.rank_reader
#check FlagRecovery.Increments.word_reader
#check FlagRecovery.Increments.atomic_rate
#check FlagRecovery.Increments.pure_law
#check FlagRecovery.Increments.positive_guess
#check FlagRecovery.Increments.classification
#check FlagRecovery.Increments.affine_classification
#print axioms FlagRecovery.Increments.affine_classification
#print axioms FlagRecovery.Increments.monoid_test
#print axioms FlagRecovery.Increments.linear_growth
#print FlagRecovery.Increments.gain
#print FlagRecovery.Increments.amount
#print FlagRecovery.Increments.spent
#print FlagRecovery.Increments.stepInfo
#print FlagRecovery.Increments.floorInfo
#print FlagRecovery.Increments.Rank
#print FlagRecovery.Increments.waiting
#print FlagRecovery.Increments.dimension
#print FlagRecovery.Increments.chance
#print FlagRecovery.Increments.hits
#print FlagRecovery.Increments.atomic
#print FlagRecovery.Increments.odds
#print FlagRecovery.Decoder.Record
#print FlagRecovery.Decoder.PairCost.excess
#check FlagRecovery.Increments.restart_information
#check FlagRecovery.Increments.overlap
#check FlagRecovery.Increments.inverse_sup
#check FlagRecovery.Increments.inverse_balance
#check FlagRecovery.Increments.inverse_one
#check FlagRecovery.Increments.inverse_iff
#check FlagRecovery.Increments.inverse_fibres
#check FlagRecovery.Increments.passage_event
#check FlagRecovery.Increments.passage_mean
#check FlagRecovery.Increments.surplus_le
#check FlagRecovery.Increments.tape_balance
#check FlagRecovery.Increments.inverse_asymptote
#check FlagRecovery.Increments.sharp_offset
#print axioms FlagRecovery.Increments.inverse_balance
#print axioms FlagRecovery.Increments.inverse_iff
#print axioms FlagRecovery.Increments.inverse_fibres
#print axioms FlagRecovery.Increments.sharp_offset
#print FlagRecovery.Increments.surplus
#print FlagRecovery.Increments.inverseCost
#print FlagRecovery.Increments.passage
