import WalkPotentials
import OrderedPrices
import PivotQueries
import PriceGeometry
import SharpBounds
import LinearCompression
import AnalyticDirections
import GenericColumns
import SharpProbes
import SingleCut
import SelectedEntries
import ExtremalCut
import ClippedSegments
import WindowCapacity
import OptimalCuts
import ProfileNecessity
import TightHeights
import IntegerAndPositive
import NegativeCapacity
import GapProfile
import GapArithmetic
import GridRecovery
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
  let targets : List Name := [`WalkPotentials, `OrderedPrices, `PivotQueries, `PriceGeometry, `SharpBounds, `LinearCompression, `AnalyticDirections, `GenericColumns, `SharpProbes, `SingleCut, `SelectedEntries, `ExtremalCut, `ClippedSegments, `WindowCapacity, `OptimalCuts, `ProfileNecessity, `TightHeights, `IntegerAndPositive, `NegativeCapacity, `GapProfile, `GapArithmetic, `GridRecovery]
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
    (`PriceGrid.no_prior,
     [`PriceGrid.integer_margin, `PriceGrid.grid_potential, `PriceGrid.realization, `PriceGrid.single_of_noise, `PriceGrid.read_grid, `PriceGrid.shift_equal, `PriceGrid.tax_units, `PriceGrid.NearGrid.sum_bounds, `PriceGrid.Pair.unique, `GapProfile.active_boundary, `GapProfile.sharp_noise, `SharpProbe.generic_law, `SharpProbe.peak_bound, `SharpProbe.ranked_prefix], [`SharpProbe.solo]),
    (`PriceGrid.read_grid,
     [`PriceGrid.Pair.unique, `PriceGrid.pair_of_accurate, `SharpProbe.peak_bound, `SharpProbe.scaled_offer, `SharpProbe.gain_change], [`GapProfile.prior_suffices]),
    (`PriceGrid.realization,
     [`PriceGrid.path_units, `PriceGrid.tax_units, `SharpProbe.growth, `PriceGrid.small_price, `PriceGrid.shift_equal, `GapProfile.optimal_tests, `SharpProbe.potential, `GapProfile.ordered_potential], [`SharpProbe.read_single]),
    (`SharpProbe.exact_threshold,
     [`SharpProbe.identifiable, `SharpProbe.finite_recovery, `SharpProbe.sharp, `SharpProbe.mixed_limit, `SharpProbe.obstruction, `SharpProbe.hard_legal, `SharpProbe.analytic_pair, `SharpProbe.missing_realization, `SharpProbe.generic_law, `SharpProbe.mixed_spectrum, `SharpProbe.return_bound, `SharpProbe.Margin.trade], []),
    (`SharpProbe.finite_recovery,
     [`SharpProbe.recover, `SharpProbe.indistinguishable, `SharpProbe.menu, `SharpProbe.probe, `SharpProbe.lay_out, `SharpProbe.joint_bound, `SharpProbe.early, `SharpProbe.no_debt, `SharpProbe.model_prefix, `SharpProbe.one_question, `SharpProbe.two_cases, `SharpProbe.pivot_cap, `SharpProbe.accepted, `SharpProbe.Best.next, `SharpProbe.generic_point, `SharpProbe.minor], [`SharpProbe.sharp, `SharpProbe.missing_realization]),
    (`SharpProbe.sharp,
     [`SharpProbe.hide, `SharpProbe.all_spectra, `SharpProbe.mixed_limit, `SharpProbe.left_span, `SharpProbe.obstruction, `SharpProbe.Limit.midpoint, `SharpProbe.rescale_loss, `SharpProbe.analytic_pair, `SharpProbe.entry_one, `SharpProbe.directions_independent, `SharpProbe.sum_outside, `SharpProbe.along_flow, `SharpProbe.flatten_diff, `SharpProbe.compress], [`SharpProbe.positive_cut]),
    (`SharpProbe.invisible,
     [`SharpProbe.forbidden, `SharpProbe.positive_cut, `SharpProbe.hide, `SharpProbe.analytic_pair], [`SharpProbe.mixed_spectrum]),
    (`SharpProbe.exact_flag_threshold,
     [`SharpProbe.criterion, `SharpProbe.flag_test, `SharpProbe.flag_spectrum, `SharpProbe.no_debt, `SharpProbe.sharp_flag, `SharpProbe.all_flag_spectra, `SharpProbe.band_bound, `SharpProbe.window_sum], [`SharpProbe.joint_bound]),
    (`SharpProbe.criterion,
     [`SharpProbe.necessary, `SharpProbe.sufficient_step, `SharpProbe.Spectrum.test, `SharpProbe.plan, `SharpProbe.generic_law, `SharpProbe.chart_joined, `SharpProbe.simultaneous, `SharpProbe.analytic_pair], [`SharpProbe.mixed_spectrum]),
    (`SharpProbe.test_difference,
     [`SharpProbe.individual, `SharpProbe.isolate, `SharpProbe.missing_gain, `SharpProbe.Limit.between, `SharpProbe.rescale_loss], []),
    (`SharpProbe.largest_difference,
     [`SharpProbe.compare_all, `SharpProbe.accepted, `SharpProbe.balance], [`SharpProbe.Best.next]),
    (`SharpProbe.many_spectra,
     [`SharpProbe.chain, `SharpProbe.only_flag_order, `SharpProbe.detect_cut], []),
    (`SharpProbe.single_threshold,
     [`SharpProbe.read_single, `SharpProbe.estimate_observed, `SharpProbe.estimate_rank, `SharpProbe.scaled_offer, `SharpProbe.extremal_six, `SharpProbe.two_pairs, `SharpProbe.simple_reading, `SharpProbe.nearest_entry, `SharpProbe.pair_gap, `SharpProbe.compare_surplus, `SharpProbe.generic_law], [`SharpProbe.mixed_limit]),
    (`SharpProbe.estimate_observed,
     [`SharpProbe.solo, `SharpProbe.cap_balance, `SharpProbe.cap_envelope, `SharpProbe.Best.next, `SharpProbe.accepted], [`SharpProbe.mixed_spectrum]),
    (`SharpProbe.extremal_six,
     [`SharpProbe.two_pairs, `SharpProbe.compare_absolute, `SharpProbe.surplus_attained, `SharpProbe.height_only, `SharpProbe.ThreeRoots.levels], [`SharpProbe.estimate_observed, `SharpProbe.analytic_pair]),
    (`GapProfile.noise_arithmetic,
     [`GapProfile.arithmetic_list, `GapProfile.capacity_iff, `GapProfile.first_windows, `GapProfile.last_windows, `GapProfile.integer_collision, `GapProfile.collision_integer, `GapProfile.unbroken_window, `GapProfile.noise_spectrum, `GapProfile.sharp_noise, `GapProfile.sufficient, `GapProfile.necessary], [`GapProfile.birth_inverse]),
    (`GapProfile.noise_spectrum,
     [`GapProfile.sharp_noise, `GapProfile.distinguishes_iff, `GapProfile.prior_suffices, `GapProfile.prior_necessary, `SharpProbe.hide, `SharpProbe.analytic_pair, `SharpProbe.Spectrum.test, `GapProfile.necessary, `GapProfile.sufficient], [`SharpProbe.flag_limit]),
    (`GapProfile.classification,
     [`GapProfile.necessary, `GapProfile.sufficient, `GapProfile.positive_example, `GapProfile.negative_example, `GapProfile.integer_example], [`GapProfile.prior_suffices]),
    (`GapProfile.necessary,
     [`GapProfile.optimal_tests, `GapProfile.active_boundary, `GapProfile.moving_cycle, `GapProfile.open_cycles, `GapProfile.endpoints_of_active, `GapProfile.single_turn, `GapProfile.Leg.unit_clip, `GapProfile.reach_bound, `GapProfile.Descent.room, `GapProfile.Descent.early, `GapProfile.Descent.slide, `SharpProbe.potential], [`GapProfile.sufficient]),
    (`GapProfile.test_upper,
     [`GapProfile.Tests.layout, `GapProfile.at_break, `GapProfile.arrange_inside, `SharpProbe.price_step, `SharpProbe.pick_step], [`GapProfile.sufficient]),
    (`GapProfile.positive_dimensions,
     [`GapProfile.UnitWindow.descend, `GapProfile.fork_example, `GapProfile.finish_up, `GapProfile.Trail.fork, `GapProfile.Witness.realize, `GapProfile.Witness.upper, `GapProfile.compare_steps, `GapProfile.layer_witness], [`GapProfile.prior_necessary]),
    (`GapProfile.negative_dimensions,
     [`GapProfile.UnitWindow.unrelated, `GapProfile.pack_groups, `GapProfile.long_entry, `GapProfile.Entry.groups, `GapProfile.Entry.extend, `GapProfile.turns, `GapProfile.Layer.safe, `GapProfile.choose_slots, `GapProfile.sorted_heights], [`GapProfile.prior_necessary]),
    (`GapProfile.sharp_noise,
     [`SharpProbe.rank_agreement, `SharpProbe.generic_law, `SharpProbe.one_question], [`GapProfile.sufficient]),
    (`GapProfile.birth_inverse,
     [`GapProfile.collision_fits], [`GapProfile.noise_spectrum]),
    (`GapProfile.arithmetic_negative,
     [`GapProfile.capacity_iff, `GapProfile.negative_dimensions, `GapProfile.UnitWindow.descend], [`GapProfile.prior_suffices])]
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

#check PriceGrid.no_prior
#check PriceGrid.single_of_noise
#check PriceGrid.read_grid
#check PriceGrid.pair_of_accurate
#check GapProfile.noise_arithmetic
#check GapProfile.classification
#check GapProfile.sharp_noise
#check SharpProbe.single_threshold
#check SharpProbe.exact_threshold
#check SharpProbe.exact_flag_threshold
#check SharpProbe.invisible
#print PriceGrid.SingleExperiment
#print PriceGrid.NearGrid
#print PriceGrid.Pair
#print PriceGrid.Uncrossed
#print SharpProbe.RankLaw
#print SharpProbe.Identifiable
#print SharpProbe.compatible
#print GapProfile.GivenSubcuts
#print GapProfile.bestGap
#print axioms PriceGrid.no_prior
