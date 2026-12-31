import CantorBranches
import CantorReadings
import CantorSlopes
import CantorPins
import CantorTarget
import CriticalCosts
import CantorRows
import CantorLocal
import QuadTest
import QuadSpace
import QuadVariation
import QuadUniform
import QuadBuffer
import QuadScales
import QuadDistances
import QuadFamily
import BranchMass
import BoundaryBlocks
import BoundaryPower
import BinaryCode
import BinaryLaw
import BoundaryTarget
import CriticalWidth
import TreeAverage
import CriticalCost
import TreeEntropy
import CriticalRoot
import CriticalUnique
import FutureScore
import SurvivalTree
import SurvivalUpper
import RoundedLine
import SurvivalLower
import SurvivalRate
import HitProbability
import FirstPassage
import CarrierLength
import TreeLaplace
import TameScores
import LevelTail
import PathRates
import TopExponent
import WidthConcentration
import NullImages
import NarrowCone
import CertifiedLog
import CriticalDigits
import CriticalFinal
import InnerDigit
import GapContrast
import TreeVariance
import SquareDefect
import VarianceJoin
import FineDefect
import VarianceRate
import SurvivalPrice
import CoverCharge
import CrossingCover
import ThinBudget
import CheapDescendant
import LocalLower
import OptimalCritical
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
  let targets : List Name := [`CantorBranches, `CantorReadings, `CantorSlopes, `CantorPins, `CantorTarget, `CriticalCosts, `CantorRows, `CantorLocal, `QuadTest, `QuadSpace, `QuadVariation, `QuadUniform, `QuadBuffer, `QuadScales, `QuadDistances, `QuadFamily, `BranchMass, `BoundaryBlocks, `BoundaryPower, `BinaryCode, `BinaryLaw, `BoundaryTarget, `CriticalWidth, `TreeAverage, `CriticalCost, `TreeEntropy, `CriticalRoot, `CriticalUnique, `FutureScore, `SurvivalTree, `SurvivalUpper, `RoundedLine, `SurvivalLower, `SurvivalRate, `HitProbability, `FirstPassage, `CarrierLength, `TreeLaplace, `TameScores, `LevelTail, `PathRates, `TopExponent, `WidthConcentration, `NullImages, `NarrowCone, `CertifiedLog, `CriticalDigits, `CriticalFinal, `InnerDigit, `GapContrast, `TreeVariance, `SquareDefect, `VarianceJoin, `FineDefect, `VarianceRate, `SurvivalPrice, `CoverCharge, `CrossingCover, `ThinBudget, `CheapDescendant, `LocalLower, `OptimalCritical]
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
    (`Critical.Cantor.Walk.optimal_critical,
     [`Critical.Cantor.Walk.singular_critical, `Critical.Cantor.Walk.Centered.cover_estimate, `Critical.Cantor.Walk.Centered.rate_estimate, `Critical.Cantor.Walk.Centered.tree_variance], []),
    (`Critical.Cantor.Walk.Centered.rate_estimate,
     [`Critical.Cantor.Walk.Centered.variance_defect, `Critical.SquareDefect.Bound.limit, `Critical.SquareDefect.Bound.slopes, `Critical.SquareDefect.Bound.slope, `Critical.SquareDefect.Bound.multiple, `Critical.SquareDefect.balanced, `Critical.Cantor.Walk.joined_variance, `Critical.Cantor.Walk.split_variance, `Critical.Cantor.Walk.compare_pairs, `Critical.Cantor.Walk.Range.fine_center, `Critical.Cantor.Walk.Range.fine_avg, `Critical.Cantor.Walk.small_distortion, `Critical.Cantor.Walk.Centered.tree_variance, `Critical.Cantor.Walk.Centered.fork_variance, `Critical.Cantor.Walk.Centered.conditional_gap, `Critical.Cantor.Walk.Centered.inner_gap, `Critical.Cantor.Walk.inner_change, `Critical.Cantor.Walk.narrow_column, `Critical.Cantor.Walk.narrow, `Critical.Cantor.Walk.log_sandwich, `Critical.Cantor.Walk.digits], []),
    (`Critical.Cantor.Walk.Centered.cover_estimate,
     [`Critical.Cantor.Walk.crossing_cover, `Critical.Cantor.Walk.price_union, `Critical.Cantor.Walk.take_now, `Critical.Cantor.Walk.Centered.local_lower, `Critical.Cantor.Walk.Centered.window_below, `Critical.Cantor.Walk.Centered.lower_window, `Critical.Cantor.Walk.Centered.look_ahead, `Critical.Cantor.Walk.Centered.payment, `Critical.Cantor.Walk.Centered.window_at, `Critical.Cantor.Walk.Centered.barrier, `Critical.Cantor.Walk.paid_alive, `Critical.Cantor.Walk.live_measure, `Critical.Cantor.Walk.hit_mass, `Critical.Cantor.Walk.cheap_payment, `Critical.Cantor.Walk.Centered.cheap_descendant, `Critical.Cantor.Walk.side_not_lost, `Critical.Cantor.Walk.cheap_side, `Critical.Cantor.Walk.prices_split], []),
    (`Critical.Cantor.Walk.singular_critical,
     [`Critical.Cantor.Walk.actual, `Critical.Cantor.Walk.first_unit, `Critical.Cantor.Walk.op_comp, `Critical.Cantor.Walk.diameter, `Critical.Cantor.Walk.height, `Critical.Cantor.Walk.column, `Critical.Cantor.Walk.top_row, `Critical.Cantor.Walk.rows, `Critical.Cantor.Walk.distortion, `Critical.Cantor.Walk.size_step, `Critical.Cantor.Walk.mass_append, `Critical.Cantor.Walk.Range.after, `Critical.Cantor.Walk.Range.join, `Critical.Cantor.Walk.Range.almost, `Critical.Cantor.Walk.Range.multiples, `Critical.Cantor.Walk.Centered.rate, `Critical.Cantor.Walk.unique_rate, `Critical.Cantor.Walk.critical_iff, `Critical.Cantor.Walk.CriticalRate.unique, `Critical.Cantor.Walk.CriticalRate.not_less, `Critical.Cantor.Walk.entropy_strict, `Critical.Cantor.Walk.scale_mono, `Critical.Cantor.Walk.change_bit, `Critical.Cantor.Walk.centered_exists, `Critical.Cantor.Walk.tests_nonempty, `Critical.Cantor.Walk.finite_root, `Critical.Cantor.Walk.cont_mean, `Critical.Cantor.Walk.upper_sign, `Critical.Cantor.Walk.lower_sign, `Critical.Cantor.Walk.Range.information, `Critical.Cantor.Walk.Range.formula, `Critical.Cantor.Walk.almost_sure, `Critical.Cantor.Walk.tracks, `Critical.Cantor.Walk.PathCritical, `Critical.Cantor.Walk.path_iff, `Critical.Cantor.Walk.rate_of_exponent, `Critical.Cantor.Walk.deviation_avg, `Critical.Cantor.Walk.single_change, `Critical.Cantor.Walk.Range.width_tame, `Critical.Cantor.Walk.rates, `Critical.Cantor.Walk.op_limit, `Critical.Cantor.Walk.small_rate, `Critical.Cantor.Walk.high_rare, `Critical.Cantor.Walk.markov, `Critical.Cantor.Walk.tail_bound, `Critical.Cantor.Walk.Tame.laplace, `Critical.Cantor.Walk.combine_exp, `Critical.Cantor.Walk.single_mgf, `Critical.Cantor.Walk.exp_majorant, `Critical.Cantor.Walk.Centered.score_tame, `Critical.Cantor.Walk.Centered.balance_tame, `Critical.Cantor.Walk.digits, `Critical.Cantor.Walk.critical_signs, `Critical.Cantor.Walk.reform, `Critical.Cantor.Walk.log_first_high, `Critical.Cantor.Walk.log_second_low, `Critical.Cantor.Walk.log_unit, `Critical.Cantor.Walk.log_sandwich, `Critical.Cantor.Walk.Centered.test, `Critical.Cantor.Walk.drift_sums, `Critical.Cantor.Walk.step_bounds, `Critical.Cantor.Walk.accurate, `Critical.Cantor.Walk.narrow, `Critical.Cantor.Walk.waiting_estimates, `Critical.Cantor.Walk.unhit, `Critical.Cantor.Walk.hit_mass, `Critical.Cantor.Walk.hit_next, `Critical.Cantor.Walk.Centered.two_sided, `Critical.Cantor.Walk.Centered.survival_lower, `Critical.Cantor.Walk.Centered.survival_upper, `Critical.Cantor.Walk.Centered.barrier, `Critical.Cantor.Walk.Fork.pays, `Critical.Cantor.Walk.Centered.comparison, `Critical.Cantor.Walk.Fork.reward, `Critical.Cantor.Walk.Fork.loss, `Critical.Cantor.Walk.rounded_step, `Critical.Cantor.Walk.square_ramp, `Critical.Cantor.Walk.Range.retreat, `Critical.Cantor.Walk.Centered.fork, `Critical.Cantor.Walk.Centered.variance, `Critical.Cantor.Walk.Centered.upper, `Critical.Cantor.Walk.Centered.lower, `Critical.Cantor.Walk.common_carrier, `Critical.Cantor.Walk.first_cover, `Critical.Cantor.Walk.apart, `Critical.Cantor.Walk.short_equal, `Critical.Cantor.Walk.take_mem, `Critical.Cantor.Walk.sum_diameters, `Critical.Cantor.Walk.passage_size, `Critical.Cantor.Walk.small_at_hit, `Critical.Cantor.Walk.length_zero, `Critical.Cantor.Walk.cover_cost, `Critical.Cantor.Walk.carrier_full, `Critical.Cantor.Walk.ever_full, `Critical.Cantor.Walk.Centered.hit, `Critical.Cantor.Walk.source_mass, `Critical.Cantor.Walk.all_images, `Critical.Cantor.Walk.explicit_images, `Critical.Cantor.Walk.smooth_image, `Critical.Cantor.Walk.analytic_image, `Critical.Cantor.Walk.polynomial_lip, `Critical.Cantor.Walk.distance_lip, `Critical.Cantor.Walk.square_coord, `Critical.Cantor.Walk.singular_image, `Critical.Cantor.Walk.null_image, `Critical.Cantor.Walk.image_measurable, `Critical.Cantor.Walk.at_bias, `Critical.Cantor.Tree.uniform_observations, `Critical.Cantor.Tree.cylinder_product, `Critical.Cantor.Tree.code_preimage, `Critical.Cantor.Tree.label_unique, `Critical.Cantor.Quad.all_scales, `Critical.Cantor.Tree.boundary, `Critical.Cantor.Tree.exact_support, `Critical.Cantor.attractor, `Critical.Cantor.unique], [`Critical.Costs.fluctuation]),
    (`Critical.Cantor.Tree.example_quantitative,
     [`Critical.Cantor.Tree.uniform_observations, `Critical.Cantor.Tree.exact_support, `Critical.Cantor.Tree.charges, `Critical.Cantor.Tree.boundary, `Critical.Cantor.Tree.common, `Critical.Cantor.Tree.inside_ae, `Critical.Cantor.Tree.power, `Critical.Cantor.Tree.exponent, `Critical.Cantor.Tree.geometric, `Critical.Cantor.Tree.decay, `Critical.Cantor.Tree.save, `Critical.Cantor.Tree.missing, `Critical.Cantor.Tree.mass_split, `Critical.Cantor.Tree.event_split, `Critical.Cantor.Tree.Balanced.path, `Critical.Cantor.Tree.bernoulli_prob, `Critical.Cantor.Tree.bernoulli_balanced, `Critical.Cantor.Tree.draw_balanced, `Critical.Cantor.Tree.next_mass, `Critical.Cantor.Tree.cylinder_product, `Critical.Cantor.Tree.code_cont, `Critical.Cantor.Tree.code_preimage, `Critical.Cantor.Tree.code_mem, `Critical.Cantor.Tree.label_unique, `Critical.Cantor.Tree.limit_exists, `Critical.Cantor.Quad.all_scales, `Critical.Cantor.Quad.from_square, `Critical.Cantor.Quad.return_radius, `Critical.Cantor.Quad.square_gap, `Critical.Cantor.Quad.squared_width, `Critical.Cantor.Quad.all_quadratics, `Critical.Cantor.Quad.at_scale, `Critical.Cantor.Quad.descend, `Critical.Cantor.Quad.at_child, `Critical.Cantor.Quad.families, `Critical.Cantor.Quad.distance_family, `Critical.Cantor.Quad.lift_buffer, `Critical.Cantor.Quad.uniform_buffer, `Critical.Cantor.Quad.panel, `Critical.Cantor.Quad.margin, `Critical.Cantor.Quad.all_coeff, `Critical.Cantor.Quad.on_sphere, `Critical.Cantor.Quad.stable, `Critical.Cantor.Quad.good, `Critical.Cantor.Quad.eval_test, `Critical.Cantor.Quad.detects, `Critical.Cantor.Quad.distinct, `Critical.Cantor.Quad.slopes_ne, `Critical.Cantor.Quad.variation, `Critical.Cantor.Quad.child, `Critical.Cantor.Quad.onto, `Critical.Cantor.Quad.post, `Critical.Cantor.attractor, `Critical.Cantor.unique, `Critical.Cantor.Attractor.separation, `Critical.Cantor.Reading.interval], []),
    (`Critical.Cantor.example_local,
     [`Critical.Cantor.attractor, `Critical.Cantor.contract, `Critical.Cantor.unique, `Critical.Cantor.Attractor.separation, `Critical.Cantor.dense_interior, `Critical.Cantor.distance_continuous, `Critical.Cantor.local_intervals, `Critical.Cantor.Attractor.inside, `Critical.Cantor.Attractor.coding, `Critical.Cantor.cylinder_interval, `Critical.Cantor.word_square, `Critical.Cantor.word_dist, `Critical.Cantor.Tested.interval, `Critical.Cantor.Tested.nonzero, `Critical.Cantor.tested_word, `Critical.Cantor.coords, `Critical.Cantor.PositiveRow.extend, `Critical.Cantor.PositiveRow.step, `Critical.Cantor.PositiveRow.square, `Critical.Cantor.positive_score, `Critical.Cantor.Leading.interval, `Critical.Cantor.Reading.interval], [`Critical.Cantor.every_centre, `Critical.Cantor.some_test]),
    (`Critical.Cantor.example_exists,
     [`Critical.Cantor.attractor, `Critical.Cantor.contract, `Critical.Cantor.follow, `Critical.Cantor.near, `Critical.Cantor.unique, `Critical.Cantor.Attractor.separation, `Critical.Cantor.Attractor.height, `Critical.Cantor.Attractor.bounded, `Critical.Cantor.every_centre, `Critical.Cantor.square_interval, `Critical.Cantor.some_test, `Critical.Cantor.test_data, `Critical.Cantor.start_data, `Critical.Cantor.square_lipschitz, `Critical.Cantor.Leading.interval, `Critical.Cantor.Leading.up_interval, `Critical.Cantor.Leading.increases, `Critical.Cantor.Leading.first, `Critical.Cantor.Leading.second, `Critical.Cantor.Leading.last, `Critical.Cantor.Leading.transverse, `Critical.Cantor.Leading.square, `Critical.Cantor.Reading.interval, `Critical.Cantor.Reading.trap, `Critical.Cantor.Reading.cover, `Critical.Cantor.Reading.order, `Critical.Cantor.Attractor.anchor, `Critical.Cantor.overlaps, `Critical.Cantor.right_end, `Critical.Cantor.left_forward, `Critical.Cantor.right_forward, `Critical.Cantor.left_dist, `Critical.Cantor.right_dist], []),
    (`Critical.Cantor.Reading.interior_piece,
     [`Critical.Cantor.Reading.child₀, `Critical.Cantor.Reading.child₁, `Critical.Cantor.Reading.order, `Critical.Cantor.Reading.interval, `Critical.Cantor.overlaps, `Critical.Cantor.right_end], []),
    (`Critical.Costs.fluctuation,
     [`Critical.Costs.minimize, `Critical.Costs.scalar_tests, `Critical.Costs.direction], [])]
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

#check Critical.Cantor.example_exists
#print axioms Critical.Cantor.example_exists
#check Critical.Cantor.Reading.interior_piece
#print axioms Critical.Cantor.Reading.interior_piece
#check Critical.Costs.fluctuation
#print axioms Critical.Costs.fluctuation
#print Critical.Cantor.left
#print Critical.Cantor.right
#print Critical.Cantor.drift
#print Critical.Cantor.Attractor
#print Critical.Cantor.distance
#print Critical.Cantor.square
#check Critical.Cantor.Walk.singular_critical
#print axioms Critical.Cantor.Walk.singular_critical
#check Critical.Cantor.Tree.example_quantitative
#print axioms Critical.Cantor.Tree.example_quantitative
#check Critical.Cantor.example_local
#print axioms Critical.Cantor.example_local
#print Critical.Cantor.Quad.eval
#print Critical.Cantor.Quad.Rep
#print Critical.Cantor.Quad.Intervals
#print Critical.Cantor.Tree.cyl
#print Critical.Cantor.Tree.Balanced
#print Critical.Cantor.Tree.band
#print Critical.Cantor.Tree.Estimate
#print Critical.Cantor.Tree.Observations
#print Critical.Cantor.Tree.code
#print Critical.Cantor.Tree.draw
#print Critical.Cantor.Tree.coin
#print Critical.Cantor.Tree.bernoulli
#print Critical.Cantor.Walk.Path
#print Critical.Cantor.Walk.weight
#print Critical.Cantor.Walk.mass
#print Critical.Cantor.Walk.size
#print Critical.Cantor.Walk.op
#print Critical.Cantor.Walk.bounds
#print Critical.Cantor.Walk.Range
#print Critical.Cantor.Walk.ent
#print Critical.Cantor.Walk.excess
#print Critical.Cantor.Walk.avg
#print Critical.Cantor.Walk.scaleSum
#print Critical.Cantor.Walk.CriticalRate
#print Critical.Cantor.Walk.source
#print Critical.Cantor.Walk.Reads
#print Critical.Cantor.Walk.EqualRates
#print Critical.Cantor.Walk.PathCritical
#print Critical.Cantor.Walk.Passage
#print Critical.Cantor.Walk.hitSet
#print Critical.Cantor.Walk.reached
#print Critical.Cantor.Walk.Waiting
#print Critical.Cantor.Walk.ever
#print Critical.Cantor.Walk.carrier
#print Critical.Cantor.Walk.Simultaneous
#check Critical.Cantor.Walk.optimal_critical
#print axioms Critical.Cantor.Walk.optimal_critical
#check Critical.Cantor.Walk.Centered.rate_estimate
#print axioms Critical.Cantor.Walk.Centered.rate_estimate
#check Critical.Cantor.Walk.Centered.cover_estimate
#print axioms Critical.Cantor.Walk.Centered.cover_estimate
#print Critical.Cantor.Walk.treeVar
#print Critical.Cantor.Walk.totalVar
#print Critical.Cantor.Walk.VarianceRate
#print Critical.Cantor.Walk.covered
#print Critical.Cantor.Walk.price
#print Critical.Cantor.Walk.Affordable
#print Critical.Cantor.Walk.CoverEstimate
