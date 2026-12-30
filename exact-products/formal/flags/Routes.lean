import FlagCollision
import FlagGap
import FlagMoments
import FlagTight
import Posterior
import Energy
import ListTransfer
import Oscillation
import Taper
import Frequency
import Shells
import Convolution
import Rectangle
import TwoScale
import Averaged
import Comparison
import Margin
import Nested
import Adjacent
import PriceCut
import BlockThreshold
import BlockPrice
import ClosedCost
import AllCosts
import DirectedFee
import StrictDepth
import MatrixWalk
import AffinePrice
import FirstCut
import RareEvent
import FibreEvent
import CutTube
import Propagation
import CountableTests
import Predictable
import SampledDensity
import SampledLimit
import VisibleCosts
import PriceDual
import RelativeCosts
import MixedColumn
import JoinLoss
import ExteriorProfile
import GuardHeight
import TranslationRead
import ConditionalLists
import BlockEntropy
import ReadBlocks
import JointCosts
import JointProgram
import JointDual
import RationalBills
import FreshSuffix
import TwoPrefixes
import ChooseAxis
import OffsetSurprise
import TwoCutoffs
import AngleTests
import AugmentedCap
import FullLinear
import MinimalAffine
import AugmentedFormula
import JointGrid
import GridAllocation
import GridScores
import GridPivot
import GridSchedule
import GridWindow
import LevelKernel
import LevelLimit
import RivalMass
import UpdatedLaw
import UpdateCost
import UpdateLimit
import SurpriseBalance
import OneSidedBalance
import CellIncrement
import CappedPaths
import CappedEntropy
import CappedReports
import CappedLimit
import StoppedCover
import PredictorCost
import FiniteDescendants
import FailureCost
import ParentList
import FibreCharge
import PrefixRatio
import AllPrefixes
import ClippedSquare
import BlockIncrease
import BlockVisits
import GridOccupation
import ZeroDensity
import JumpBound
import JumpEvents
import StripSum
import WindowStep
import WalkSteps
import WalkVariance
import SlopeGain
import WalkSpread
import WalkWindow
import WindowPower
import Delocalization
import ConditionalWindow
import TruncatedMoment
import CrossingWindow
import RationalRemainder
import TimeWeight
import WeightedError
import RationalStep
import OffCentre
import SampleSurprise
import WindowTransfer
import AngularCosts
import AngularTransfer
import TwoPairs
import RankLists
import ProbeMenu
import RobustProbe
import ColumnRanks
import RankSchedule
import ProbeRecovery
import HingeValue
import FiniteJump
import HingeUpper
import HingeLower
import Packet
import HingeChord
import JumpDirection
import JumpChord
import JumpLimit
import JumpOperator
import RadialConvex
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
  let targets : List Name := [`PadicOverlap.Cell, `PadicOverlap.Denominator, `PadicOverlap.Rectangle, `PadicOverlap.RootBound, `PadicOverlap.Cover, `PadicOverlap.Mistakes, `PadicOverlap.Product, `PadicOverlap.Masks, `PadicOverlap.Sample, `DiagonalOverlap.Mean, `PadicOverlap.EntropyBound, `PadicOverlap.Additive, `DiagonalDimension.Mass, `DiagonalDimension.Posterior, `DiagonalDimension.Kraft, `DiagonalDimension.Chain, `FlagCollision, `FlagGap, `FlagMoments, `FlagTight, `Posterior, `Energy, `ListTransfer, `Oscillation, `Taper, `Frequency, `Shells, `Convolution, `Rectangle, `TwoScale, `Averaged, `Comparison, `Margin, `Nested, `Adjacent, `PriceCut, `BlockThreshold, `BlockPrice, `ClosedCost, `AllCosts, `DirectedFee, `StrictDepth, `MatrixWalk, `AffinePrice, `FirstCut, `RareEvent, `FibreEvent, `CutTube, `Propagation, `CountableTests, `Predictable, `SampledDensity, `SampledLimit, `VisibleCosts, `PriceDual, `RelativeCosts, `MixedColumn, `JoinLoss, `ExteriorProfile, `GuardHeight, `TranslationRead, `ConditionalLists, `BlockEntropy, `ReadBlocks, `JointCosts, `JointProgram, `JointDual, `RationalBills, `FreshSuffix, `TwoPrefixes, `ChooseAxis, `OffsetSurprise, `TwoCutoffs, `AngleTests, `AugmentedCap, `FullLinear, `MinimalAffine, `AugmentedFormula, `JointGrid, `GridAllocation, `GridScores, `GridPivot, `GridSchedule, `GridWindow, `LevelKernel, `LevelLimit, `RivalMass, `UpdatedLaw, `UpdateCost, `UpdateLimit, `SurpriseBalance, `OneSidedBalance, `CellIncrement, `CappedPaths, `CappedEntropy, `CappedReports, `CappedLimit, `StoppedCover, `PredictorCost, `FiniteDescendants, `FailureCost, `ParentList, `FibreCharge, `PrefixRatio, `AllPrefixes, `ClippedSquare, `BlockIncrease, `BlockVisits, `GridOccupation, `ZeroDensity, `JumpBound, `JumpEvents, `StripSum, `WindowStep, `WalkSteps, `WalkVariance, `SlopeGain, `WalkSpread, `WalkWindow, `WindowPower, `Delocalization, `ConditionalWindow, `TruncatedMoment, `CrossingWindow, `RationalRemainder, `TimeWeight, `WeightedError, `RationalStep, `OffCentre, `SampleSurprise, `WindowTransfer, `AngularCosts, `AngularTransfer, `TwoPairs, `RankLists, `ProbeMenu, `RobustProbe, `ColumnRanks, `RankSchedule, `ProbeRecovery, `HingeValue, `FiniteJump, `HingeUpper, `HingeLower, `Packet, `HingeChord, `JumpDirection, `JumpChord, `JumpLimit, `JumpOperator, `RadialConvex]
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
    (`FlagRecovery.no_common,
     [`FlagRecovery.common, `FlagRecovery.upper, `FlagRecovery.lower], []),
    (`FlagRecovery.Slope.one_step,
     [`FlagRecovery.Slope.Differences.rigid, `FlagRecovery.Slope.Differences.fourthSum, `FlagRecovery.Slope.Differences.secondSum, `FlagRecovery.Slope.coboundary_tight, `FlagRecovery.Slope.truncate], []),
    (`FlagRecovery.Posterior.posterior_bound,
     [`FlagRecovery.Posterior.variational, `FlagRecovery.Posterior.transfer, `FlagRecovery.Posterior.envelope_bound, `FlagRecovery.Posterior.dominate], []),
    (`FlagRecovery.Energy.two_scale_list,
     [`FlagRecovery.Energy.list_cover, `FlagRecovery.Energy.transfer_list, `FlagRecovery.Posterior.transfer, `FlagRecovery.Energy.two_scale_energy, `FlagRecovery.Energy.majorizes, `FlagRecovery.Energy.collision, `FlagRecovery.Energy.convolution, `FlagRecovery.Energy.taper_lower, `FlagRecovery.Energy.taper_formula, `FlagRecovery.Energy.slice, `FlagRecovery.Energy.low_prob, `FlagRecovery.Energy.split, `FlagRecovery.Energy.pair_bound, `FlagRecovery.Energy.phase_bound], []),
    (`FlagRecovery.Nested.after_deletion,
     [`FlagRecovery.Nested.margin, `FlagRecovery.Nested.two_depth, `FlagRecovery.Nested.collision, `FlagRecovery.Nested.pair, `FlagRecovery.Nested.envelope], []),
    (`FlagRecovery.Energy.one_frequency,
     [`FlagRecovery.Energy.one_paid, `FlagRecovery.Energy.two_scale_list, `FlagRecovery.Energy.transfer_list, `FlagRecovery.Energy.collision], []),
    (`FlagRecovery.Price.Family.all_costs,
     [`FlagRecovery.Price.Family.erase_closed, `FlagRecovery.Price.Family.descend, `FlagRecovery.Price.Family.minimum, `FlagRecovery.Price.Family.witness, `FlagRecovery.Price.Family.minimal, `FlagRecovery.Price.adjacent, `FlagRecovery.Price.vary, `FlagRecovery.Price.rigid_block, `FlagRecovery.Price.normalize, `FlagRecovery.Price.only_inside_ties, `FlagRecovery.Price.add_critical, `FlagRecovery.Price.choose_price, `FlagRecovery.Price.pivot, `FlagRecovery.Price.select_level], []),
    (`FlagRecovery.Hidden.Window.only_one,
     [`FlagRecovery.Hidden.Window.Walk.many, `FlagRecovery.Hidden.Window.Walk.one, `FlagRecovery.Hidden.Window.Walk.positive, `FlagRecovery.Hidden.Window.sole, `FlagRecovery.Hidden.Window.strict, `FlagRecovery.Hidden.extend, `FlagRecovery.Hidden.triangle, `FlagRecovery.Hidden.attained, `FlagRecovery.Hidden.upper], []),
    (`FlagRecovery.Price.Family.prefix_cost,
     [`FlagRecovery.Price.Family.prefix_closed, `FlagRecovery.Price.Family.union_closed, `FlagRecovery.Price.strict_cost, `FlagRecovery.Price.Family.descend, `FlagRecovery.Price.Family.erase_closed], []),
    (`FlagRecovery.Price.Family.affine_budget,
     [`FlagRecovery.Price.Family.recovery, `FlagRecovery.Price.Family.first_cut, `FlagRecovery.Price.Family.column_open, `FlagRecovery.Price.rigid_block, `FlagRecovery.Price.Family.prefix_closed, `FlagRecovery.Posterior.incompatible, `FlagRecovery.Posterior.fibre_cover, `FlagRecovery.Posterior.frozen_crossing, `FlagRecovery.Posterior.solve_tail, `FlagRecovery.Posterior.tube_width, `FlagRecovery.Posterior.covered_vanish, `FlagRecovery.Posterior.covered_bound, `FlagRecovery.Posterior.frozen, `FlagRecovery.Posterior.rare_event, `FlagRecovery.Posterior.event, `FlagRecovery.Posterior.variational], [`FlagRecovery.Posterior.posterior_bound, `FlagRecovery.Price.Family.all_costs]),
    (`FlagRecovery.Test.predict,
     [`FlagRecovery.Test.run, `FlagRecovery.Test.Update.bound, `FlagRecovery.Test.all_labels, `FlagRecovery.Test.integral_mix, `FlagRecovery.Test.subexp], []),
    (`FlagRecovery.Test.transfer,
     [`FlagRecovery.Test.Reading.bound, `FlagRecovery.Test.on_base, `FlagRecovery.Test.sampled, `FlagRecovery.Test.bounded_overlap, `FlagRecovery.Test.integral_mix, `FlagRecovery.Test.cell_fair, `FlagRecovery.Test.subexp], []),
    (`FlagRecovery.Greedy.exact_dual,
     [`FlagRecovery.Greedy.rank, `FlagRecovery.Greedy.cap, `FlagRecovery.Greedy.price, `FlagRecovery.Greedy.supporting, `FlagRecovery.Greedy.integral_value, `FlagRecovery.Greedy.pulse_value, `FlagRecovery.Greedy.split, `FlagRecovery.Greedy.gone], []),
    (`FlagRecovery.Price.Family.mixed,
     [`FlagRecovery.Price.Family.whole_mixed, `FlagRecovery.Price.Family.prefix_mixed, `FlagRecovery.Price.Family.closed_endpoint, `FlagRecovery.Price.Family.relative_cost, `FlagRecovery.Price.Family.relative_remove, `FlagRecovery.Price.Family.all_costs, `FlagRecovery.Price.Family.union_closed, `FlagRecovery.Posterior.incompatible, `FlagRecovery.Price.Family.descend], []),
    (`FlagRecovery.Block.Weight.dominate,
     [`FlagRecovery.Block.Weight.end_charges, `FlagRecovery.Block.Weight.telescope], []),
    (`FlagRecovery.Block.Places.read_translation,
     [`FlagRecovery.Block.Places.unique, `FlagRecovery.Block.Places.shrink_guard, `FlagRecovery.Block.Places.cancel_guard, `FlagRecovery.Block.Places.guard, `FlagRecovery.Block.Places.height_comparison, `FlagRecovery.Block.Places.negative_cost, `FlagRecovery.Block.Places.integrated, `FlagRecovery.Block.Frames.read_left, `FlagRecovery.Block.Frames.cancel, `FlagRecovery.Block.Frames.diagonal_bound, `FlagRecovery.Block.Frames.column_bound, `FlagRecovery.Block.Profile.single, `FlagRecovery.Block.Profile.diff, `FlagRecovery.Block.Weight.nonneg], []),
    (`FlagRecovery.Block.read_blocks,
     [`FlagRecovery.Block.retained, `FlagRecovery.Block.list_chain, `FlagRecovery.Block.remaining, `FlagRecovery.Block.fallback, `FlagRecovery.Block.listed, `FlagRecovery.Block.fibre_lists, `FlagRecovery.Block.positive_list, `FlagRecovery.Block.Occurrence.fee, `FlagRecovery.Block.Occurrence.recover, `FlagRecovery.Block.Places.read_translation, `FlagRecovery.Block.Places.integrated, `FlagRecovery.Block.Frames.read_left, `DiagonalDimension.CE_chain, `DiagonalDimension.CE_le, `DiagonalDimension.kraft, `DiagonalDimension.CE_eq], []),
    (`FlagRecovery.Joint.rational_joint,
     [`FlagRecovery.Joint.exact_joint, `FlagRecovery.Joint.approach, `FlagRecovery.Joint.lower_fee, `FlagRecovery.Joint.best, `FlagRecovery.Joint.spend_total, `FlagRecovery.Joint.spend_flags, `FlagRecovery.Joint.spend_full, `FlagRecovery.Joint.feasible, `FlagRecovery.Joint.weak, `FlagRecovery.Joint.linear_cap, `FlagRecovery.Joint.integral, `FlagRecovery.Joint.step, `FlagRecovery.Joint.split_point, `FlagRecovery.Joint.split_flag, `FlagRecovery.Greedy.pulse_value], []),
    (`FlagRecovery.Cover.two_prefixes,
     [`FlagRecovery.Cover.Matched.pass, `FlagRecovery.Cover.Stage.pass, `FlagRecovery.Cover.weights, `FlagRecovery.Cover.cells, `FlagRecovery.Test.all_labels, `FlagRecovery.Test.bounded_overlap, `FlagRecovery.Test.subexp], []),
    (`FlagRecovery.Clock.choose_interval,
     [`FlagRecovery.Clock.choose, `FlagRecovery.Clock.short, `FlagRecovery.Clock.both_fine, `FlagRecovery.Block.list_chain, `DiagonalDimension.CE_condition, `DiagonalDimension.CE_chain], []),
    (`FlagRecovery.Clock.offset_total,
     [`FlagRecovery.Clock.history, `FlagRecovery.Block.list_chain, `DiagonalDimension.CE_coarse], []),
    (`FlagRecovery.Price.Family.augmented,
     [`FlagRecovery.Price.Family.cap_form, `FlagRecovery.Price.Family.upper_cap, `FlagRecovery.Price.Family.minimal_augmented, `FlagRecovery.Price.Family.cheap, `FlagRecovery.Price.Family.expose_shorter, `FlagRecovery.Price.Family.pay_exposed, `FlagRecovery.Gain.Tests.full, `FlagRecovery.Gain.Comparison.bound, `FlagRecovery.Gain.mean, `FlagRecovery.Gain.at_point, `FlagRecovery.Posterior.rare_event, `FlagRecovery.Price.Family.witness_cap, `FlagRecovery.Price.Family.minimum, `FlagRecovery.Price.vary, `FlagRecovery.Price.rigid_block], []),
    (`FlagRecovery.Lag.schedule,
     [`FlagRecovery.Lag.switch_level, `FlagRecovery.Lag.meet, `FlagRecovery.Lag.same_score, `FlagRecovery.Lag.opposite, `FlagRecovery.Lag.sum_scores, `FlagRecovery.Lag.allocate, `FlagRecovery.Lag.enough, `FlagRecovery.Lag.rows, `FlagRecovery.Lag.one_row, `FlagRecovery.Lag.synchronous, `FlagRecovery.Lag.valid, `FlagRecovery.Lag.bit, `DiagonalDimension.CE_coarse], []),
    (`FlagRecovery.Lag.window,
     [`FlagRecovery.Lag.interval, `FlagRecovery.Lag.telescope, `FlagRecovery.Lag.prefix_step, `FlagRecovery.Lag.valid, `FlagRecovery.Lag.bit], []),
    (`FlagRecovery.Level.tiers,
     [`FlagRecovery.Level.finite, `FlagRecovery.Level.scaled, `FlagRecovery.Level.rectangle, `FlagRecovery.Level.factor, `FlagRecovery.Level.row, `FlagRecovery.Level.column, `FlagRecovery.Level.line], []),
    (`FlagRecovery.Roster.competitors,
     [`FlagRecovery.Roster.one, `FlagRecovery.Roster.one_cell, `FlagRecovery.Roster.total], []),
    (`FlagRecovery.Posterior.Update.replaced,
     [`FlagRecovery.Posterior.Update.cost, `FlagRecovery.Posterior.Update.likelihood, `FlagRecovery.Posterior.Update.same, `FlagRecovery.Posterior.Update.density, `FlagRecovery.Posterior.Update.original, `FlagRecovery.Posterior.Update.middle, `FlagRecovery.Posterior.unweight, `FlagRecovery.Posterior.rare_event], []),
    (`FlagRecovery.Balance.increment,
     [`FlagRecovery.Balance.debit, `FlagRecovery.Balance.comparison, `FlagRecovery.Balance.trimmed_zero, `FlagRecovery.Balance.between, `FlagRecovery.Balance.finite], []),
    (`FlagRecovery.Cap.sublinear,
     [`FlagRecovery.Cap.Report.average, `FlagRecovery.Cap.Accounts.restore, `FlagRecovery.Cap.recover, `FlagRecovery.Cap.excess, `FlagRecovery.Cap.dichotomy, `FlagRecovery.Cap.positive], []),
    (`FlagRecovery.Cap.child_failures,
     [`FlagRecovery.Cap.Tree.fees, `FlagRecovery.Cap.stopped, `FlagRecovery.Cap.Tree.expensive, `FlagRecovery.Cap.Tree.light, `FlagRecovery.Cap.Tree.chain, `FlagRecovery.Cap.Tree.conservation, `FlagRecovery.Cap.Tree.leaf, `FlagRecovery.Cap.Tree.full, `FlagRecovery.Cap.Tree.bound, `FlagRecovery.Cap.bill_mul, `FlagRecovery.Cap.price, `FlagRecovery.Cap.predict, `FlagRecovery.Cap.competing], []),
    (`FlagRecovery.Cap.parent_failures,
     [`FlagRecovery.Cap.reuse, `FlagRecovery.Cap.Tree.expensive, `FlagRecovery.Cap.Tree.light, `FlagRecovery.Cap.Tree.chain, `FlagRecovery.Cap.Tree.conservation, `FlagRecovery.Cap.Tree.leaf, `FlagRecovery.Cap.Tree.full, `FlagRecovery.Cap.Tree.bound, `FlagRecovery.Cap.bill_mul, `FlagRecovery.Cap.price, `FlagRecovery.Cap.predict, `FlagRecovery.Cap.competing], []),
    (`FlagRecovery.Charge.all_intervals,
     [`FlagRecovery.Charge.many, `FlagRecovery.Charge.one, `FlagRecovery.Charge.finite, `FlagRecovery.Charge.Trial.fair, `FlagRecovery.Charge.fibre, `FlagRecovery.Charge.normalized, `FlagRecovery.Charge.disintegrate, `FlagRecovery.Charge.by_cell], []),
    (`FlagRecovery.Occupation.sparse,
     [`FlagRecovery.Occupation.interpolate, `FlagRecovery.Occupation.subcount, `FlagRecovery.Occupation.Blocks.mesh, `FlagRecovery.Occupation.Blocks.expectation, `FlagRecovery.Occupation.end_terms, `FlagRecovery.Occupation.increase, `FlagRecovery.Occupation.mean_zero, `FlagRecovery.Occupation.jump, `FlagRecovery.Occupation.tangent, `FlagRecovery.Occupation.best, `FlagRecovery.Occupation.paths], []),
    (`FlagRecovery.SmallBall.delocalization,
     [`FlagRecovery.SmallBall.Walk.power, `FlagRecovery.SmallBall.Parameters.exponent_pos, `FlagRecovery.SmallBall.Parameters.power, `FlagRecovery.SmallBall.Parameters.calibration, `FlagRecovery.SmallBall.Walk.iterate, `FlagRecovery.SmallBall.Walk.step, `FlagRecovery.SmallBall.Walk.block, `FlagRecovery.SmallBall.Walk.spread, `FlagRecovery.SmallBall.Walk.accumulated, `FlagRecovery.SmallBall.Walk.gain, `FlagRecovery.SmallBall.Walk.central, `FlagRecovery.SmallBall.Walk.variance, `FlagRecovery.SmallBall.Walk.test_step, `FlagRecovery.SmallBall.local_gain, `FlagRecovery.Occupation.best, `FlagRecovery.SmallBall.Jump.contract, `FlagRecovery.SmallBall.Jump.partial_sum, `FlagRecovery.SmallBall.Jump.near, `FlagRecovery.SmallBall.Jump.strip, `FlagRecovery.SmallBall.close, `FlagRecovery.SmallBall.far, `FlagRecovery.SmallBall.outward, `FlagRecovery.SmallBall.next_strip, `FlagRecovery.SmallBall.savings_limit], []),
    (`FlagRecovery.SmallBall.crossing,
     [`FlagRecovery.SmallBall.segment, `FlagRecovery.SmallBall.fourth_to_cap, `FlagRecovery.SmallBall.fourth_to_square, `FlagRecovery.SmallBall.Walk.conditional, `FlagRecovery.SmallBall.Walk.restart, `FlagRecovery.SmallBall.Walk.power, `FlagRecovery.SmallBall.choose, `FlagRecovery.SmallBall.Walk.iterate, `FlagRecovery.SmallBall.Jump.contract], []),
    (`FlagRecovery.SmallBall.Walk.off_centre,
     [`FlagRecovery.SmallBall.Walk.restart, `FlagRecovery.SmallBall.Walk.window, `FlagRecovery.SmallBall.Walk.iterate_weight, `FlagRecovery.SmallBall.Walk.rational, `FlagRecovery.Barrier.weighted, `FlagRecovery.Barrier.control, `FlagRecovery.Barrier.retained, `FlagRecovery.Barrier.room, `FlagRecovery.Barrier.complement, `FlagRecovery.Barrier.remainder, `FlagRecovery.Barrier.decrease, `FlagRecovery.Barrier.decay, `FlagRecovery.Occupation.mean_zero], [`FlagRecovery.SmallBall.Jump.contract, `FlagRecovery.SmallBall.Walk.power, `FlagRecovery.SmallBall.Walk.step]),
    (`FlagRecovery.Charge.Window.all_choices,
     [`FlagRecovery.Charge.Window.path_limit, `FlagRecovery.Charge.Window.comparisons, `FlagRecovery.Charge.Window.total_loss, `FlagRecovery.Charge.Window.bill, `FlagRecovery.Charge.Window.bill_error, `FlagRecovery.Charge.Window.Accounting.total, `FlagRecovery.Charge.Window.ends, `FlagRecovery.Charge.Window.cost, `FlagRecovery.Charge.Window.cap, `FlagRecovery.Charge.Window.transfer, `FlagRecovery.Charge.JointCell.chain, `FlagRecovery.Charge.Cells.nonnegative, `FlagRecovery.Charge.simultaneous, `FlagRecovery.Charge.Cells.compare, `FlagRecovery.Charge.Cells.log_ratio, `FlagRecovery.Charge.all_intervals, `FlagRecovery.Charge.Trial.fair, `FlagRecovery.Charge.fibre], []),
    (`FlagRecovery.TwoPairs.certificate,
     [`FlagRecovery.TwoPairs.optimal, `FlagRecovery.TwoPairs.primal, `FlagRecovery.TwoPairs.dual, `FlagRecovery.TwoPairs.weak, `FlagRecovery.TwoPairs.one_class, `FlagRecovery.TwoPairs.unique, `FlagRecovery.TwoPairs.unique_prices], []),
    (`FlagRecovery.Probe.Columns.all_ranks,
     [`FlagRecovery.Probe.Columns.schedule, `FlagRecovery.Probe.Columns.greedy, `FlagRecovery.Probe.Columns.rank_union, `FlagRecovery.Probe.Columns.subset_free, `FlagRecovery.Probe.Columns.add_rank, `FlagRecovery.Probe.Columns.insert_space, `FlagRecovery.Probe.Columns.arrange, `FlagRecovery.Probe.Columns.list_count, `FlagRecovery.Probe.Columns.list_sum, `FlagRecovery.Probe.Menu.Tests.read_list, `FlagRecovery.Probe.Menu.Tests.detect, `FlagRecovery.Probe.Menu.Tests.read_one, `FlagRecovery.Probe.Menu.Tests.recover, `FlagRecovery.Probe.Menu.Tests.robust, `FlagRecovery.Probe.Menu.Tests.hit, `FlagRecovery.Probe.Menu.Tests.within, `FlagRecovery.Probe.Menu.Tests.shortfall, `FlagRecovery.Probe.Menu.Prefix.cut, `FlagRecovery.Probe.Menu.Prefix.support, `FlagRecovery.Probe.Menu.obtain_rank, `FlagRecovery.Probe.Menu.bounded_below, `FlagRecovery.Probe.integer_gap, `FlagRecovery.Probe.supporting_cost, `FlagRecovery.Probe.split_loss, `FlagRecovery.Probe.dominance, `FlagRecovery.Probe.first_le, `FlagRecovery.Probe.drop_pair], []),
    (`FlagRecovery.Probe.Menu.Prefix.read_cost,
     [`FlagRecovery.Probe.Menu.Prefix.support, `FlagRecovery.Probe.Menu.Prefix.necessary, `FlagRecovery.Probe.Menu.Prefix.cut], []),
    (`FlagRecovery.Hinge.preserves,
     [`FlagRecovery.Hinge.continuous, `FlagRecovery.Hinge.convex, `FlagRecovery.Hinge.radial_decr, `FlagRecovery.Hinge.contract, `FlagRecovery.Hinge.scale, `FlagRecovery.Hinge.even, `FlagRecovery.Hinge.to_endpoint, `FlagRecovery.Hinge.chord_limit, `FlagRecovery.Hinge.payoff_limit, `FlagRecovery.Hinge.interior_support, `FlagRecovery.Hinge.shift_support, `FlagRecovery.Hinge.chord, `FlagRecovery.Hinge.displacement, `FlagRecovery.Hinge.line, `FlagRecovery.Hinge.alternative, `FlagRecovery.Hinge.three, `FlagRecovery.Hinge.acting, `FlagRecovery.Hinge.until_boundary, `FlagRecovery.Hinge.omit_spread, `FlagRecovery.Hinge.two_chord, `FlagRecovery.Hinge.packet_line, `FlagRecovery.Hinge.packet_under, `FlagRecovery.Hinge.two_lines, `FlagRecovery.Hinge.affine_max, `FlagRecovery.Hinge.at_endpoint, `FlagRecovery.Hinge.attain, `FlagRecovery.Hinge.two, `FlagRecovery.Hinge.roots, `FlagRecovery.Hinge.support, `FlagRecovery.Hinge.Law.transform, `FlagRecovery.Hinge.Law.hinge, `FlagRecovery.Hinge.Law.product, `FlagRecovery.Hinge.mixed, `FlagRecovery.Hinge.equation, `FlagRecovery.Hinge.upper], [])]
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

#check FlagRecovery.no_common
#print axioms FlagRecovery.no_common
#check FlagRecovery.Slope.one_step
#print axioms FlagRecovery.Slope.one_step
#check FlagRecovery.Posterior.posterior_bound
#print axioms FlagRecovery.Posterior.posterior_bound
#check FlagRecovery.Energy.two_scale_list
#print axioms FlagRecovery.Energy.two_scale_list
#check FlagRecovery.Nested.after_deletion
#print axioms FlagRecovery.Nested.after_deletion
#check FlagRecovery.Energy.one_frequency
#print axioms FlagRecovery.Energy.one_frequency
#check FlagRecovery.Price.Family.all_costs
#print axioms FlagRecovery.Price.Family.all_costs
#check FlagRecovery.Hidden.Window.only_one
#print axioms FlagRecovery.Hidden.Window.only_one
#check FlagRecovery.Price.Family.prefix_cost
#print axioms FlagRecovery.Price.Family.prefix_cost
#check FlagRecovery.Price.Family.affine_budget
#print axioms FlagRecovery.Price.Family.affine_budget
#check FlagRecovery.Test.predict
#print axioms FlagRecovery.Test.predict
#check FlagRecovery.Test.transfer
#print axioms FlagRecovery.Test.transfer
#check FlagRecovery.Greedy.exact_dual
#print axioms FlagRecovery.Greedy.exact_dual
#check FlagRecovery.Price.Family.mixed
#print axioms FlagRecovery.Price.Family.mixed
#check FlagRecovery.Block.Weight.dominate
#print axioms FlagRecovery.Block.Weight.dominate
#check FlagRecovery.Block.Places.read_translation
#print axioms FlagRecovery.Block.Places.read_translation
#check FlagRecovery.Block.read_blocks
#print axioms FlagRecovery.Block.read_blocks
#check FlagRecovery.Joint.rational_joint
#print axioms FlagRecovery.Joint.rational_joint
#check FlagRecovery.Cover.two_prefixes
#print axioms FlagRecovery.Cover.two_prefixes
#check FlagRecovery.Clock.choose_interval
#print axioms FlagRecovery.Clock.choose_interval
#check FlagRecovery.Clock.offset_total
#print axioms FlagRecovery.Clock.offset_total
#check FlagRecovery.Price.Family.augmented
#print axioms FlagRecovery.Price.Family.augmented
#check FlagRecovery.Lag.schedule
#print axioms FlagRecovery.Lag.schedule
#check FlagRecovery.Lag.window
#print axioms FlagRecovery.Lag.window
#check FlagRecovery.Level.tiers
#print axioms FlagRecovery.Level.tiers
#check FlagRecovery.Roster.competitors
#print axioms FlagRecovery.Roster.competitors
#check FlagRecovery.Posterior.Update.replaced
#print axioms FlagRecovery.Posterior.Update.replaced
#check FlagRecovery.Balance.increment
#print axioms FlagRecovery.Balance.increment
#check FlagRecovery.Cap.sublinear
#print axioms FlagRecovery.Cap.sublinear
#check FlagRecovery.Cap.child_failures
#print axioms FlagRecovery.Cap.child_failures
#check FlagRecovery.Cap.parent_failures
#print axioms FlagRecovery.Cap.parent_failures
#check FlagRecovery.Charge.all_intervals
#print axioms FlagRecovery.Charge.all_intervals
#check FlagRecovery.Occupation.sparse
#print axioms FlagRecovery.Occupation.sparse
#check FlagRecovery.SmallBall.delocalization
#print axioms FlagRecovery.SmallBall.delocalization
#check FlagRecovery.SmallBall.crossing
#print axioms FlagRecovery.SmallBall.crossing
#check FlagRecovery.SmallBall.Walk.off_centre
#print axioms FlagRecovery.SmallBall.Walk.off_centre
#check FlagRecovery.Charge.Window.all_choices
#print axioms FlagRecovery.Charge.Window.all_choices
#check FlagRecovery.TwoPairs.certificate
#print axioms FlagRecovery.TwoPairs.certificate
#check FlagRecovery.Probe.Columns.all_ranks
#print axioms FlagRecovery.Probe.Columns.all_ranks
#check FlagRecovery.Probe.Menu.Prefix.read_cost
#print axioms FlagRecovery.Probe.Menu.Prefix.read_cost
#check FlagRecovery.Hinge.preserves
#print axioms FlagRecovery.Hinge.preserves
#check FlagRecovery.Energy.paid
#print axioms FlagRecovery.Energy.paid
#check FlagRecovery.Energy.vanishing
#print axioms FlagRecovery.Energy.vanishing
#check FlagRecovery.below
#print axioms FlagRecovery.below
#check FlagRecovery.gap_near_zero
#print axioms FlagRecovery.gap_near_zero
