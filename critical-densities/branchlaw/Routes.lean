import Lean.Util.CollectAxioms
import BarrierKernel
import PoissonSeries
import BarrierExponential
import CorrectedWalk
import VarianceClock
import ProjectiveLift
import MomentCorrections
import BarrierPotential
import BlockVariance
import StartingHeight
import Occupation
import SurvivalPotential
import SurvivalEstimate
import PrefixCover
import MutualCover
import SingularTransport
import LetterWalk
import LetterImages
import AffineSingular
import ProjectedFamily
import ProjectedSingular
import ProjectionDecay
import IndependentLetter
import CodedStationary
import CodedSeries
import AffineSeries
import ProjectedSeries
import CouplingDecay
import CouplingLimit
import CouplingPoisson
import CriticalRate
import MomentContinuity
import Annulus
import MinimumSequence
import ZeroOrbit
import FiniteArrangement
import OrbitAvoidance
import AffineLevels
import RankOneLimit
import NoAnnulus
import GeometricVariance
import IrreducibleProjection
import RowWalk.Compound
import RowWalk.Frames
import RowWalk.Angles
import RowWalk.Average
import RowWalk.Tests
import RowWalk.Coupling
import RowWalk.Loss
import RowWalk.Heights
import RowWalk.Directions
import RowWalk.Transpose
import RowWalk.ProjectionLaw
import Escape.Stationary
import Escape.Thin
import Escape.Harmonic
import Escape.Height
import Escape.Remaining
import Escape.Conditioning
import Escape.Menu
import Escape.Criterion
import Escape.Recurrence
import Escape.Eigenline
import Escape.Projections
import Escape.PathLaw
import Heights.Potential
import Heights.Transfer
import Heights.Laws
import Heights.Cover
import Heights.Comparison
import Heights.Addresses
import Heights.Energy
import Heights.Clock
import Heights.Rows
import Heights.Positions
import Heights.Application
import Slices.Coding
import Slices.Prefixes
import Slices.Translations
import Slices.Pairs
import Slices.Balls
import Slices.Differentiation
import Slices.Estimate
import Slices.Parameters
import Slices.Layers
import Slices.Application
import Recovery.Profile
import Recovery.Truncate
import Recovery.Logarithmic
import Recovery.Powers
import Recovery.Increment
import Recovery.Summation
import Recovery.Integrability
import Recovery.Fractional
import Recovery.Tests
import Recovery.Weak
import Recovery.Application
import BranchLaw.Potential
import BranchLaw.Heights
import BranchLaw.Density
import BranchLaw.Balance
import BranchLaw.Model
import BranchLaw.Words
import BranchLaw.Profiles
import BranchLaw.Proportion
import BranchLaw.Cylinders
import BranchLaw.Lengths
import BranchLaw.Line
import BranchLaw.Application

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `BarrierKernel,
    `PoissonSeries,
    `BarrierExponential,
    `CorrectedWalk,
    `VarianceClock,
    `ProjectiveLift,
    `MomentCorrections,
    `BarrierPotential,
    `BlockVariance,
    `StartingHeight,
    `Occupation,
    `SurvivalPotential,
    `SurvivalEstimate,
    `PrefixCover,
    `MutualCover,
    `SingularTransport,
    `LetterWalk,
    `LetterImages,
    `AffineSingular,
    `ProjectedFamily,
    `ProjectedSingular,
    `ProjectionDecay,
    `IndependentLetter,
    `CodedStationary,
    `CodedSeries,
    `AffineSeries,
    `ProjectedSeries,
    `CouplingDecay,
    `CouplingLimit,
    `CouplingPoisson,
    `CriticalRate,
    `MomentContinuity,
    `Annulus,
    `MinimumSequence,
    `ZeroOrbit,
    `FiniteArrangement,
    `OrbitAvoidance,
    `AffineLevels,
    `RankOneLimit,
    `NoAnnulus,
    `GeometricVariance,
    `IrreducibleProjection,
    `RowWalk.Compound,
    `RowWalk.Frames,
    `RowWalk.Angles,
    `RowWalk.Average,
    `RowWalk.Tests,
    `RowWalk.Coupling,
    `RowWalk.Loss,
    `RowWalk.Heights,
    `RowWalk.Directions,
    `RowWalk.Transpose,
    `RowWalk.ProjectionLaw,
    `Escape.Stationary,
    `Escape.Thin,
    `Escape.Harmonic,
    `Escape.Height,
    `Escape.Remaining,
    `Escape.Conditioning,
    `Escape.Menu,
    `Escape.Criterion,
    `Escape.Recurrence,
    `Escape.Eigenline,
    `Escape.Projections,
    `Escape.PathLaw,
    `Heights.Potential,
    `Heights.Transfer,
    `Heights.Laws,
    `Heights.Cover,
    `Heights.Comparison,
    `Heights.Addresses,
    `Heights.Energy,
    `Heights.Clock,
    `Heights.Rows,
    `Heights.Positions,
    `Heights.Application,
    `Slices.Coding,
    `Slices.Prefixes,
    `Slices.Translations,
    `Slices.Pairs,
    `Slices.Balls,
    `Slices.Differentiation,
    `Slices.Estimate,
    `Slices.Parameters,
    `Slices.Layers,
    `Slices.Application,
    `Recovery.Profile,
    `Recovery.Truncate,
    `Recovery.Logarithmic,
    `Recovery.Powers,
    `Recovery.Increment,
    `Recovery.Summation,
    `Recovery.Integrability,
    `Recovery.Fractional,
    `Recovery.Tests,
    `Recovery.Weak,
    `Recovery.Application,
    `BranchLaw.Potential,
    `BranchLaw.Heights,
    `BranchLaw.Density,
    `BranchLaw.Balance,
    `BranchLaw.Model,
    `BranchLaw.Words,
    `BranchLaw.Profiles,
    `BranchLaw.Proportion,
    `BranchLaw.Cylinders,
    `BranchLaw.Lengths,
    `BranchLaw.Line,
    `BranchLaw.Application]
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
  unless modules == targets.length do throwError "missing modules: {modules}/{targets.length}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"PASS {modules} modules / {proofs} proof constants / {state.axioms}"

#check BranchLaw.Solution
#check BranchLaw.solution
#check BranchLaw.residual
#check BranchLaw.Vanishing
#check BranchLaw.precedes
#check BranchLaw.canonical
#check BranchLaw.offset
#check BranchLaw.commutes
#check BranchLaw.origin
#check BranchLaw.new_origin
#check BranchLaw.vertical
#check BranchLaw.independent
#check BranchLaw.Tower
#check BranchLaw.move_up
#check BranchLaw.cofinal
#check BranchLaw.value
#check BranchLaw.higher
#check BranchLaw.converge
#check BranchLaw.one_step
#check BranchLaw.invariance
#check BranchLaw.carried
#check BranchLaw.carried_meas
#check BranchLaw.substitute
#check BranchLaw.affine
#check BranchLaw.affine_apply
#check BranchLaw.transport
#check BranchLaw.backward
#check BranchLaw.forward_image
#check BranchLaw.from_ennreal
#check BranchLaw.Represents
#check BranchLaw.Represents.measurable
#check BranchLaw.Represents.limit
#check BranchLaw.profile
#check BranchLaw.balance
#check BranchLaw.branch
#check BranchLaw.on_branch
#check BranchLaw.jacobian
#check BranchLaw.projected
#check BranchLaw.images
#check BranchLaw.layersAt
#check BranchLaw.Valid
#check BranchLaw.funded
#check BranchLaw.applicable
#check BranchLaw.moments
#check BranchLaw.totalAt
#check BranchLaw.Split
#check BranchLaw.splitting
#check BranchLaw.follow
#check BranchLaw.through
#check BranchLaw.weight
#check BranchLaw.weight_cons
#check BranchLaw.projected_det
#check BranchLaw.volume
#check BranchLaw.term
#check BranchLaw.term_empty
#check BranchLaw.term_cons
#check BranchLaw.combine
#check BranchLaw.expansion
#check BranchLaw.all_lengths
#check BranchLaw.tail_position
#check BranchLaw.field
#check BranchLaw.Profiles
#check BranchLaw.verified
#check BranchLaw.build
#check BranchLaw.field_nn
#check BranchLaw.Profiles.meas
#check BranchLaw.Profiles.meas_at
#check BranchLaw.Profiles.support
#check BranchLaw.Profiles.positive
#check BranchLaw.Shares
#check BranchLaw.density_test
#check BranchLaw.subset_preimage
#check BranchLaw.portion
#check BranchLaw.share_from
#check BranchLaw.site
#check BranchLaw.propagates
#check BranchLaw.inside
#check BranchLaw.Enclosed
#check BranchLaw.Profiles.cylinders
#check BranchLaw.scalar
#check BranchLaw.line_scale
#check BranchLaw.line_word
#check BranchLaw.jac_le
#check BranchLaw.word_le
#check BranchLaw.width
#check BranchLaw.width_pos
#check BranchLaw.thin_image
#check BranchLaw.orientations
#check BranchLaw.Recurrent
#check BranchLaw.covered
#check BranchLaw.Visits
#check BranchLaw.Profiles.recurrent
#check BranchLaw.Profiles.returns_to
#check BranchLaw.Profiles.line
#check BranchLaw.critical
#check BranchLaw.line
