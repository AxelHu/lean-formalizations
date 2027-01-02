import Lean.Util.CollectAxioms
import TSPivot
import TSRecovery
import TSLast
import TSShear
import TSGraphVolume
import TSCubic
import TSDisc
import TSAngle
import TSRadial
import TSCertificate
import TSHomogeneous
import TSHomogeneousBound
import TSHarmonics
import TSHomogeneousArea
import TSSlice
import TSVolumeGain
import TSNormalDensity
import TSNormalFoot
import TSNormals
import TSDeterminant
import TSOrientation
import TSCodimension
import TSBootstrap
import TSAbsorb
import TSRows
import TSReverse
import TSRamp
import TSCancel
import TSFlat

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `TSPivot,
    `TSRecovery,
    `TSLast,
    `TSShear,
    `TSGraphVolume,
    `TSCubic,
    `TSDisc,
    `TSAngle,
    `TSRadial,
    `TSCertificate,
    `TSHomogeneous,
    `TSHomogeneousBound,
    `TSHarmonics,
    `TSHomogeneousArea,
    `TSSlice,
    `TSVolumeGain,
    `TSNormalDensity,
    `TSNormalFoot,
    `TSNormals,
    `TSDeterminant,
    `TSOrientation,
    `TSCodimension,
    `TSBootstrap,
    `TSAbsorb,
    `TSRows,
    `TSReverse,
    `TSRamp,
    `TSCancel,
    `TSFlat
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

#check ThinSums.factor_reading
#check ThinSums.one_reading
#check ThinSums.first_pivot
#check ThinSums.FullColumns.restrict
#check ThinSums.FullColumns.pivot_on
#check ThinSums.successive_recovery
#check ThinSums.RecoveryOn.independent
#check ThinSums.full_iff_recovery
#check ThinSums.RecoveryOn.surjective
#check ThinSums.RecoveryOn.last_block
#check ThinSums.some_last_block
#check ThinSums.TriangularShift.preserving
#check ThinSums.ordered_shift
#check ThinSums.RecoveryOn.graph_volume
#check ThinSums.Cubic.gram
#check ThinSums.Cubic.linear_minimum
#check ThinSums.Cubic.norm_identity
#check ThinSums.Cubic.correction_bound
#check ThinSums.Cubic.radius_error
#check ThinSums.Cubic.radius_range
#check ThinSums.Cubic.profile_mono
#check ThinSums.Cubic.profile_edge
#check ThinSums.Cubic.inside
#check ThinSums.Cubic.polar_angle
#check ThinSums.Cubic.polar_norm
#check ThinSums.Cubic.sin_four_integral
#check ThinSums.Cubic.sin_four_sq_integral
#check ThinSums.Cubic.radius_integral
#check ThinSums.disc_ray
#check ThinSums.radial_area
#check ThinSums.Cubic.compact_region
#check ThinSums.Cubic.radial_subset
#check ThinSums.Cubic.parameter_area
#check ThinSums.Cubic.strict_area
#check ThinSums.Cubic.witness
#check ThinSums.Homogeneous.gram
#check ThinSums.Homogeneous.linear_bound
#check ThinSums.Homogeneous.split_formula
#check ThinSums.Homogeneous.scale
#check ThinSums.Homogeneous.scale_norm
#check ThinSums.Homogeneous.norm_profile
#check ThinSums.Homogeneous.coefficient_bounds
#check ThinSums.Homogeneous.boundary_bound
#check ThinSums.Homogeneous.boundary_range
#check ThinSums.Homogeneous.profile_mono
#check ThinSums.Homogeneous.edge
#check ThinSums.Homogeneous.inside
#check ThinSums.Homogeneous.two_four
#check ThinSums.Homogeneous.two_six
#check ThinSums.Homogeneous.four_eight
#check ThinSums.Homogeneous.harmonic_inner
#check ThinSums.Homogeneous.harmonic_square
#check ThinSums.Homogeneous.harmonic_expansion
#check ThinSums.Homogeneous.inner_bound
#check ThinSums.Homogeneous.square_bounds
#check ThinSums.Homogeneous.radial_bounds
#check ThinSums.Homogeneous.harmonic_integral
#check ThinSums.Homogeneous.radial_integral
#check ThinSums.Homogeneous.compact_region
#check ThinSums.Homogeneous.radial_subset
#check ThinSums.Homogeneous.parameter_area
#check ThinSums.Homogeneous.disc_area
#check ThinSums.Homogeneous.scale_subset
#check ThinSums.Homogeneous.slice_gain
#check ThinSums.Homogeneous.outer_box
#check ThinSums.Homogeneous.compact_competitor
#check ThinSums.Homogeneous.volume_gain
#check ThinSums.can_adjust
#check ThinSums.eventually_avoids
#check ThinSums.normal_density
#check ThinSums.represent
#check ThinSums.normalized_slice
#check ThinSums.normal_calibration
#check ThinSums.normalized_normal_unique
#check ThinSums.codimension_one
#check ThinSums.det_one_of_order
#check ThinSums.RecoveryOn.det_one
#check ThinSums.RecoveryOn.augmented_det
#check ThinSums.normalized_form
#check ThinSums.normalDual_eq
#check ThinSums.calibrated_normal
#check ThinSums.rowCost_pos
#check ThinSums.scale_power
#check ThinSums.RowBound.propagate
#check ThinSums.absorption_scale
#check ThinSums.absorb_error
#check ThinSums.RecoveryOn.row_estimate
#check ThinSums.reverse_on_graph
#check ThinSums.ramp_lipschitz
#check ThinSums.RampStep.identity
#check ThinSums.NearRamp.error
#check ThinSums.cancellation
#check ThinSums.total_change
#check ThinSums.square_cancellation

#print axioms ThinSums.factor_reading
#print axioms ThinSums.one_reading
#print axioms ThinSums.first_pivot
#print axioms ThinSums.FullColumns.restrict
#print axioms ThinSums.FullColumns.pivot_on
#print axioms ThinSums.successive_recovery
#print axioms ThinSums.RecoveryOn.independent
#print axioms ThinSums.full_iff_recovery
#print axioms ThinSums.RecoveryOn.surjective
#print axioms ThinSums.RecoveryOn.last_block
#print axioms ThinSums.some_last_block
#print axioms ThinSums.TriangularShift.preserving
#print axioms ThinSums.ordered_shift
#print axioms ThinSums.RecoveryOn.graph_volume
#print axioms ThinSums.Cubic.gram
#print axioms ThinSums.Cubic.linear_minimum
#print axioms ThinSums.Cubic.norm_identity
#print axioms ThinSums.Cubic.correction_bound
#print axioms ThinSums.Cubic.radius_error
#print axioms ThinSums.Cubic.radius_range
#print axioms ThinSums.Cubic.profile_mono
#print axioms ThinSums.Cubic.profile_edge
#print axioms ThinSums.Cubic.inside
#print axioms ThinSums.Cubic.polar_angle
#print axioms ThinSums.Cubic.polar_norm
#print axioms ThinSums.Cubic.sin_four_integral
#print axioms ThinSums.Cubic.sin_four_sq_integral
#print axioms ThinSums.Cubic.radius_integral
#print axioms ThinSums.disc_ray
#print axioms ThinSums.radial_area
#print axioms ThinSums.Cubic.compact_region
#print axioms ThinSums.Cubic.radial_subset
#print axioms ThinSums.Cubic.parameter_area
#print axioms ThinSums.Cubic.strict_area
#print axioms ThinSums.Cubic.witness
#print axioms ThinSums.Homogeneous.gram
#print axioms ThinSums.Homogeneous.linear_bound
#print axioms ThinSums.Homogeneous.split_formula
#print axioms ThinSums.Homogeneous.scale
#print axioms ThinSums.Homogeneous.scale_norm
#print axioms ThinSums.Homogeneous.norm_profile
#print axioms ThinSums.Homogeneous.coefficient_bounds
#print axioms ThinSums.Homogeneous.boundary_bound
#print axioms ThinSums.Homogeneous.boundary_range
#print axioms ThinSums.Homogeneous.profile_mono
#print axioms ThinSums.Homogeneous.edge
#print axioms ThinSums.Homogeneous.inside
#print axioms ThinSums.Homogeneous.two_four
#print axioms ThinSums.Homogeneous.two_six
#print axioms ThinSums.Homogeneous.four_eight
#print axioms ThinSums.Homogeneous.harmonic_inner
#print axioms ThinSums.Homogeneous.harmonic_square
#print axioms ThinSums.Homogeneous.harmonic_expansion
#print axioms ThinSums.Homogeneous.inner_bound
#print axioms ThinSums.Homogeneous.square_bounds
#print axioms ThinSums.Homogeneous.radial_bounds
#print axioms ThinSums.Homogeneous.harmonic_integral
#print axioms ThinSums.Homogeneous.radial_integral
#print axioms ThinSums.Homogeneous.compact_region
#print axioms ThinSums.Homogeneous.radial_subset
#print axioms ThinSums.Homogeneous.parameter_area
#print axioms ThinSums.Homogeneous.disc_area
#print axioms ThinSums.Homogeneous.scale_subset
#print axioms ThinSums.Homogeneous.slice_gain
#print axioms ThinSums.Homogeneous.outer_box
#print axioms ThinSums.Homogeneous.compact_competitor
#print axioms ThinSums.Homogeneous.volume_gain
#print axioms ThinSums.can_adjust
#print axioms ThinSums.eventually_avoids
#print axioms ThinSums.normal_density
#print axioms ThinSums.represent
#print axioms ThinSums.normalized_slice
#print axioms ThinSums.normal_calibration
#print axioms ThinSums.normalized_normal_unique
#print axioms ThinSums.codimension_one
#print axioms ThinSums.det_one_of_order
#print axioms ThinSums.RecoveryOn.det_one
#print axioms ThinSums.RecoveryOn.augmented_det
#print axioms ThinSums.normalized_form
#print axioms ThinSums.normalDual_eq
#print axioms ThinSums.calibrated_normal
#print axioms ThinSums.rowCost_pos
#print axioms ThinSums.scale_power
#print axioms ThinSums.RowBound.propagate
#print axioms ThinSums.absorption_scale
#print axioms ThinSums.absorb_error
#print axioms ThinSums.RecoveryOn.row_estimate
#print axioms ThinSums.reverse_on_graph
#print axioms ThinSums.ramp_lipschitz
#print axioms ThinSums.RampStep.identity
#print axioms ThinSums.NearRamp.error
#print axioms ThinSums.cancellation
#print axioms ThinSums.total_change
#print axioms ThinSums.square_cancellation
