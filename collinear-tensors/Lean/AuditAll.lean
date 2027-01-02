module

import TriplePrice

-- ActiveBounds
#print axioms TriplePrice.Charged.active_one
#print axioms TriplePrice.Charged.first_two
#print axioms TriplePrice.Charged.first_strict
#print axioms TriplePrice.Charged.active_long
#print axioms TriplePrice.Charged.strict_over_half

-- ActiveNumbers
#print axioms TriplePrice.Charged.p_real
#print axioms TriplePrice.Charged.p_pos
#print axioms TriplePrice.Charged.levels_pos
#print axioms TriplePrice.Charged.levels_mul
#print axioms TriplePrice.Charged.level_gaps
#print axioms TriplePrice.Charged.scale_identity
#print axioms TriplePrice.Charged.scaled_cost
#print axioms TriplePrice.Charged.pivot_cost
#print axioms TriplePrice.Charged.sign_cost
#print axioms TriplePrice.Charged.active_le

-- AdelicMap
#print axioms TriplePrice.Flags.comparison

-- AnchorColumns
#print axioms TriplePrice.Profile.Value.one
#print axioms TriplePrice.Profile.Value.neg
#print axioms TriplePrice.Profile.complete_level
#print axioms TriplePrice.Profile.complete_charge
#print axioms TriplePrice.Profile.same_det
#print axioms TriplePrice.Profile.complete_det
#print axioms TriplePrice.Profile.complete_permutation

-- AnchorMotion
#print axioms TriplePrice.Profile.all_marked
#print axioms TriplePrice.Profile.spectral_motion

-- AnchorStability
#print axioms TriplePrice.Profile.anchor_speed
#print axioms TriplePrice.Profile.pinned_stability

-- AnchorWindow
#print axioms TriplePrice.Profile.permute_frame
#print axioms TriplePrice.Profile.Prefix.minimum
#print axioms TriplePrice.Profile.initial_columns
#print axioms TriplePrice.Profile.anchor_window

-- ApproximateMeans
#print axioms TriplePrice.Mean.mass_nonneg
#print axioms TriplePrice.Mean.residual
#print axioms TriplePrice.Mean.at_least
#print axioms TriplePrice.Mean.coordinate_error
#print axioms TriplePrice.Mean.approximate
#print axioms TriplePrice.Mean.approach

-- BallotCount
#print axioms TriplePrice.Bier.mem_standard
#print axioms TriplePrice.Bier.ballot_le
#print axioms TriplePrice.Bier.ballot_sub
#print axioms TriplePrice.Bier.standard_zero
#print axioms TriplePrice.Bier.standard_swap
#print axioms TriplePrice.Bier.discard_last
#print axioms TriplePrice.Bier.keep_last
#print axioms TriplePrice.Bier.standard_count

-- BandLevel
#print axioms TriplePrice.Charged.Bands.amount_continuous
#print axioms TriplePrice.Charged.Bands.amount_nonneg
#print axioms TriplePrice.Charged.Bands.amount_le
#print axioms TriplePrice.Charged.Bands.amount_zero
#print axioms TriplePrice.Charged.Bands.upper_clip
#print axioms TriplePrice.Charged.Bands.lower_clip
#print axioms TriplePrice.Charged.Bands.clipped
#print axioms TriplePrice.Charged.Bands.amount_full

-- BandTable
#print axioms TriplePrice.Charged.Bands.cap_strict
#print axioms TriplePrice.Charged.Bands.start_eq
#print axioms TriplePrice.Charged.Bands.table
#print axioms TriplePrice.Charged.Bands.interval

-- BatchCollapse
#print axioms TriplePrice.Charged.collapse
#print axioms TriplePrice.Charged.collapse_pair

-- Bier
#print axioms TriplePrice.Bier.containing
#print axioms TriplePrice.Bier.small_mem
#print axioms TriplePrice.Bier.avoidance
#print axioms TriplePrice.Bier.slice

-- BinaryHigh
#print axioms TriplePrice.Charged.square_step
#print axioms TriplePrice.Charged.topBit_close

-- BinaryMix
#print axioms TriplePrice.Binary.bit_injective
#print axioms TriplePrice.Binary.triangular_of_blocks
#print axioms TriplePrice.Binary.bit_inversion
#print axioms TriplePrice.Binary.mixed_balance

-- BinaryPlateau
#print axioms TriplePrice.Charged.Bands.binary_half_iff

-- BinaryPrimeChannel
#print axioms TriplePrice.Charged.Roots.binary_prime

-- BinaryRatios
#print axioms TriplePrice.Charged.binary_levels
#print axioms TriplePrice.Charged.binary_active
#print axioms TriplePrice.Charged.Ratios.binary_weak
#print axioms TriplePrice.Charged.Ratios.binary

-- BinaryRow
#print axioms TriplePrice.Charged.bit_row

-- BinaryVector
#print axioms TriplePrice.Charged.bit_vector

-- BlockContent
#print axioms TriplePrice.Mean.block_max
#print axioms TriplePrice.Mean.costs_bounded
#print axioms TriplePrice.Mean.empty_content
#print axioms TriplePrice.Mean.block_upper

-- BlockEnvelope
#print axioms TriplePrice.Mean.ball_nonempty
#print axioms TriplePrice.Mean.ball_bounded
#print axioms TriplePrice.Mean.tops_nonempty
#print axioms TriplePrice.Mean.tops_bounded
#print axioms TriplePrice.Mean.profile_upper
#print axioms TriplePrice.Mean.Above.profile_le
#print axioms TriplePrice.Mean.Above.mono
#print axioms TriplePrice.Mean.Above.add
#print axioms TriplePrice.Mean.Above.const
#print axioms TriplePrice.Mean.Above.scale
#print axioms TriplePrice.Mean.Above.sum
#print axioms TriplePrice.Mean.Above.unscale

-- BlockFromFlags
#print axioms TriplePrice.Mean.compare_block

-- BlockTilts
#print axioms TriplePrice.Mean.total_pairing
#print axioms TriplePrice.Mean.tilted_square
#print axioms TriplePrice.Mean.arch_tilt
#print axioms TriplePrice.Mean.arch_bounded
#print axioms TriplePrice.Mean.arch_upper

-- BlockWords
#print axioms TriplePrice.Mean.words_iff
#print axioms TriplePrice.Mean.realize
#print axioms TriplePrice.Mean.words_nonempty
#print axioms TriplePrice.Mean.count_word
#print axioms TriplePrice.Mean.max_word
#print axioms TriplePrice.Mean.square_pos
#print axioms TriplePrice.Mean.square_bound

-- BondRecord
#print axioms TriplePrice.Flags.bond

-- Branching
#print axioms TriplePrice.range_window_loss
#print axioms TriplePrice.branching_window

-- CappedLayers
#print axioms TriplePrice.Charged.Level.mixed_product
#print axioms TriplePrice.Charged.residue_count
#print axioms TriplePrice.Charged.Layers.top
#print axioms TriplePrice.Charged.Layers.lower

-- ChannelAction
#print axioms TriplePrice.Charged.Moments.action
#print axioms TriplePrice.Charged.Moments.scaled_action

-- ChannelMoments
#print axioms TriplePrice.Charged.qfall_error
#print axioms TriplePrice.Charged.qpair_error
#print axioms TriplePrice.Charged.from_channel

-- CharacterLevels
#print axioms TriplePrice.Charged.bracket_cost
#print axioms TriplePrice.Charged.bracket_error
#print axioms TriplePrice.Charged.char_cost
#print axioms TriplePrice.Charged.shifted_eq
#print axioms TriplePrice.Charged.shifted_cost
#print axioms TriplePrice.Charged.shifted_error

-- ChargeMargin
#print axioms TriplePrice.Charged.Ratios.weak_side
#print axioms TriplePrice.Charged.Ratios.interpolation
#print axioms TriplePrice.Charged.gain_half
#print axioms TriplePrice.Charged.gain_far
#print axioms TriplePrice.Charged.Ratios.margin

-- ChargedEvaluation
#print axioms TriplePrice.Charged.Moments.charges_at
#print axioms TriplePrice.Charged.Moments.saved

-- ChartTransfer
#print axioms TriplePrice.Profile.Chart.transition
#print axioms TriplePrice.Profile.Chart.transport
#print axioms TriplePrice.Profile.Chart.recover

-- ClearChain
#print axioms TriplePrice.Descent.Chain.contract_map
#print axioms TriplePrice.Descent.Chain.clear

-- ClippedValue
#print axioms TriplePrice.Charged.Bands.weight_clip
#print axioms TriplePrice.Charged.Bands.common_clip
#print axioms TriplePrice.Charged.Bands.weight_bounds
#print axioms TriplePrice.Charged.Bands.Supported.steep
#print axioms TriplePrice.Charged.Bands.at_digit

-- CoefficientHeight
#print axioms TriplePrice.Profile.polyRows_coeff
#print axioms TriplePrice.Profile.coefficient_split

-- ColumnExchange
#print axioms TriplePrice.Profile.Value.term
#print axioms TriplePrice.Profile.exchange_sum
#print axioms TriplePrice.Profile.frame_update
#print axioms TriplePrice.Profile.frame_injective
#print axioms TriplePrice.Profile.update_total
#print axioms TriplePrice.Profile.value_exchange

-- CommonFlags
#print axioms TriplePrice.Flags.adapted_set
#print axioms TriplePrice.Flags.adapted_of_span
#print axioms TriplePrice.Flags.common_basis

-- CommutingLift
#print axioms TriplePrice.Descent.scalar_reduction
#print axioms TriplePrice.Descent.lift_point
#print axioms TriplePrice.Descent.lift_det_units

-- CompatibleCharges
#print axioms TriplePrice.Charged.Roots.compatible
#print axioms TriplePrice.Charged.Roots.scalar_pair
#print axioms TriplePrice.Charged.Roots.charges

-- ContentRoof
#print axioms TriplePrice.Mean.continuous_content
#print axioms TriplePrice.Mean.continuous_center
#print axioms TriplePrice.Mean.continuous_error
#print axioms TriplePrice.Mean.laws_compact
#print axioms TriplePrice.Mean.maximize
#print axioms TriplePrice.Mean.above_roof

-- CopiedGap
#print axioms TriplePrice.Charged.decay_pos
#print axioms TriplePrice.Charged.decay_lt
#print axioms TriplePrice.Charged.decay_add
#print axioms TriplePrice.Charged.digitSum_pos
#print axioms TriplePrice.Charged.digitSum_eq
#print axioms TriplePrice.Charged.transfer_bound
#print axioms TriplePrice.Charged.log_transfer
#print axioms TriplePrice.Charged.copied_gap

-- CopyActions
#print axioms TriplePrice.Profile.Orbit.Whole.scale
#print axioms TriplePrice.Profile.Orbit.replace_label
#print axioms TriplePrice.Profile.Orbit.Witness.relabel
#print axioms TriplePrice.Profile.Orbit.Witness.source
#print axioms TriplePrice.Profile.Orbit.Witness.target

-- CopySplitting
#print axioms TriplePrice.Profile.Orbit.sum_above
#print axioms TriplePrice.Profile.Orbit.Whole.above
#print axioms TriplePrice.Profile.Orbit.invariant
#print axioms TriplePrice.Profile.Orbit.Copies.split

-- Corner
#print axioms TriplePrice.Corner.expand
#print axioms TriplePrice.Corner.selected
#print axioms TriplePrice.Corner.corner_det
#print axioms TriplePrice.Corner.principal

-- CornerSums
#print axioms TriplePrice.Corner.fill_ties
#print axioms TriplePrice.Corner.mean_sum
#print axioms TriplePrice.Corner.group_grades
#print axioms TriplePrice.Corner.adelic_prefixes

-- Coupling
#print axioms TriplePrice.Coupling.dim_le
#print axioms TriplePrice.Coupling.dim_mono
#print axioms TriplePrice.Coupling.overlap_le
#print axioms TriplePrice.Coupling.best_exists
#print axioms TriplePrice.Coupling.selected_best
#print axioms TriplePrice.Coupling.dimension_exchange
#print axioms TriplePrice.Coupling.intersection_exchange
#print axioms TriplePrice.Coupling.selected_map

-- CrossedRatios
#print axioms TriplePrice.Charged.Ratios.swap
#print axioms TriplePrice.Charged.Ratios.multiply
#print axioms TriplePrice.Charged.Ratios.both_above
#print axioms TriplePrice.Charged.Ratios.half_left
#print axioms TriplePrice.Charged.Ratios.pivot

-- Crossing
#print axioms TriplePrice.reduceVec_surjective
#print axioms TriplePrice.crossing_linear
#print axioms TriplePrice.crossing_diagonal

-- CyclicMoments
#print axioms TriplePrice.Charged.Moments.q_step
#print axioms TriplePrice.Charged.Moments.translate
#print axioms TriplePrice.Charged.Moments.mod_power
#print axioms TriplePrice.Charged.Moments.periodic
#print axioms TriplePrice.Charged.Moments.at_digit

-- CyclicNewton
#print axioms TriplePrice.Charged.cyclic_cases
#print axioms TriplePrice.Charged.cyclic_prod
#print axioms TriplePrice.Charged.divided_eq
#print axioms TriplePrice.Charged.wrap_cost
#print axioms TriplePrice.Charged.step_cost

-- CyclotomicLayers
#print axioms TriplePrice.Charged.Roots.jump_sum
#print axioms TriplePrice.Charged.Roots.cap
#print axioms TriplePrice.Charged.Roots.divisors
#print axioms TriplePrice.Charged.Roots.cost
#print axioms TriplePrice.Charged.Roots.difference
#print axioms TriplePrice.Charged.Roots.floor_sum

-- DecreasingPairing
#print axioms TriplePrice.Flags.pair_le
#print axioms TriplePrice.Flags.mean_pair

-- DegreeArrows
#print axioms TriplePrice.Flags.size_subquotient
#print axioms TriplePrice.Flags.carries_arrow
#print axioms TriplePrice.Flags.standard_low
#print axioms TriplePrice.Flags.standard_high

-- DegreeBlocks
#print axioms TriplePrice.Mean.empirical_law
#print axioms TriplePrice.Mean.center_total
#print axioms TriplePrice.Mean.has_law
#print axioms TriplePrice.Mean.content_upper

-- DeterminantDescent
#print axioms TriplePrice.Profile.Orbit.realize
#print axioms TriplePrice.Profile.Orbit.unweighted

-- DiagonalCells
#print axioms TriplePrice.Square.count_step
#print axioms TriplePrice.Square.chosen_left
#print axioms TriplePrice.Square.chosen_right
#print axioms TriplePrice.Square.count_bound
#print axioms TriplePrice.Square.diagonal_card
#print axioms TriplePrice.Square.rows_card
#print axioms TriplePrice.Square.sum_levels

-- DiagonalCore
#print axioms TriplePrice.Descent.empty_presentation
#print axioms TriplePrice.Descent.exists_presentation
#print axioms TriplePrice.Descent.cap_iff_energy

-- DiagonalSlice
#print axioms TriplePrice.Bier.translate_rows
#print axioms TriplePrice.Bier.finite_difference
#print axioms TriplePrice.Bier.clear_rows
#print axioms TriplePrice.Bier.diagonalize

-- DiagramTest
#print axioms TriplePrice.Flags.Diagram.trial
#print axioms TriplePrice.Flags.Diagram.test

-- DigitBands
#print axioms TriplePrice.Charged.Bands.cap_zero
#print axioms TriplePrice.Charged.Bands.cap_nonneg
#print axioms TriplePrice.Charged.Bands.base_nonneg
#print axioms TriplePrice.Charged.Bands.cap_anti
#print axioms TriplePrice.Charged.Bands.base_anti
#print axioms TriplePrice.Charged.Bands.fill_nonneg
#print axioms TriplePrice.Charged.Bands.fill_le
#print axioms TriplePrice.Charged.Bands.fill_bot
#print axioms TriplePrice.Charged.Bands.fill_top
#print axioms TriplePrice.Charged.Bands.fill_mono
#print axioms TriplePrice.Charged.Bands.sum_fill
#print axioms TriplePrice.Charged.Bands.weight_middle

-- DigitBinomial
#print axioms TriplePrice.Charged.bin_next
#print axioms TriplePrice.Charged.bin_cost
#print axioms TriplePrice.Charged.digit_expansion

-- DigitGap
#print axioms TriplePrice.Charged.spread_sum
#print axioms TriplePrice.Charged.pairGap_nonneg
#print axioms TriplePrice.Charged.spread_lower
#print axioms TriplePrice.Charged.series_pos

-- DigitInterpolation
#print axioms TriplePrice.Charged.atDigit_apply
#print axioms TriplePrice.Charged.difference_unit
#print axioms TriplePrice.Charged.atDigit_cost
#print axioms TriplePrice.Charged.interpolate

-- DigitSeries
#print axioms TriplePrice.Charged.inverse_constant
#print axioms TriplePrice.Charged.coefficient_zero
#print axioms TriplePrice.Charged.coefficient_next
#print axioms TriplePrice.Charged.falling_binomial
#print axioms TriplePrice.Charged.digit_series
#print axioms TriplePrice.Charged.coefficient_cost
#print axioms TriplePrice.Charged.falling_error

-- DigitShift
#print axioms TriplePrice.Charged.digit_shift

-- DigitTangent
#print axioms TriplePrice.Charged.Bands.strict_tilt
#print axioms TriplePrice.Charged.Bands.Supported.increasing
#print axioms TriplePrice.Charged.Bands.supports

-- EnlargePlaces
#print axioms TriplePrice.Mean.ordinary

-- ExponentRead
#print axioms TriplePrice.Charged.Moments.formula
#print axioms TriplePrice.Charged.Moments.term
#print axioms TriplePrice.Charged.Moments.read_one
#print axioms TriplePrice.Charged.Moments.read_const
#print axioms TriplePrice.Charged.Moments.read_shift
#print axioms TriplePrice.Charged.Moments.read_power
#print axioms TriplePrice.Charged.Moments.step

-- ExponentialTests
#print axioms TriplePrice.Descent.compare_mix
#print axioms TriplePrice.Descent.exponential_support
#print axioms TriplePrice.Descent.finite_tests
#print axioms TriplePrice.Descent.compare_phi

-- FieldWitness
#print axioms TriplePrice.Descent.Chain.joint_field

-- FilteredMinors
#print axioms TriplePrice.Profile.Value.product
#print axioms TriplePrice.Profile.Lower.transpose
#print axioms TriplePrice.Profile.Filtered.transpose
#print axioms TriplePrice.Profile.Lower.right
#print axioms TriplePrice.Profile.Lower.left

-- FiniteHinges
#print axioms TriplePrice.Descent.cut_line
#print axioms TriplePrice.Descent.support_after_cut
#print axioms TriplePrice.Descent.supporting_mix

-- FiniteReturn
#print axioms TriplePrice.Profile.ground_table
#print axioms TriplePrice.Profile.on_given_charts

-- FixedCorrection
#print axioms TriplePrice.Charged.translated_change
#print axioms TriplePrice.Charged.geometric_change
#print axioms TriplePrice.Charged.fixed_correction

-- FixedHigh
#print axioms TriplePrice.Charged.fixed_high

-- FlagPeeling
#print axioms TriplePrice.Flags.first_line
#print axioms TriplePrice.Flags.last_kernel
#print axioms TriplePrice.Flags.peel

-- FlagSums
#print axioms TriplePrice.Flags.size_parts
#print axioms TriplePrice.Flags.first_prod
#print axioms TriplePrice.Flags.second_prod
#print axioms TriplePrice.Flags.size_prod
#print axioms TriplePrice.Flags.Degree.shifted
#print axioms TriplePrice.Flags.Degree.sum_steps

-- FourCertificate
#print axioms TriplePrice.Four.d0_mono
#print axioms TriplePrice.Four.d2_mono
#print axioms TriplePrice.Four.corners
#print axioms TriplePrice.Four.path_surrounded
#print axioms TriplePrice.Four.twist_surrounded
#print axioms TriplePrice.Four.profiles

-- FourthRoot
#print axioms TriplePrice.Four.fourier_apply
#print axioms TriplePrice.Four.oddPart_apply
#print axioms TriplePrice.Four.path_apply
#print axioms TriplePrice.Four.twist_apply
#print axioms TriplePrice.Four.newton_fourier
#print axioms TriplePrice.Four.delta_fourier
#print axioms TriplePrice.Four.delta_odd

-- FractionEnergy
#print axioms TriplePrice.Descent.cap_scaled
#print axioms TriplePrice.Descent.finite_clear
#print axioms TriplePrice.Descent.has_model
#print axioms TriplePrice.Descent.Model.cross
#print axioms TriplePrice.Descent.Model.bound
#print axioms TriplePrice.Descent.Model.independent
#print axioms TriplePrice.Descent.Model.evaluate

-- FromFlags
#print axioms TriplePrice.Mean.entropy_nonneg
#print axioms TriplePrice.Mean.ordinary_bounds
#print axioms TriplePrice.Mean.prescribed_from_flags

-- FullRootFactor
#print axioms TriplePrice.Charged.Roots.complete
#print axioms TriplePrice.Charged.Roots.before_complete
#print axioms TriplePrice.Charged.Roots.factor_value

-- GaussCopies
#print axioms TriplePrice.Profile.Orbit.gauss_copies

-- GaussRestriction
#print axioms TriplePrice.Profile.restrict_gauss

-- GenericWords
#print axioms TriplePrice.Profile.Orbit.append
#print axioms TriplePrice.Profile.Orbit.map
#print axioms TriplePrice.Profile.Orbit.finite_indices
#print axioms TriplePrice.Profile.Orbit.universal

-- GeometricSquare
#print axioms TriplePrice.Square.event_le
#print axioms TriplePrice.Square.geometric_ratio
#print axioms TriplePrice.Square.cellMass_rows
#print axioms TriplePrice.Square.cellMass_cols
#print axioms TriplePrice.Square.equal_rate
#print axioms TriplePrice.Square.geometric_square

-- GradeVolumes
#print axioms TriplePrice.Flags.upper_initial
#print axioms TriplePrice.Flags.strict_initial
#print axioms TriplePrice.Flags.source_initial
#print axioms TriplePrice.Flags.target_initial
#print axioms TriplePrice.Flags.source_volume
#print axioms TriplePrice.Flags.target_volume

-- Gram
#print axioms TriplePrice.Gram.twice_sub
#print axioms TriplePrice.Gram.dominates
#print axioms TriplePrice.Gram.cross_trace
#print axioms TriplePrice.Gram.defect_sum
#print axioms TriplePrice.Gram.no_cross_iff
#print axioms TriplePrice.Gram.sum_cross
#print axioms TriplePrice.Gram.contraction_gram

-- GridAlgebra
#print axioms TriplePrice.Charged.Expansion.swap
#print axioms TriplePrice.Charged.Expansion.times_digit
#print axioms TriplePrice.Charged.Expansion.translate
#print axioms TriplePrice.Charged.Expansion.times_fall
#print axioms TriplePrice.Charged.Expansion.mul
#print axioms TriplePrice.Charged.Expansion.constant

-- GridEvaluation
#print axioms TriplePrice.Charged.grid_left
#print axioms TriplePrice.Charged.grid_right
#print axioms TriplePrice.Charged.grid_units
#print axioms TriplePrice.Charged.Expansion.test
#print axioms TriplePrice.Charged.fall_cost

-- GridTerms
#print axioms TriplePrice.Charged.fall_step
#print axioms TriplePrice.Charged.fall_zero
#print axioms TriplePrice.Charged.fall_vanish
#print axioms TriplePrice.Charged.Expansion.term
#print axioms TriplePrice.Charged.Expansion.lower
#print axioms TriplePrice.Charged.Expansion.add
#print axioms TriplePrice.Charged.Expansion.scale

-- GridTransfer
#print axioms TriplePrice.Charged.restore
#print axioms TriplePrice.Charged.test_transfer

-- GroundReturn
#print axioms TriplePrice.Profile.Shared.includes
#print axioms TriplePrice.Profile.restrict_chart
#print axioms TriplePrice.Profile.exact_return

-- HalfAllocation
#print axioms TriplePrice.Charged.Bands.unit_amount
#print axioms TriplePrice.Charged.Bands.half_best
#print axioms TriplePrice.Charged.Bands.half_boundary
#print axioms TriplePrice.Charged.Bands.before_boundary
#print axioms TriplePrice.Charged.Bands.odd_half_iff

-- HeightSums
#print axioms TriplePrice.Profile.Chart.apply_assemble
#print axioms TriplePrice.Profile.Chart.cut_assemble
#print axioms TriplePrice.Profile.Chart.includes_assemble

-- HighRow
#print axioms TriplePrice.Charged.high_row

-- ImageSteps
#print axioms TriplePrice.Flags.axes_mono
#print axioms TriplePrice.Flags.size_axes
#print axioms TriplePrice.Flags.axes_iff
#print axioms TriplePrice.Flags.step_axes
#print axioms TriplePrice.Flags.strict_axes

-- ImageVolume
#print axioms TriplePrice.Flags.size_map_ker
#print axioms TriplePrice.Flags.size_preimage
#print axioms TriplePrice.Flags.size_embedding
#print axioms TriplePrice.Flags.Degree.quotient_cut
#print axioms TriplePrice.Flags.Degree.induced_cut

-- IndependentCuts
#print axioms TriplePrice.Flags.Diagram.at_cuts
#print axioms TriplePrice.Flags.Diagram.with_divergence
#print axioms TriplePrice.Flags.Diagram.half

-- InitialWindow
#print axioms TriplePrice.Profile.small_common
#print axioms TriplePrice.Profile.preserve_comparisons
#print axioms TriplePrice.Profile.score_line
#print axioms TriplePrice.Profile.persistence

-- IntegralOrbit
#print axioms TriplePrice.Profile.Orbit.intertwine
#print axioms TriplePrice.Profile.Orbit.integral_words

-- Interleave
#print axioms TriplePrice.Interleave.suffix
#print axioms TriplePrice.Interleave.map_sum
#print axioms TriplePrice.Interleave.local_factorization
#print axioms TriplePrice.Interleave.matching

-- JointAttainment
#print axioms TriplePrice.Descent.Chain.joint_attainment

-- JointGrid
#print axioms TriplePrice.Coupling.grid_prev
#print axioms TriplePrice.Coupling.grid_difference
#print axioms TriplePrice.Coupling.optimum_zero
#print axioms TriplePrice.Coupling.optimum_end
#print axioms TriplePrice.Coupling.exact_marginal

-- JointMinors
#print axioms TriplePrice.Descent.det_degree
#print axioms TriplePrice.Descent.block_minor
#print axioms TriplePrice.Descent.block_factor
#print axioms TriplePrice.Descent.joint_choice
#print axioms TriplePrice.Descent.joint_minors

-- JointThreshold
#print axioms TriplePrice.Descent.Cap.of_positive_sizes
#print axioms TriplePrice.Descent.Chain.all_thresholds

-- LeadingFour
#print axioms TriplePrice.Four.laplace4
#print axioms TriplePrice.Four.minors_zero_integer
#print axioms TriplePrice.Four.minors_twist_integer
#print axioms TriplePrice.Four.minors_zero
#print axioms TriplePrice.Four.minors_twist
#print axioms TriplePrice.Four.both_pencils

-- LiftElimination
#print axioms TriplePrice.Lift.value_raise
#print axioms TriplePrice.Lift.slope_raise
#print axioms TriplePrice.Lift.matrix_raise
#print axioms TriplePrice.Lift.cost_raise
#print axioms TriplePrice.Lift.shear_inv
#print axioms TriplePrice.Lift.channel_shear
#print axioms TriplePrice.Lift.channel_eliminate
#print axioms TriplePrice.Lift.physical_eliminate
#print axioms TriplePrice.Lift.diagonal_product

-- LinearCharacter
#print axioms TriplePrice.Charged.Ratios.remainder
#print axioms TriplePrice.Charged.linear_character
#print axioms TriplePrice.Charged.base_cost

-- LowRow
#print axioms TriplePrice.Charged.low_row

-- MarkedExchange
#print axioms TriplePrice.Profile.missing
#print axioms TriplePrice.Profile.next_exchange

-- MatrixPrefix
#print axioms TriplePrice.Flags.filtered_matrix
#print axioms TriplePrice.Flags.transport
#print axioms TriplePrice.Flags.matrix_prefix

-- MeanTransfer
#print axioms TriplePrice.Mean.loss_nonneg
#print axioms TriplePrice.Mean.simultaneous
#print axioms TriplePrice.Mean.loss_sum
#print axioms TriplePrice.Mean.transfer

-- MinorBound
#print axioms TriplePrice.weighted_minor
#print axioms TriplePrice.prefix_le_of_strictMono
#print axioms TriplePrice.leading_certificate

-- MinorContent
#print axioms TriplePrice.Descent.least_factor
#print axioms TriplePrice.Descent.primitive_factor
#print axioms TriplePrice.Descent.primitive_winner

-- MinorEnergy
#print axioms TriplePrice.Descent.Cost.dvd
#print axioms TriplePrice.Descent.Cost.one
#print axioms TriplePrice.Descent.Cost.pow
#print axioms TriplePrice.Descent.Cost.prod
#print axioms TriplePrice.Descent.Cap.nonneg
#print axioms TriplePrice.Descent.Cost.lower_sum
#print axioms TriplePrice.Descent.Cost.expanded

-- MomentDiagonal
#print axioms TriplePrice.Charged.Moments.diagonal
#print axioms TriplePrice.Charged.Moments.q_unit
#print axioms TriplePrice.Charged.Moments.diagonal_unit
#print axioms TriplePrice.Charged.Moments.entry_formula
#print axioms TriplePrice.Charged.Moments.Bound.integral

-- MomentProducts
#print axioms TriplePrice.Charged.Moments.Bound.factors
#print axioms TriplePrice.Charged.Moments.Bound.power
#print axioms TriplePrice.Charged.Moments.passive
#print axioms TriplePrice.Charged.Moments.Bound.stride

-- MomentStep
#print axioms TriplePrice.Charged.Moments.start
#print axioms TriplePrice.Charged.Moments.forward
#print axioms TriplePrice.Charged.Moments.Bound.linear
#print axioms TriplePrice.Charged.Moments.Bound.normalize

-- NewtonBatches
#print axioms TriplePrice.Charged.batch_eq
#print axioms TriplePrice.Charged.batch_join
#print axioms TriplePrice.Charged.tail_factor
#print axioms TriplePrice.Charged.RootData.block
#print axioms TriplePrice.Charged.tail_level

-- NewtonDifference
#print axioms TriplePrice.Charged.newton_difference
#print axioms TriplePrice.Charged.common_charge
#print axioms TriplePrice.Charged.base_charge
#print axioms TriplePrice.Charged.shift_charge

-- NewtonEvaluation
#print axioms TriplePrice.Charged.Moments.nonnegative
#print axioms TriplePrice.Charged.Moments.weighted_product
#print axioms TriplePrice.Charged.Moments.evaluated
#print axioms TriplePrice.Charged.Moments.remainder

-- NewtonGain
#print axioms TriplePrice.Charged.divided_gain

-- NewtonRow
#print axioms TriplePrice.Charged.RootData.estimate
#print axioms TriplePrice.Charged.middle_row

-- NilpotentExp
#print axioms TriplePrice.Residue.triangle
#print axioms TriplePrice.Residue.small
#print axioms TriplePrice.Residue.coefficient_split
#print axioms TriplePrice.Residue.combine

-- NilpotentPivot
#print axioms TriplePrice.Residue.pivot

-- NormalizeFour
#print axioms TriplePrice.Four.det_newton
#print axioms TriplePrice.Four.det_delta
#print axioms TriplePrice.Four.surround_diag
#print axioms TriplePrice.Four.path_normal
#print axioms TriplePrice.Four.twist_normal

-- OddChannel
#print axioms TriplePrice.Charged.odd_channel

-- OddPrimeChannel
#print axioms TriplePrice.Charged.Roots.odd_prime

-- OddPrimeMatrix
#print axioms TriplePrice.Charged.Moments.odd_matrix

-- OddRow
#print axioms TriplePrice.Charged.odd_row

-- OddTop
#print axioms TriplePrice.Charged.power_digit
#print axioms TriplePrice.Charged.power_position
#print axioms TriplePrice.Charged.odd_top

-- OddVector
#print axioms TriplePrice.Charged.alternating_low
#print axioms TriplePrice.Charged.odd_vector

-- OneWay
#print axioms TriplePrice.OneWay.balanced

-- OppositeFactors
#print axioms TriplePrice.Charged.gain_nonneg
#print axioms TriplePrice.Charged.reciprocal_sum
#print axioms TriplePrice.Charged.opposite
#print axioms TriplePrice.Charged.paired_indices
#print axioms TriplePrice.Charged.paired_product

-- OptimalBands
#print axioms TriplePrice.Charged.Bands.strict_cost
#print axioms TriplePrice.Charged.Bands.Shared.unique
#print axioms TriplePrice.Charged.Bands.simultaneous
#print axioms TriplePrice.Charged.Bands.best_iff
#print axioms TriplePrice.Charged.Bands.crossed

-- OrbitCut
#print axioms TriplePrice.Profile.Orbit.preserves
#print axioms TriplePrice.Profile.Orbit.largest
#print axioms TriplePrice.Profile.Orbit.base_change
#print axioms TriplePrice.Profile.Orbit.finite_cut

-- OrbitFrame
#print axioms TriplePrice.Profile.Orbit.rows_inj
#print axioms TriplePrice.Profile.Orbit.frame_for
#print axioms TriplePrice.Profile.Orbit.conjugate
#print axioms TriplePrice.Profile.Orbit.descent

-- PairMoments
#print axioms TriplePrice.Charged.Moments.pair_formula
#print axioms TriplePrice.Charged.Moments.on_moments
#print axioms TriplePrice.Charged.Moments.pair_bound

-- PairedAnchors
#print axioms TriplePrice.Profile.Arrow.affine
#print axioms TriplePrice.Profile.Arrow.segment
#print axioms TriplePrice.Profile.paired_stability

-- PathBlocks
#print axioms TriplePrice.Descent.Chain.specialize
#print axioms TriplePrice.Descent.block_mul
#print axioms TriplePrice.Descent.Chain.realize
#print axioms TriplePrice.Descent.Chain.degree

-- PathWitness
#print axioms TriplePrice.Descent.Chain.universal

-- Pencils
#print axioms TriplePrice.Four.mix_apply
#print axioms TriplePrice.Four.mix_surround
#print axioms TriplePrice.Four.residual2_apply
#print axioms TriplePrice.Four.pencil_zero
#print axioms TriplePrice.Four.pencil_twist

-- PhaseInitial
#print axioms TriplePrice.Charged.sum_close
#print axioms TriplePrice.Charged.exp_close
#print axioms TriplePrice.Charged.digit_initial
#print axioms TriplePrice.Charged.phase_initial
#print axioms TriplePrice.Charged.phase_strict
#print axioms TriplePrice.Charged.digit_nilpotent

-- PhysicalEntropy
#print axioms TriplePrice.Flags.gibbs
#print axioms TriplePrice.Flags.physical_identity
#print axioms TriplePrice.Flags.cut_bound
#print axioms TriplePrice.Flags.choose_cut

-- PhysicalMap
#print axioms TriplePrice.Flags.carries_of_prefixes
#print axioms TriplePrice.Flags.physical

-- PinnedBounds
#print axioms TriplePrice.Profile.Trace.estimates

-- PinnedSegment
#print axioms TriplePrice.Profile.Segment.stop_le
#print axioms TriplePrice.Profile.Segment.objective_le
#print axioms TriplePrice.Profile.supported_refl
#print axioms TriplePrice.Profile.segment_loss

-- Pinning
#print axioms TriplePrice.Pin.flip_sum
#print axioms TriplePrice.Pin.tail_cost
#print axioms TriplePrice.Pin.hinge_sum
#print axioms TriplePrice.Pin.hinge
#print axioms TriplePrice.Pin.one_list
#print axioms TriplePrice.Pin.pinning

-- PivotRank
#print axioms TriplePrice.rank_split
#print axioms TriplePrice.rank_loss_map
#print axioms TriplePrice.card_pivots
#print axioms TriplePrice.rank_supported
#print axioms TriplePrice.rank_prefix

-- Pivots
#print axioms TriplePrice.match_exists
#print axioms TriplePrice.match_no_collision
#print axioms TriplePrice.mem_pivots
#print axioms TriplePrice.mass_le_of_inversions

-- PowerRow
#print axioms TriplePrice.Charged.power_row

-- Prescribed
#print axioms TriplePrice.Mean.scale_bounds
#print axioms TriplePrice.Mean.cancel
#print axioms TriplePrice.Mean.prescribed

-- ReadBinary
#print axioms TriplePrice.Charged.Roots.read_constants
#print axioms TriplePrice.Charged.Roots.sign_square
#print axioms TriplePrice.Charged.Roots.sign_charge

-- RealFiltration
#print axioms TriplePrice.Charged.Level.neg
#print axioms TriplePrice.Charged.Level.add
#print axioms TriplePrice.Charged.Level.times
#print axioms TriplePrice.Charged.Level.product
#print axioms TriplePrice.Charged.Level.power
#print axioms TriplePrice.Charged.Level.power_zero
#print axioms TriplePrice.Charged.Level.natural
#print axioms TriplePrice.Charged.Level.near
#print axioms TriplePrice.Charged.Level.sum
#print axioms TriplePrice.Charged.Level.prod
#print axioms TriplePrice.Charged.Level.prod_zero
#print axioms TriplePrice.Charged.Level.near_mul
#print axioms TriplePrice.Charged.Level.near_one
#print axioms TriplePrice.Charged.Level.near_pow
#print axioms TriplePrice.Charged.Level.near_prod
#print axioms TriplePrice.Charged.Level.prod_diff

-- Record
#print axioms TriplePrice.Record.pair_prefix
#print axioms TriplePrice.Record.pair_law
#print axioms TriplePrice.Record.weak
#print axioms TriplePrice.Record.pair_concentrate
#print axioms TriplePrice.Record.sharp

-- RecordRows
#print axioms TriplePrice.Rows.translate_row
#print axioms TriplePrice.Rows.translate_le
#print axioms TriplePrice.Rows.translate
#print axioms TriplePrice.Rows.binary_rows
#print axioms TriplePrice.Rows.walsh

-- ReducedAction
#print axioms TriplePrice.Charged.Moments.reduced_action

-- Reduction
#print axioms TriplePrice.reduction_ker_one
#print axioms TriplePrice.reduction_ker
#print axioms TriplePrice.loss_le_equations

-- ResidueOpen
#print axioms TriplePrice.Descent.width_pos
#print axioms TriplePrice.Descent.width_infinite
#print axioms TriplePrice.Descent.map_degree_le
#print axioms TriplePrice.Descent.avoid_finite
#print axioms TriplePrice.Descent.unit_open
#print axioms TriplePrice.Descent.simultaneous_units

-- RightFactors
#print axioms TriplePrice.Charged.Moments.Bound.bottom
#print axioms TriplePrice.Charged.Moments.Bound.center

-- RightInputs
#print axioms TriplePrice.Charged.Moments.window
#print axioms TriplePrice.Charged.Moments.Bound.top
#print axioms TriplePrice.Charged.Moments.long_bound
#print axioms TriplePrice.Charged.Moments.short_bound

-- RightMoments
#print axioms TriplePrice.Charged.Moments.right_bound

-- RightMove
#print axioms TriplePrice.Bier.match_positions
#print axioms TriplePrice.Bier.right_reduction

-- RoofIdentity
#print axioms TriplePrice.Mean.normalized_error
#print axioms TriplePrice.Mean.near_content
#print axioms TriplePrice.Mean.roof_identity

-- RootBlocks
#print axioms TriplePrice.Charged.Roots.drop
#print axioms TriplePrice.Charged.Roots.depth
#print axioms TriplePrice.Charged.Roots.layer_cap
#print axioms TriplePrice.Charged.Roots.block
#print axioms TriplePrice.Charged.Roots.first
#print axioms TriplePrice.Charged.Roots.second
#print axioms TriplePrice.Charged.Roots.low

-- RootCharges
#print axioms TriplePrice.Charged.Roots.product_recip
#print axioms TriplePrice.Charged.Roots.primitive_phase
#print axioms TriplePrice.Charged.Roots.phase_value
#print axioms TriplePrice.Charged.Roots.correction_value
#print axioms TriplePrice.Charged.Roots.physical_iff
#print axioms TriplePrice.Charged.Roots.scale_value

-- RootDistance
#print axioms TriplePrice.Charged.Roots.power
#print axioms TriplePrice.Charged.Roots.inverse
#print axioms TriplePrice.Charged.Roots.unit
#print axioms TriplePrice.Charged.Roots.switch
#print axioms TriplePrice.Charged.Roots.power_le
#print axioms TriplePrice.Charged.Roots.distance

-- RootNormalizer
#print axioms TriplePrice.Charged.Roots.single
#print axioms TriplePrice.Charged.Roots.two
#print axioms TriplePrice.Charged.Roots.bound
#print axioms TriplePrice.Charged.Roots.denominator

-- RootScalars
#print axioms TriplePrice.Charged.Roots.to_grid
#print axioms TriplePrice.Charged.Roots.lift_block
#print axioms TriplePrice.Charged.Roots.normalizer
#print axioms TriplePrice.Charged.Roots.push

-- RootSeparation
#print axioms TriplePrice.Charged.Roots.int_ok
#print axioms TriplePrice.Charged.Roots.small_inverse
#print axioms TriplePrice.Charged.Roots.separation

-- RowProducts
#print axioms TriplePrice.Charged.Level.Close.weaken
#print axioms TriplePrice.Charged.Level.Close.mul
#print axioms TriplePrice.Charged.Level.Close.pow
#print axioms TriplePrice.Charged.Level.Close.mul_same
#print axioms TriplePrice.Charged.Level.Close.change
#print axioms TriplePrice.Charged.Level.Close.scale
#print axioms TriplePrice.Charged.bit_columns

-- RowRelations
#print axioms TriplePrice.Bier.eliminate
#print axioms TriplePrice.Bier.complement
#print axioms TriplePrice.Bier.earlier
#print axioms TriplePrice.Bier.too_large

-- SaturatedCopies
#print axioms TriplePrice.Profile.Orbit.replicated

-- SeparateScales
#print axioms TriplePrice.Mean.sum_sup
#print axioms TriplePrice.Mean.separate

-- SharedCopies
#print axioms TriplePrice.Profile.Orbit.Copies.inject
#print axioms TriplePrice.Profile.Orbit.Copies.charts
#print axioms TriplePrice.Profile.Orbit.Copies.same

-- SharedRate
#print axioms TriplePrice.Charged.Bands.amount_pos
#print axioms TriplePrice.Charged.Bands.rate_exists
#print axioms TriplePrice.Charged.Bands.Shared.interior
#print axioms TriplePrice.Charged.Bands.lower_index
#print axioms TriplePrice.Charged.Bands.left_active
#print axioms TriplePrice.Charged.Bands.unit_rate
#print axioms TriplePrice.Charged.Bands.Shared.long_side

-- SharpPinning
#print axioms TriplePrice.Profile.Sharp.supports
#print axioms TriplePrice.Profile.Sharp.supports_equal
#print axioms TriplePrice.Profile.Sharp.formula
#print axioms TriplePrice.Profile.Sharp.sharp

-- ShortWitness
#print axioms TriplePrice.Charged.Bands.second_band
#print axioms TriplePrice.Charged.Bands.cost_move
#print axioms TriplePrice.Charged.Bands.cost_one
#print axioms TriplePrice.Charged.Bands.short_witness

-- SliceBasis
#print axioms TriplePrice.Bier.full_family
#print axioms TriplePrice.Bier.col_sub
#print axioms TriplePrice.Bier.col_card
#print axioms TriplePrice.Bier.unit_row
#print axioms TriplePrice.Bier.standard_span
#print axioms TriplePrice.Bier.standard_size
#print axioms TriplePrice.Bier.sliceBasis_row
#print axioms TriplePrice.Bier.diagonal_row
#print axioms TriplePrice.Bier.diagonal_module

-- Slices
#print axioms TriplePrice.outerKey_injective
#print axioms TriplePrice.pivot_outerKey
#print axioms TriplePrice.mass_outerKey
#print axioms TriplePrice.mass_rows
#print axioms TriplePrice.mass_cols
#print axioms TriplePrice.columns_le_rows

-- SlopeLabels
#print axioms TriplePrice.Flags.Degree.extremes
#print axioms TriplePrice.Flags.Steps.nested
#print axioms TriplePrice.Flags.Steps.mem_label
#print axioms TriplePrice.Flags.Steps.labelled
#print axioms TriplePrice.Flags.Steps.reindex
#print axioms TriplePrice.Flags.Steps.sorted

-- SlopeMaximum
#print axioms TriplePrice.Flags.Degree.supermod
#print axioms TriplePrice.Flags.Degree.candidates
#print axioms TriplePrice.Flags.Degree.wins_exists
#print axioms TriplePrice.Flags.Degree.greatest
#print axioms TriplePrice.Flags.Degree.optimal
#print axioms TriplePrice.Flags.Degree.largest
#print axioms TriplePrice.Flags.Degree.antitone_step

-- SlopeSides
#print axioms TriplePrice.Flags.Degree.across
#print axioms TriplePrice.Flags.Degree.nearby
#print axioms TriplePrice.Flags.Degree.left
#print axioms TriplePrice.Flags.Degree.right_exists
#print axioms TriplePrice.Flags.Degree.above_wins
#print axioms TriplePrice.Flags.Degree.above_iff

-- SmithEnergy
#print axioms TriplePrice.Descent.Cap.transpose
#print axioms TriplePrice.Descent.Cap.right
#print axioms TriplePrice.Descent.Cap.left
#print axioms TriplePrice.Descent.diagonal_cap
#print axioms TriplePrice.Descent.energy_le_of_diagonal_cap
#print axioms TriplePrice.Descent.Core.cap_iff

-- SortedDiagonal
#print axioms TriplePrice.Flags.into_sum
#print axioms TriplePrice.Flags.smallest
#print axioms TriplePrice.Flags.identity_prefix

-- SplitPivot
#print axioms TriplePrice.Descent.head_mul
#print axioms TriplePrice.Descent.head_diag
#print axioms TriplePrice.Descent.Through.trans
#print axioms TriplePrice.Descent.Through.head
#print axioms TriplePrice.Descent.pivot_rows
#print axioms TriplePrice.Descent.pivot_cols

-- StrictSplitting
#print axioms TriplePrice.Flags.axis_mem
#print axioms TriplePrice.Flags.constr_carries
#print axioms TriplePrice.Flags.section_of_quotient
#print axioms TriplePrice.Flags.retraction_of_subspace

-- TailChange
#print axioms TriplePrice.Charged.divided_tail
#print axioms TriplePrice.Charged.tail_change
#print axioms TriplePrice.Charged.divided_change

-- TailOrder
#print axioms TriplePrice.sum_le_of_tails
#print axioms TriplePrice.sum_le_with_losses
#print axioms TriplePrice.mem_heavier
#print axioms TriplePrice.mass_le_prefix

-- Tensor
#print axioms TriplePrice.tensor_apply
#print axioms TriplePrice.carries_split
#print axioms TriplePrice.carries_left_face
#print axioms TriplePrice.carries_right_face
#print axioms TriplePrice.balanced_tensor

-- TiltEnvelope
#print axioms TriplePrice.Mean.Above.tilt
#print axioms TriplePrice.Mean.Above.tilt_inf
#print axioms TriplePrice.Mean.error_nonneg
#print axioms TriplePrice.Mean.error_zero
#print axioms TriplePrice.Mean.tilt_control
#print axioms TriplePrice.Mean.coordinate_tilts

-- Triangular
#print axioms TriplePrice.carries_triangular_face
#print axioms TriplePrice.triangular_split
#print axioms TriplePrice.balanced_triangular

-- TriangularCoupling
#print axioms TriplePrice.grades_balanced

-- TriangularRows
#print axioms TriplePrice.Bier.EquivalentRows.symm
#print axioms TriplePrice.Bier.EquivalentRows.trans
#print axioms TriplePrice.Bier.triangular_change

-- UnitCorner
#print axioms TriplePrice.Flags.UnitChange.component
#print axioms TriplePrice.Flags.unit_corner
#print axioms TriplePrice.Flags.local_cut

-- UnitReference
#print axioms TriplePrice.Profile.Orbit.Whole.mul
#print axioms TriplePrice.Profile.Orbit.Whole.sum
#print axioms TriplePrice.Profile.Orbit.Whole.adj
#print axioms TriplePrice.Profile.Orbit.Whole.reflect
#print axioms TriplePrice.Profile.Orbit.Witness.stable

-- WeightedRows
#print axioms TriplePrice.Profile.row_minor
#print axioms TriplePrice.Profile.cramer_rows
#print axioms TriplePrice.Profile.weighted_rows

-- WeightedSlice
#print axioms TriplePrice.Bier.too_early
#print axioms TriplePrice.Bier.weighted_span
#print axioms TriplePrice.Bier.binary_span

-- Window
#print axioms TriplePrice.window_mono
#print axioms TriplePrice.window_shift
#print axioms TriplePrice.supported_mono
#print axioms TriplePrice.window_cross
#print axioms TriplePrice.window_cross_le

-- WordBound
#print axioms TriplePrice.Word.frequent
#print axioms TriplePrice.Word.window_inj
#print axioms TriplePrice.Word.descending
#print axioms TriplePrice.Word.finite_words
