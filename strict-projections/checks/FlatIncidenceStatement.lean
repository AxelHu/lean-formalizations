import FlatIncidence

/-!
The strict-witness section has deterministic kernels. The finite coupling
and stability arguments use exact weights. Entropies use natural logs.
The full stationary and geometric theorems are proved on paper.
-/

-- MaxBin
#print FlatIncidence.Bin.hit
#print FlatIncidence.Bin.above
#print FlatIncidence.Bin.miss
#check FlatIncidence.Bin.charge
#check FlatIncidence.Bin.selected_mass

-- BinEntropy
#print FlatIncidence.Bin.entropy
#check FlatIncidence.Bin.tangent
#print FlatIncidence.Bin.mass
#print FlatIncidence.Bin.cell
#print FlatIncidence.Bin.chance
#check FlatIncidence.Bin.chance_pos
#check FlatIncidence.Bin.chance_cost
#check FlatIncidence.Bin.conditional

-- Variation
#print FlatIncidence.Variation.mass
#print FlatIncidence.Variation.Kernel
#print FlatIncidence.Variation.defect
#print FlatIncidence.Variation.diff
#check FlatIncidence.Variation.marginal
#check FlatIncidence.Variation.kernel_change
#check FlatIncidence.Variation.stability
#print FlatIncidence.Variation.branch
#check FlatIncidence.Variation.refine_two

-- FiniteReading
#print FlatIncidence.Bin.label
#check FlatIncidence.Bin.sampled_pos
#check FlatIncidence.Bin.as_sum
#check FlatIncidence.Bin.pair_mass
#check FlatIncidence.Bin.pair_chain
#check FlatIncidence.Bin.coarsen
#check FlatIncidence.Bin.list_cost

-- Motion
#check FlatIncidence.Bin.motion_cost
#check FlatIncidence.Bin.motion_mass
#check FlatIncidence.Bin.mass_le

-- Schubert
#print FlatIncidence.Schubert.score
#check FlatIncidence.Schubert.score_eq
#check FlatIncidence.Schubert.strict_iff
#check FlatIncidence.Schubert.closed_iff
#print FlatIncidence.Schubert.feasible
#print FlatIncidence.Schubert.codim
#check FlatIncidence.Schubert.monotone
#check FlatIncidence.Schubert.strict_optimum
#check FlatIncidence.Schubert.closed_optimum
#check FlatIncidence.Schubert.stratum

-- Incidence
#check FlatIncidence.Schubert.map_inf
#check FlatIncidence.Schubert.shrink
#check FlatIncidence.Schubert.nested
#check FlatIncidence.Schubert.incidence
#check FlatIncidence.Schubert.list_cover

-- StrictRank
#print FlatIncidence.RankProfile.cost
#print FlatIncidence.RankProfile.Strict
#check FlatIncidence.RankProfile.largest
#check FlatIncidence.RankProfile.smallest
#check FlatIncidence.RankProfile.rank_bound
#check FlatIncidence.RankProfile.witness

-- Readings
#check FlatIncidence.Readings.scalar_gain
#check FlatIncidence.Readings.scalar_upper
#check FlatIncidence.Readings.gain_if_active
#print FlatIncidence.Readings.Represents
#check FlatIncidence.Readings.add_active
#check FlatIncidence.Readings.general_position

-- Marker
#print FlatIncidence.Marker.blocked
#check FlatIncidence.Marker.width
#check FlatIncidence.Marker.available
#check FlatIncidence.Marker.first_gap
