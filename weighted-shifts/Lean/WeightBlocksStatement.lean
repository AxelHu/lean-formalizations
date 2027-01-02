module
import WeightBlocks

/-!
# Read-only entry points
The finite product theorem includes actual output laws.  The reverse
tests include all multiplicities, with the ambient scaling done in the paper.
-/

open WeightBlocks
open WeightBlocks.Pool
#check Family
#check scoreLog
#check Law
#check Optimum
#check Family.prices
#check cover_price
#check Reduce.round_up
#check Schedule.output_law
#check Schedule.test
#check low_probability
#check direct_frostman
#check entropy_threshold
#check Triad.first
#check Triad.second_perm
#check Triad.third_perm
#check prefix_gain
#check charges_lower
#check cheap_prefix
#check Rare.entry
#check Rare.cheap_group
#check Deadline.read_moments
#check Deadline.logarithmic_cost
#check Deadline.iid_interval
#check Deadline.missed
#print axioms WeightBlocks.Deadline.iid_interval
#print axioms WeightBlocks.Deadline.missed
#print axioms WeightBlocks.Pool.entropy_threshold
#print axioms WeightBlocks.Pool.direct_frostman
#print axioms WeightBlocks.cheap_prefix
#print axioms WeightBlocks.Rare.cheap_group
