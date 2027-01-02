import CantorModuli

/-!
# Reader entry point

The error map, counting objects and arity table are printed to make
the endpoints explicit. The ordered-field accounting takes finite
geometric input. No claim of a formal metric-space construction or
an unconditional Diophantine estimate is implicit in these signatures.
-/

open CantorModuli

#print Tree.Forest
#print Tree.Maps
#print Tree.Converts
#print Tree.errorMap
#print Tree.loss
#check Tree.Converts.monotone
#check Tree.conversion_cost
#check Tree.rank_budget
#print Tree.Table
#check Tree.Table.all_depths
#check Tree.Table.rank_iff_best
#check Tree.Table.exact_iff

#check Tree.Table.cycle_copies
#check Tree.Table.cycle_exact
#check Tree.Table.cycle_rank
#check Rule.evolution
#check Rule.clock_bound
#check Rule.wait_upper
#check Rule.clock_multi
#print Rule.FirstCross
#check Rule.inverse_clock

#print Clock.Certificate
#print Clock.Tested
#check Clock.paid_band
#print Clock.Band
#check Clock.Band.spend
#print Certified
#print FirstBound
#check sharp_coverage
#check prepaid

#check Rotation.cell_avoidance
#check Pairing.split_budget
#check Pairing.middle
#check Pairing.total_excess
#check Pairing.epochs

#print axioms Tree.rank_budget
#print axioms Tree.Table.rank_iff_best
#print axioms Tree.Table.cycle_rank
#print axioms Rule.inverse_clock
#print axioms sharp_coverage
#print axioms prepaid
#print axioms Rotation.cell_avoidance
#print axioms Pairing.split_budget
#print axioms Pairing.middle
