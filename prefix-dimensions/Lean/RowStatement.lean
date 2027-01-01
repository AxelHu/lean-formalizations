import RowWindows

/-!
# Reader entry point

All entries are proved theorems. The paper explains how the finite
trees, arities, packet labels and template alphabets are specialized.
-/

open RowWindows
#check Routing.exact_criterion
#check Routing.finite_routing

#check Compare.support_surplus
#check Compare.floor_test
#print Compare.Converts
#check Compare.full_prefix_iff
#check Compare.logarithmic_register

#check Made.local_reduction
#check Reduced.forced_gap
#check Padded.quiet
#check Padded.mixing
#check Bands.simultaneous
#check Bands.translated_band

#print axioms RowWindows.Routing.finite_routing
#print axioms RowWindows.Compare.full_prefix_iff
#print axioms RowWindows.Compare.logarithmic_register
#print axioms RowWindows.Padded.quiet
#print axioms RowWindows.Bands.simultaneous
