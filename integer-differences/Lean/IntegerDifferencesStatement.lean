module
import IntegerDifferences

/-!
# Reader for Two integral prices of a shared product table

The multiplier (the quantity being recovered) and the number of matrix
copies are independent parameters. The last input to tariff is the cost
of each individual product row for the specified list of weighted tests.
The manuscript constructs the test law and the shared grids.
-/

open PrefixChoice.Stencil
#print PrefixChoice.Stencil.Correct
#print PrefixChoice.Stencil.HasRule
#check unit_rule_iff
#check Correct.unit_bound
#check Correct.even_bound
#check Correct.double_bound
#check block_transform
#check hamming_radii
#check hamming_raw
#check double_hamming
#print PrefixChoice.Stencil.Decode
#print PrefixChoice.Stencil.Table
#print PrefixChoice.Stencil.bill
#check joint_support
#check Decode.half
#check Table.contract
#check Table.twice_price
#check Table.unit_price
#check array_bound
#check tariff
#print axioms PrefixChoice.Stencil.unit_rule_iff
#print axioms PrefixChoice.Stencil.Correct.even_bound
#print axioms PrefixChoice.Stencil.double_hamming
#print axioms PrefixChoice.Stencil.Table.twice_price
#print axioms PrefixChoice.Stencil.array_bound
#print axioms PrefixChoice.Stencil.tariff
