module
import PrefixDelay

/-!
# Reading an integral approximation with one matching

The errors are supplied as a product with an explicit common inner
index R. Each complete block of four observations is supplied as two
rank-one arrays. Clock also allows repeated vertices and padding.
-/

open PrefixChoice.Delay
#check Clock
#print Clock
#print Certificate
#print Reads
#check tensor_pair
#check Certificate.diagonal
#check choose_common
#check Clock.trace
#check prime_delay
#check unit_delay
#check factorial_or_matching
#check factorial_divides
#print axioms PrefixChoice.Delay.prime_delay
#print axioms PrefixChoice.Delay.unit_delay
#print axioms PrefixChoice.Delay.factorial_divides
