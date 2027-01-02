module
import CantorWindows

/-!
# Reader for Common translate windows at every prefix

Start at Mesh, read and Capped. Finite words have arbitrary
extensions beyond the indicated depth. The paper chooses the
lengths in Mesh.five_lists and builds the nested reset schedule.
For positive rates the finite hypotheses are the incident sums
in Sample.avoid_boxes and the tree prices in Prices. The shape
count and the dimension arguments are in the manuscript.
-/

open PrefixChoice.Window

#print PrefixChoice.Window.Mesh
#print PrefixChoice.Window.read
#print PrefixChoice.Window.Capped
#check Mesh.direct
#check Mesh.common_bound
#check cap_step
#check Mesh.first_tier
#check cap_repeat
#check Mesh.rolling
#check Mesh.bounded_tier
#print PrefixChoice.Window.Ladder
#check Screen.fifth
#check Mesh.slow_window
#check noLadder_card
#check Mesh.five_lists
#print PrefixChoice.Window.Reset
#check Reset.five
#print PrefixChoice.Window.Cover
#check Cover.all_levels
#print PrefixChoice.Window.Sample.Local
#check Sample.Local.avoid
#check Sample.avoid_boxes
#print PrefixChoice.Window.work
#check partition_work
#print PrefixChoice.Window.Prices
#print PrefixChoice.Window.Contracts
#check Prices.small_rate
#check Prices.high_rate
#check Contracts.polynomial
#print PrefixChoice.Window.Cuts
#check Mesh.witness
#check Mesh.cut_cap
#check stop_bound

#print axioms PrefixChoice.Window.cap_step
#print axioms PrefixChoice.Window.Mesh.rolling
#print axioms PrefixChoice.Window.Mesh.five_lists
#print axioms PrefixChoice.Window.Reset.five
#print axioms PrefixChoice.Window.Cover.all_levels
#print axioms PrefixChoice.Window.Sample.avoid_boxes
#print axioms PrefixChoice.Window.Prices.small_rate
#print axioms PrefixChoice.Window.Prices.high_rate
#print axioms PrefixChoice.Window.Contracts.polynomial
#print axioms PrefixChoice.Window.Mesh.witness
