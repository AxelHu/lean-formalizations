module
import WindowTables

/-!
# Finite tables for prefix list bounds

The main finite statements are finite_tables and universal. All
bounds are over actual prefix trees. The latter statement chooses
the same infinite strings at every depth. The alphabet and the
readability relation are arbitrary, subject to Mesh and an
unreadable set of the next size.

The calculus of the inverse recurrences, the real geometry, and
the passage from residue cylinders to measures are on paper.
-/

open PrefixChoice.Window
open PrefixChoice.Window.Game

#print PrefixChoice.Window.Mesh
#print PrefixChoice.Window.Capped
#print PrefixChoice.Window.Game.Chart
#print PrefixChoice.Window.Game.Challenge
#print PrefixChoice.Window.Game.Closed
#print PrefixChoice.Window.Game.clock
#print PrefixChoice.Window.Game.FitsHeight
#print PrefixChoice.Window.Game.Admitted
#print PrefixChoice.Window.Game.Least

#check extract
#check density
#check Closed.split_active
#check Closed.reset
#check automatically_closed
#check five_iff
#check Closed.capacity_limit
#check build_distinct
#print PrefixChoice.Window.Game.Fan
#check Fan.build
#check Closed.fan
#check build_inner
#check Closed.height
#check density_seven
#check density_inner
#check density_capacity
#check guard_word
#check Grid.label_refines
#check Grid.round
#check Round.extend
#check round_cost
#check buy_round
#check from_table
#check all_linear
#check finite_tables
#check History.layer_iff
#check History.interval
#check universal

#print axioms PrefixChoice.Window.Game.density
#print axioms PrefixChoice.Window.Game.five_iff
#print axioms PrefixChoice.Window.Game.Fan.build
#print axioms PrefixChoice.Window.Game.Closed.fan
#print axioms PrefixChoice.Window.Game.build_inner
#print axioms PrefixChoice.Window.Game.Closed.height
#print axioms PrefixChoice.Window.Game.build_distinct
#print axioms PrefixChoice.Window.Game.Closed.capacity_limit
#print axioms PrefixChoice.Window.Game.guard_word
#print axioms PrefixChoice.Window.Game.Grid.round
#print axioms PrefixChoice.Window.Game.finite_tables
#print axioms PrefixChoice.Window.Game.universal
