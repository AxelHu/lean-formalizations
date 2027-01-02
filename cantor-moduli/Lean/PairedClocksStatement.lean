import PairedClocks

/-!
Finite asymmetric allocation and charge for a pair of deterministic
lists of clocks. A numerical Band certificate is sufficient input for
each component of a block. The proof does not assume a lower bound on
an excursion probability. The frequency of rounding from logarithmic
forms, analytic choice of the blocks and passage to infinite paths
are proved in the accompanying manuscript.
-/
open CantorModuli Swing

#print Clock.Band
#print Certified
#print Blocks
#print Attains
#print Fibres
#print Coupled

#check Certified.spend
#check Swing.settle
#check Barrier.account
#check Blocks.up
#check Blocks.down
#check Blocks.concentrate
#check Blocks.return_bound
#check Fibres.return_loss
#check Coupled.charge
#check Coupled.loss

#print axioms Barrier.move
#print axioms Coupled.loss
