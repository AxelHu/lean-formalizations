module
import DifferenceRigidity

/-!
# Finite steps in reconstructing difference tables

* The integer route theorem starts with an aligned row alphabet.
  Its observations are joint distributions at the ends of hidden walks.
* The decoder takes polynomial channels, their pair factors and their
  compatibility under pinning a third arm. It proves simultaneous
  realization, without any assumptions on the signs of the rates.
* The last theorem uses observable product laws on schedules supplied
  for all intersections. It gives full independence of the hidden
  answers. An idle test has to force a loop.

* For arbitrary finite conditional mixtures we compare each update
  with its local transition and sum the resulting covariance bound.
* For a graded coefficient algebra with an Euler derivative, we
  prove the explicit cutoff using the identities Q D L = D Q.

The probabilistic setup, KL estimates, evaluation of analytic germs
and their factors, application of the graded algebra to probabilities,
arithmetic reconstruction, geometry and tensor costs are on paper.
-/

open PrefixChoice.Trade.Route
open PrefixChoice.Rigid

#print PrefixChoice.Trade.Route.Board
#print PrefixChoice.Trade.Route.correction
#check end_test
#check pair_components
#check reconstruct
#check unbiased
#check observe_correct
#check paySum_correct
#check from_observations

#print PrefixChoice.Rigid.Channel
#print PrefixChoice.Rigid.Readout
#check Channel.two_steps
#check Channel.connected
#check Split.fourth
#check Split.recombine
#check Coordinates.full
#check Readout.decode

#print PrefixChoice.Rigid.Trial.Test
#print PrefixChoice.Rigid.Trial.ScheduleEvidence
#print PrefixChoice.Rigid.Trial.productLaw
#check Trial.Test.posterior
#check Trial.idle_step
#check Trial.read_tape
#check Trial.independent
#check Trial.complete_law
#check Trial.root_law
#check Trial.score

#print PrefixChoice.Rigid.Posterior.Fiber
#check Posterior.covariance
#check Posterior.bound
#check Posterior.bound_square
#check Posterior.Fiber.propagated
#check Posterior.contract
#check Posterior.all_sites

#print PrefixChoice.Rigid.Taylor.Grading
#check Taylor.Grading.read
#check Taylor.Grading.remainder
#check Taylor.Grading.cleared
#check Taylor.Grading.remove
#check Taylor.Grading.cutoff
#check Taylor.Grading.logarithms

#print axioms PrefixChoice.Trade.Route.from_observations
#print axioms PrefixChoice.Rigid.Split.fourth
#print axioms PrefixChoice.Rigid.Readout.decode
#print axioms PrefixChoice.Rigid.Trial.idle_step
#print axioms PrefixChoice.Rigid.Trial.root_law
#print axioms PrefixChoice.Rigid.Trial.score
#print axioms PrefixChoice.Rigid.Posterior.all_sites
#print axioms PrefixChoice.Rigid.Taylor.Grading.logarithms
