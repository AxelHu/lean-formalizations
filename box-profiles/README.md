# Spatial profiles of multiplicative orbits

Lean 4.29.0. All the declarations below are in `BoxRank`. The 32 modules are a partial formalization. They check finite arguments of the paper independently of the limiting argument.

## Entry points

* [BZSelect.lean](BZSelect.lean) proves `select_cells`. Encode an integral simplex by its upper face and the negatives of its lower faces, with a common translation to nonnegative integers. The sum for a unit cell is a fixed constant plus one. Width is the sum of the face maxima minus this constant. [BZMesh.lean](BZMesh.lean) proves the required intersecting submodularity. [BZObstruction.lean](BZObstruction.lean) and [BZPartition.lean](BZPartition.lean) prove coverage by maximal tight sets and every subfamily budget. [BZEnclosures.lean](BZEnclosures.lean) proves separation even for closed hulls at finite mesh.
* [BZShared.lean](BZShared.lean) proves the finite average inequalities for the private increment and for translated readings. The translated mean error and the inequalities on the increments are inputs. The paper derives them from the simplex and the window.
* [BZBlock.lean](BZBlock.lean) proves `Tree.block` for an arbitrary finite uniformly branching tree. Its loss is computed from the actual positive conditional drifts. It uses the one-step clipping inequalities in [BZSingleCap.lean](BZSingleCap.lean) and [BZCapStep.lean](BZCapStep.lean), the iteration in [BZIteration.lean](BZIteration.lean) and the squared positive part in [BZLeaf.lean](BZLeaf.lean). The number of clipping thresholds is independent of the depth.
* [BZPanel.lean](BZPanel.lean) and [BZSwitch.lean](BZSwitch.lean) combine two independent directional majorants with a short-simplex test. [BZCombined.lean](BZCombined.lean) proves `Tree.two_directions`, the one-block estimate, given the endpoint representation and these bounds. The geometric detection of large jumps, grid averaging and passage to the limit are on paper.
* [BZDeadline.lean](BZDeadline.lean) and [BZStopped.lean](BZStopped.lean) construct the latest deadlines and prove that information stops, assuming the finite prefix gluing inequality `Glue`. [BZTwoRates.lean](BZTwoRates.lean) proves `two_rate_partition` from explicit rate assumptions. [BZClockStep.lean](BZClockStep.lean) gives the converse one-step feasibility test.
* [BZTail.lean](BZTail.lean) proves the square remainder and its equality case. [BZClipped.lean](BZClipped.lean) and [BZSlope.lean](BZSlope.lean) prove the area inequalities for a clipped derivative. [BZValue.lean](BZValue.lean) and [BZSharp.lean](BZSharp.lean) give the telescoping bound `partition_bound`, the contact identity and the equality step through the transition. The root relation, sign conditions and the tangency identifying the transition are parameters as indicated in the statements.

The real and p-adic counting argument, complexity descriptions, entropy rigidity, joint laws, geometric changes of coordinates and measure limits, infinite constructions and the two-rate optimization as a whole are not formalized here. The Lean results with an explicit hypothesis do not discharge that hypothesis for the dynamical system.

## Reproduction

Run `python3 -B verify.py /path/to/lake-project` with the pinned Lean binaries on PATH. The Lake project supplies the nine prebuilt git packages pinned at the start of [verify.py](verify.py). Only the package library directories and a new temporary directory are on the Lean search path. No project modules or local objects are needed.

[Routes.lean](Routes.lean) imports all 32 modules. It walks every constant of the specified modules, rejects unsafe declarations and local axioms, and checks the axiom closure against `propext`, `Classical.choice` and `Quot.sound`. All 126 explicitly named theorems are also printed with their individual dependencies. The run counted 188 proof constants including generated ones. The script invokes Lean's kernel replay tool on every project module and checks source and object digests again. External packages are reused.

[Optional numerical checks](spectrum.py) use the Python standard library. Run python3 spectrum.py. They are independent of the Lean proofs.
