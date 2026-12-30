# Distant windows and projection recovery

Lean 4.29.0 companion to the sections on infinite mean contraction and on recovering a point from a projection. Import CubePrecision for the square example. All displayed success probabilities in that example use the maximum of the two coordinate errors. The dyadic radii range over all natural k, including zero.

## Reproduction

Use the nine mathlib dependencies locked in entropy-and-tensors at commit 718c7450b1c71325da75f55ed386fa8d35541c4d, with their ordinary build objects. Put the matching Lean 4.29.0 bin directory on PATH. Run this in the extracted directory.

~~~sh
python3 -B verify.py /path/to/entropy-and-tensors
~~~

The driver checks locked revisions and tracked dependency edits, copies only the packaged Lean sources into an empty directory, builds with warnings as errors, audits every declaration and replays the project modules with leanchecker. It checks that selected proof dependencies really occur. It needs only git, Python, Lean, leanchecker and the locked dependencies. It imports no other project object. Concordance.md lists the source units in each module.

## Results and interfaces

Names below are relative to RenewalWindow.

* Steps.closed_window proves the vanishing of both expected visits and the probability of any visit to a fixed-width closed interval going to positive infinity. This is the iid countable case of the window lemma. It uses the actual product measure and requires a positive lower bound on lengths and infinite mean. No alphabet entropy, density or nonarithmetic hypothesis is used. Equation.finite_if_visible gives the underlying deterministic estimate. The iid limit belongs to classical renewal theory.
* Common.translations proves the fixed-threshold finiteness statement for translates. Common.countable uses a compact patch, a uniform bi-Lipschitz bound and normalized small-value estimates. Common.Images.countable and Common.fixed_target allow changes of rank, with gaps assumed for individual images. The measures are compared through the total mass of their lattice infimum. The gap property and small-value bounds are inputs here.
* Branch.no_graph excludes correct guesses on any set of positive probability from a finite list of possible intermediate words and two conflicting continuations. Branch.Observation.guess proves an exponential upper bound at the actual word scale in a general metric observation model. It takes a pair of separated blocks of common width at each state and a uniform probability lower bound. Its factor is 1 - δ/2. The sharper factor 1 - δ of the paper uses both deficits.
* Cube.evaluate, Cube.hidden_iff and Cube.rational prove the formula for a word, the integer-kernel criterion for a hidden pair in a full digit cube, and its rational-slope specialization. The jump field is J - 1. The origin uses the first letter on the left. Cube.point is the actual convergent series.
* Cube.graph_null and Cube.lattice_decay prove the guessing obstruction and the word-scale estimate for the cube when the kernel meets the integer lattice nontrivially. Cube.two_sided gives the fixed-precision rate with tail P(J ≥ k+1) = 1/(k+1), allowing dependence between digit and jump. The formal proof uses direct induction in the resolution index and a separate bound on a long block.
* Cube.SquareLaw.letter computes each assignment probability as 1/(4J(J+1)). Cube.SquareLaw.concrete has no distributional premise. For each rational slope r the probability of guessing the point exactly is zero for any Borel guess from the projection. At precision 2^(-k) every such guess succeeds with probability at most C(r)/(k+1), and a constant guess succeeds with probability at least 1/(4(k+1)).

## Scope

The package does not prove the dependent renewal statement, the Gaussian information argument producing gaps, the polynomial sublevel argument, the sublinear entropy theorem at infinite mean or the reduction from a finite kernel orbit to the return system. In particular the arithmetic exclusion of a finite hidden pair for an irrational slope is checked, while recovery for all such slopes uses the entropy theorem on paper. The interpretation via nonatomic conditional laws uses disintegration and measurable choices in the article. The proof here gives the corresponding zero probability for every measurable graph directly.
