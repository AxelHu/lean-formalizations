# Entropy on curves and Mahler measure

This directory contains the Lean 4.29.0 proofs for the three- and four-map results, a short integer calculation and the verification records. Axel Hu sponsored the work. OpenAI Codex developed the mathematics and the formalization.

## What is proved

| Paper | Begin with | Scope |
| --- | --- | --- |
| Theorem 1.1, selection | [Select](formal/MahlerCurves/Select.lean) and [Initial](formal/MahlerCurves/Initial.lean) | One curve through the point, chosen before the law or word length. Its partitions agree with the point whenever $2n<M$, including every length for transcendental ratios. No lattice input. |
| Theorem 1.1 and Corollary 1.3 | [Comparison](formal/MahlerCurves/Comparison.lean) and [Question](formal/MahlerCurves/Question.lean) | Product laws, finite extra records and the rate for independent identically distributed letters. `single_curve` and `question_1_5` take the lattice estimate below. The hypotheses need only vertical lines and rational graphs arising from word differences, a subfamily of the curves in [Rapaport and Varjú, Question 1.5](https://arxiv.org/pdf/2010.01022v3#page=6). |
| Section 11, one equation | [Certificate](formal/WordComponents/Certificate.lean) and [Counterexample](formal/WordComponents/Counterexample.lean) | The counterexample for the entire zero set of one equation includes rational parameters of unbounded Mahler measure. No lattice input. |
| Section 11, two equations | [Two](formal/WordComponents/Two.lean) and [Dichotomy](formal/WordComponents/Dichotomy.lean) | Two equations recover the graph partition at every length given a nontrivial relation on a graph with infinitely many first coordinates. That reduction needs no lattice input. The quantitative dichotomy uses the same input as the three-map bound. |

### External estimate

[LatticeInput](formal/MahlerCurves/LatticeInput.lean) is a hypothesis of the quantitative theorems. For a lattice whose rank-$k$ sublattices have covolume at least $b^{k/2}$, divide by $\sqrt b$ and work in its span. [Letwin, Reis and Rothvoss, Corollary 4.4, (4.6)](https://arxiv.org/pdf/2610.29238v2#page=19) with $s^2=4\pi/b$ bounds the Gaussian sum. Restricting to a finite subset gives exactly the input used in Lean. The cited estimate itself is external. The audit checks the implications with that hypothesis visible.

### Differences from the text

* Section 11 concerns the two readings of [Varjú, Question 11](https://arxiv.org/pdf/2509.22042v2#page=12). The negative answer applies to **all components together** of a single word equation in the original domain. A graph component alone has a positive answer.
* Lean marks pairs of whole words and uses $2\cdot4^{-25}(\log 2)/25$. The paper also marks just the relevant bits, obtaining $2^{-29}(\log 2)/25$. Both constants suffice.
* The positive four-map result uses the uniform three-letter cost $G(M)$ in Lean. Section 6 uses the sharper variance of two fair bits. A bound $M\le B$ implies the strict bound $M<B+1$.
* The general many-column theorem, sharpness and optimal threshold asymptotics, the estimates on a prescribed rational graph and the fixed-field refinements are proved in the paper. The Lean development covers the specific results listed above.

## Reproduction

Use a Linux shell with Elan, Git, Python 3 and GNU coreutils. From this directory run

~~~sh
bash verify.sh sources
lake exe cache get
bash verify.sh
~~~

The first command compares all source and evidence hashes and recomputes the integer certificate from [check.py](check.py) against [its output](evidence/certificate.log). The remaining commands use [the locked Mathlib revision](lake-manifest.json), build both libraries, check signatures, audit declarations and replay both roots using Lean's checker. Reuse an existing build with `bash verify.sh audit`. The local logs go in `.lake/audit/`. There are no external Python dependencies.

| Library | Modules | Declarations | Proof constants | Signature checks | Audit and replay |
| --- | ---: | ---: | ---: | --- | --- |
| MahlerCurves | 34 | 407 | 312 | [Statements](checks/MahlerCurvesStatement.lean) · [Output](evidence/MahlerCurves-Statement.log) | [Audit](checks/MahlerCurvesAudit.lean) · [Result](evidence/MahlerCurves-Audit.log) · [Replay](evidence/MahlerCurves-replay.log) · [Fresh](evidence/MahlerCurves-fresh.log) |
| WordComponents | 27 | 337 | 223 | [Statements](checks/WordComponentsStatement.lean) · [Output](evidence/WordComponents-Statement.log) | [Audit](checks/WordComponentsAudit.lean) · [Result](evidence/WordComponents-Audit.log) · [Replay](evidence/WordComponents-replay.log) · [Fresh](evidence/WordComponents-fresh.log) |

The audits allow propositional extensionality, classical choice and quotient soundness. A successful audit does not discharge an explicit hypothesis.

The code uses the [MIT license](LICENSE). Parts of [Gram](formal/MahlerCurves/Gram.lean) and [Mahler](formal/MahlerCurves/Mahler.lean) come from [TwoStrips](https://github.com/AxelHu/math-research/tree/00f485bc6e1b5adb3c359e3415c59ddf3c77cc83/formal/TwoStrips). The adaptation from Mathlib retains its attribution and [Apache 2.0 license](LICENSE.mathlib).
