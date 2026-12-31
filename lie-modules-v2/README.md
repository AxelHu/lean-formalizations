# Lie modules, affine flags and the Dynkin operator

**Companion to version 2**  
Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

[Paper](paper/paper.pdf) · [TeX](paper/paper.tex) · [Changes](CHANGES.md) · [Proof guide](PROOF-GUIDE.md) · [Declarations](DECLARATIONS.md) · [Reader](checks/Reader.lean) · [Reader output](evidence/Reader.log)

This is a standalone source package. The [first version](https://hexagonmath.org/2612.12099v1) and [its original verification files](https://github.com/AxelHu/lean-formalizations/tree/303c91fe3f6fb2375368de77a08d3046c250bd10/lie-modules) remain separate. The second version includes the actual local comparisons and classifications, together with the numerical labels and the faithful degree-six word matrix. Several proofs differ materially from the paper's first arguments. The [guide](PROOF-GUIDE.md) explains the scope result by result.

## First reading

* For the small counterexample start at [the scalar check](formal/LieModulesV2/Comparison.lean) and [the conclusion for every complement](formal/CommutingLifts/LieVerticesSixteenDirect.lean).
* For the module classification read the definitions of `Labels.Named`, `Green.Concludes`, `Green.Answer` and `Green.Once` at the beginning of the [reader output](evidence/Reader.log). They distinguish the smaller projective, the local projective, the Green correspondent and the original summand.
* For the tables see the [seven ties](formal/LieModulesV2/Markers.lean) and the [quotient by isomorphism](formal/DotLie39/GlobalClassCount.lean).
* For the Smith form inspect [the row product](formal/DotLie39/SmithFaithfulSixOriginalMatrix.lean) and [the final two integral isomorphisms](formal/DotLie39/SmithFaithfulSixComplete.lean).
* For the extension of the complement lemma see [discarded flags](formal/LieModulesV2/Discard.lean).

## Verification

The package uses Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The remaining packages are pinned by [lake-manifest.json](lake-manifest.json). Use the checked-in manifest. The shell examples assume a Unix-like environment and Python 3.11 or later. Work in the directory containing this README. All verification jobs are explicit.

```bash
bash verify.sh sources
```

This command checks the archive digests and inventories without invoking Lean. To build with elan and Lake, obtain the pinned dependencies and mathlib cache and build the three imports. The cache fetch can be omitted when the dependencies are built. The first build may take substantial time and memory. Use an existing build only with the same sources, toolchain and manifest.

```bash
export LEAN_NUM_THREADS=2
lake exe cache get
lake build CommutingLifts DotLie39 LieModulesV2
bash verify.sh reader
bash verify.sh audit
```

`reader` compares the definitions, types and axiom output in the focused 100-query reader. `audit` imports all three libraries once and repeats all 7,698 distinct named axiom queries, checking exact sets against the individual records. The accepted axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. For full printed types and axiom records in an individual group use `transcripts`. For a dependency inventory use `trace`. It follows project constants in types and proof terms, including constructor declarations of encountered inductives. Its output is a reachability diagnostic, with no claim of minimality.

```bash
bash verify.sh transcripts revision supplement lv-direct
bash verify.sh trace DotLie39.sixteen_exact_classes
bash verify.sh trace DotLie39.SmithFaithfulSix.original_row_smith_normal_form
```

To replay compiled declarations directly in Lean's checker, supply one or more group names or fully qualified leaf modules. Each batch contains at most three modules. The driver checks the exact set reported by the checker. Bare namespace arguments act as prefixes and can trigger much larger replays. They are excluded by the driver.

```bash
bash verify.sh replay LieModulesV2.Markers
bash verify.sh replay revision supplement
# Optional full replay of all 1,580 proof modules
bash verify.sh replay all
```

For an existing isolated source build with a complete `LEAN_PATH`, `python3 -B tools/reproduce.py reader` and the other tasks can be run directly under the same Lean toolchain. This skips Lake's environment setup. For example, running `lean -j2 -DwarningAsError=true checks/Reader.lean` in that environment prints the actual statements. No task needs a private service, repository or certificate search as a mathematical input.

## Reading the evidence

| Directory or prefix | Proof modules | Named axiom records |
|---|---:|---:|
| `formal/CommutingLifts/`, groups `lv-*` | 1,536 | 7,393 |
| `formal/DotLie39/`, group `supplement` | 41 | 284 |
| `formal/LieModulesV2/`, group `revision` | 3 | 21 |
| Total | 1,580 | 7,698 |

The three additional top-level imports contain no proofs. The [closure list](evidence/closure.list) partitions into the group lists `evidence/*-modules.list`. Each group has a corresponding `checks/*-axioms.lean`, statement and axiom transcript, and `evidence/replay-*.log` containing the names replayed. The [index](evidence/index.tsv) is a tab-separated human lookup table. The [linked subset](DECLARATIONS.md) covers the declarations cited in the guide. The counts refer to named queries, including definitions and supporting results.

The verification for this revision reused previously replayed objects for the unchanged 1,536 modules, matching each source, recursive import signature and object hash. All 44 additional proof modules were compiled with warnings as errors and individually covered by named kernel replays. The three aggregate imports, reader, joint audit and selected individual transcripts were checked in the combined environment. There was no second cold build of the old library. The record separates these checks from the option of rebuilding and replaying everything from source. Verification of formal declarations does not certify the comparison between the prose and their statements.

## Numerical experiments

No Lean build is needed for these commands. Tested with Python 3.12.3, NumPy 1.26.4, SciPy 1.17.1 and python-flint 0.9.0. The optional [package pins](tools/requirements.txt) reproduce those library versions. Keep Python assertions enabled.

```bash
python3 tools/lie_table_audit.py
bash verify.sh examples
bash verify.sh regenerate
```

The first command uses the standard library and the recorded ranks. `examples` recomputes the polytabloid ranks, checks the name tables and 178 signed block tests on the tabloid quotients, computes the coset Smith forms, compares all five word moves and their product, and reruns the Sylow and cohomology calculations. It compares the seven outputs with the corresponding `evidence/lie-*.log` files. `regenerate` searches for the finite-field witnesses in a temporary directory and checks the six generated Lean files byte for byte. The search is separate from the proof of their validity. The file `tools/lie_smith.py` exposes the same row matrix used for the Smith calculation so that `tools/lie_six_rows.py` can compare entries.

## Typesetting

Run the following inside `paper/` with pdfLaTeX and the usual LaTeX packages, including Latin Modern, microtype and hyperref. The timestamp settings reproduce the local build on the matching TeX distribution. Other TeX installations can produce a different PDF binary.

```bash
export SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -file-line-error -no-shell-escape paper.tex || exit 1
done
```
