# Collinear tensors

One shared companion for PathPrices, PathProfiles, AdelicFlags and PairingPrices. See [Lean instructions and scope](Lean/README.md) and the [theorem correspondence](定理与原始前提对照.md). The initial increment argument in PathProfiles is formalized for the standard source anchor. The case of arbitrary fixed real source weights uses the paper proof.

Finite checks use Python 3.12 and NumPy 1.26.4. Run at the package root.

```sh
set -e
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
(
  cd checks
  for name in cyclic digits ternary adelic ballot
  do
    python3 -B "check_$name.py"
  done
  for e in 4 5 6 7 8
  do
    python3 -B check_quarter.py "$e"
    python3 -B check_quarter.py "$e" --linear
  done
)
```
