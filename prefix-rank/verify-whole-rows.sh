#!/usr/bin/env bash
# Run from anywhere in the saved project. A sibling project with the
# matching mathlib checkout may supply the prebuilt external imports.
set -euo pipefail
cd "$(dirname "$0")/Lean"
project=$(cd "${MATHLIB_PROJECT:-.}" && pwd)
rev=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
lean --version
lean --version | grep -q 'version 4.37.1,'
ml="$project/.lake/packages/mathlib"
test "$(git -C "$ml" rev-parse HEAD)" = "$rev"
echo "mathlib $rev"
test -s "$ml/.lake/build/lib/lean/Mathlib.olean" || test -d "$ml/.lake/build/lib/lean/Mathlib"

export LEAN_NUM_THREADS=1
sys=$(lean --print-prefix)
export LD_LIBRARY_PATH="$sys/lib/lean:${LD_LIBRARY_PATH:-}"
out=$(mktemp -d)
mkdir "$out/CantorModuli" "$out/PrefixChoice"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$sys/lib/lean:$(printf '%s:' "$project"/.lake/packages/*/.lake/build/lib/lean)$out"

strict_lean() {
    lean -j1 -t0 -DwarningAsError=true "$@"
}

mkdir "$out/RowWindows"
echo "building RowWindows.Hyperplane"
strict_lean -o "$out/RowWindows/Hyperplane.olean" RowWindows/Hyperplane.lean
parts=(Weighted Forest Price Slots Arbitrary Pivots Rank Bill Pruned Restriction)
for part in "${parts[@]}"; do
    echo "building CantorModuli.$part"
    strict_lean -o "$out/CantorModuli/$part.olean" "CantorModuli/$part.lean"
done
parts=(Packing Reserve Pay Lower Cover Two Exact)
for part in "${parts[@]}"; do
    echo "building PrefixChoice.$part"
    strict_lean -o "$out/PrefixChoice/$part.olean" "PrefixChoice/$part.lean"
done
strict_lean -o "$out/WholeRows.olean" WholeRows.lean
strict_lean WholeRowsStatement.lean
strict_lean WholeRowsAudit.lean
leanchecker -v WholeRows
leanchecker --fresh -v WholeRows
echo "Verification complete."
