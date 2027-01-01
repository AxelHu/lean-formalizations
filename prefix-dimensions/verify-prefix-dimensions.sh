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
mkdir "$out/RowWindows"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$sys/lib/lean:$(printf '%s:' "$project"/.lake/packages/*/.lake/build/lib/lean)$out"

strict_lean() {
    lean -j1 -t0 -DwarningAsError=true "$@"
}

parts=(Tree Sparsity Reset Padding CutFlow Wire Decode Bands Shift Hyperplane LinearTest Rounding Allocation Harmonic Critical Failure Register)
for part in "${parts[@]}"; do
    echo "building RowWindows.$part"
    strict_lean -o "$out/RowWindows/$part.olean" "RowWindows/$part.lean"
done
strict_lean -o "$out/RowWindows.olean" RowWindows.lean
strict_lean RowStatement.lean
strict_lean RowAudit.lean
leanchecker -v RowWindows
leanchecker --fresh -v RowWindows
echo 'Verification complete.'
