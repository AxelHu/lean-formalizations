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

parts=(Windows CommonBox WindowBound ExtraLeaves Surplus Screen FifthLetter WindowPairs ForbiddenLadder ResetGroups PairPacking FiveLists PaneChart PaneRows PaneRead PaneStock PanePacket PaneAssemble PaneAcquire PaneExtract PaneClock PaneRenumber PaneGuard PanePaid PaneSound PanePeak PaneDuo PaneTriple PaneInterior PaneDye PaneTint PaneBands PaneReady PaneStair PaneMerge PaneProfile PaneEdge PaneGreedy PaneDeck PaneSingle PaneCapacity PaneDistinct PaneFill PaneThreshold PaneRepaint PaneAmplify PaneGuardWord PaneGrid PaneAddress PaneLabels PaneLocal PaneOrder PaneEvents PaneRound PaneCode PaneDouble PaneSizes PaneCost PaneSupply PaneIterate PaneLinear PaneMinimum PaneComparison PaneLineage PaneHistory PaneResidues PaneUniversal)
for part in "${parts[@]}"; do
    echo "building PrefixChoice.$part"
    strict_lean -o "$out/PrefixChoice/$part.olean" "PrefixChoice/$part.lean"
done
strict_lean -o "$out/WindowTables.olean" WindowTables.lean
strict_lean WindowTablesStatement.lean
strict_lean WindowTablesAudit.lean
leanchecker -v WindowTables
leanchecker --fresh -v WindowTables
echo "Verification complete."
