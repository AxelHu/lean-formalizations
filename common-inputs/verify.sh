#!/usr/bin/env bash
# Run inside Ubuntu-24.04 with a matching Mathlib build.
set -euo pipefail
dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd "$dir"
repo=${MATH_RESEARCH:?Set MATH_RESEARCH to a dependency checkout with built Mathlib}
target=${1:-all}
case "$target" in
  all|CommonInput|reader) ;;
  *) echo "usage: bash verify.sh [all|CommonInput|reader]" >&2; exit 2 ;;
esac
mkdir -p .work/log .work/tmp
export TMPDIR="$dir/.work/tmp"

lean --version | grep 'version 4.29.0,'
[[ -d "$repo/.lake/packages/mathlib/.lake/build/lib/lean" ]]
export LEAN_NUM_THREADS=1
prefix=$(lean --print-prefix)
export LD_LIBRARY_PATH="$prefix/lib/lean:${LD_LIBRARY_PATH:-}"
if [[ "$target" == reader ]]; then
  lib="$dir/.work/lib"
else
  lib=$(mktemp -d "$dir/.work/rebuild-lean-XXXXXXXX")
fi
export LEAN_PATH="$prefix/lib/lean:$(printf '%s:' "$repo"/.lake/packages/*/.lake/build/lib/lean)$lib"

check_module() {
  nice -n 17 lean -j1 -t0 -DwarningAsError=true "$@"
}

check_package() {
  local root=$1
  local label=$2
  shift 2
  if [[ "$target" != all && "$target" != reader && "$target" != "$root" ]]; then
    return 0
  fi
  if [[ "$target" != reader ]]; then
    mkdir -p "$lib/$root"
    (
      cd "$dir/formal"
      mkdir -p "$lib/FlatIncidence"
      for dep in MaxBin BinEntropy FiniteReading; do
        echo "Rebuilding FlatIncidence.$dep"
        check_module -o "$lib/FlatIncidence/$dep.olean" "FlatIncidence/$dep.lean"
      done
      for module in "$@"; do
        echo "Checking $root.$module"
        check_module -o "$lib/$root/$module.olean" "$root/$module.lean"
      done
      check_module -o "$lib/$root.olean" "$root.lean"
    )
  fi
  for role in Statement Audit; do
    check_module "checks/$label$role.lean" > "$lib/$root-$role.log"
  done
  grep 'AXIOM_AUDIT_PASS' "$lib/$root-Audit.log"
  if [[ "$target" != reader ]]; then
    (
      cd "$lib"
      nice -n 17 leanchecker -v "$root" 2>&1 | tee "$root-replay.log"
      if [[ "${FULL_REPLAY:-0}" == 1 ]]; then
        nice -n 17 leanchecker --fresh -v "$root" 2>&1 | tee "$root-fresh.log"
      fi
    )
  fi
}
check_package CommonInput CommonInput Greedy CodeLength PrivateCover Orthogonal TerminalFrame LiftedClass Conservation Gap Stack Stabilize CoarseTails
echo "Verification complete. Local products at $lib"
