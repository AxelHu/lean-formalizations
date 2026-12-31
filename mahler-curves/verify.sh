#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check --quiet SHA256SUMS
python3 check.py | diff -u evidence/certificate.log -
echo "Checksums and exact integer certificate passed."
case "${1:-all}" in
  sources) exit 0 ;;
  all) lake build MahlerCurves WordComponents ;;
  audit) ;;
  *) echo "Usage: bash verify.sh [sources|all|audit]" >&2; exit 2 ;;
esac
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_NUM_THREADS=1
lean --version | grep 'version 4.29.0,'
mkdir -p .lake/audit
for lib in MahlerCurves WordComponents; do
    for task in Statement Audit; do
        log=".lake/audit/$lib-$task.log"
        if ! lean -j1 -t0 -DwarningAsError=true "checks/$lib$task.lean" > "$log"; then
            tail -n 60 "$log" >&2
            exit 1
        fi
    done
    grep '^AXIOM_AUDIT_PASS' ".lake/audit/$lib-Audit.log"
    leanchecker -v "$lib" 2>&1 | tee ".lake/audit/$lib-replay.log"
    leanchecker --fresh -v "$lib" 2>&1 | tee ".lake/audit/$lib-fresh.log"
done
