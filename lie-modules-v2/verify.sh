#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
if [ "$#" -eq 0 ]; then
    set -- sources
fi
case "$1" in
    reader|audit|replay|trace|transcripts)
        exec lake env python3 tools/reproduce.py "$@" ;;
    *)
        exec python3 tools/reproduce.py "$@" ;;
esac
