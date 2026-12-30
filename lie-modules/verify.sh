#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
lake build CommutingLifts
tmp="$(mktemp -d)"
trap 'rm -r -- "$tmp"' EXIT
for f in checks/*-axioms.lean; do
    log="$(basename "$f" .lean).log"
    lake env lean "$f" > "$tmp/$log"
    cmp "$tmp/$log" "evidence/$log"
done
for f in evidence/*-modules.list; do
    test -s "$f"
    xargs -r -n3 lake env leanchecker -v < "$f" > "$tmp/replay.log" 2>&1
    diff -u <(sort "$f") <(sed "s/^replaying //" "$tmp/replay.log" | sort)
done
