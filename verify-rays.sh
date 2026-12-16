#!/bin/sh
# Run from an extracted copy with the pinned Lean distribution on PATH.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
sh verify-strong.sh
for m in CompactRays RaySemantics RayPrefix RayReceiver RayGraft RaySupply RayRepair RayExtension RayRepresentation RayCompleteness RayChecks; do
  lake env lean --trust=0 "Ockhamist/$m.lean"
  printf 'Re-elaborated at trust 0: %s\n' "$m"
done
lake env lean --trust=0 tools/DependencyAudit.lean > .lake/ray-declarations.tsv
python3 tools/compare-rays.py
python3 tools/isolate-rays.py
