#!/usr/bin/env bash
# Adapted from lean-BANANA. No root-project build cache.
set -euo pipefail
cd "$(dirname "$0")/.."
head=$(git rev-parse HEAD)
logdir=".lake/axiomatized-milliken-audit/$head"
mkdir -p "$logdir"
{
  echo "$head"
  lake env lean --version
  sha256sum lean-toolchain lakefile.toml lake-manifest.json
  git diff --exit-code HEAD --
  python3 scripts/check_source.py
  build_rc=0
  lake build AxiomatizedMilliken 2>&1 | tee "$logdir/build.log" || build_rc=$?
  python3 scripts/track_status.py --build-log "$logdir/build.log" --out "$logdir"
  if test "$build_rc" -ne 0; then
    echo "Build failed at $head; see the partial per-track report"
    exit "$build_rc"
  fi
  lake env lean scripts/CheckAxioms.lean | tee "$logdir/axioms.log"
  python3 scripts/check_axiom_report.py scripts/CheckAxioms.lean "$logdir/axioms.log"
  lake env leanchecker --fresh --verbose AxiomatizedMilliken
  git diff --exit-code HEAD --
  test "$(git rev-parse HEAD)" = "$head"
  echo "VERIFICATION PASSED: $head"
} 2>&1 | tee "$logdir/verification.log"
