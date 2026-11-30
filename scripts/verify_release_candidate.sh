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
  # Keep the original 43 core obligations and their evidence independent
  # of the additional application checks. Use the same build and exact
  # revision, but separate partial axiom reports.
  core_audit_rc=0
  application_audit_rc=0
  aged_audit_rc=0
  python3 scripts/track_status.py --build-log "$logdir/build.log" --out "$logdir" || core_audit_rc=$?
  python3 scripts/track_status.py --ledger docs/application-tracks.json \
    --build-log "$logdir/build.log" --out "$logdir/applications" || application_audit_rc=$?
  python3 scripts/track_status.py --ledger docs/aged-tracks.json \
    --build-log "$logdir/build.log" --out "$logdir/aged" || aged_audit_rc=$?
  if test "$core_audit_rc" -ne 0 || test "$application_audit_rc" -ne 0 || test "$aged_audit_rc" -ne 0; then
    echo "Partial audit failed at $head; see separate track reports"
    exit 1
  fi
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
