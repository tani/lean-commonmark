#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")/.."
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c test/spec.sha256
else
    shasum -a 256 -c test/spec.sha256
fi
# Keep the large inline proof separate from the other proof and C jobs
# on small build hosts. Lake reuses it in the complete build below.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build CM.SpanProof
lake build CM.Transducer.DSL.Export
lake build
python3 scripts/check_native.py
python3 scripts/check_variant.py
.lake/build/bin/spec
lake env lean --run test/Regression.lean
lake env lean --run test/ExtChecks.lean
lake env lean --run test/ExtLexical.lean
lake env lean --run test/WholeControl.lean
lake env lean --run test/WholeDeferred.lean
lake env lean --run test/Whole.lean
python3 scripts/whole_cli.py
lake env lean --run test/Surface.lean
lake env lean --run test/Conjunctive.lean
lake env lean --run test/SurfacePositions.lean
python3 scripts/surface_cli.py
lake env lean --run test/SyncRole.lean
lake env lean --run test/SyncIG.lean
lake env lean --run test/Sync.lean
lake env lean --run test/Choices.lean
lake env lean --run test/Meet.lean
lake env lean --run test/Transducer.lean
lake env lean test/DSL.lean
python3 scripts/sync_cli.py
python3 scripts/audit.py
lake build indexed_checks
python3 scripts/indexed_checks.py --exe .lake/build/bin/indexed_checks
lake env lean --run test/SpanCheck.lean
python3 scripts/spec_details.py >/dev/null
