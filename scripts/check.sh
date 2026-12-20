#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")/.."
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c test/spec.sha256
else
    shasum -a 256 -c test/spec.sha256
fi
lake build
.lake/build/bin/spec
lake env lean --run test/Regression.lean
lake env lean test/Audit.lean
lake build indexed_checks
python3 scripts/indexed_checks.py --exe .lake/build/bin/indexed_checks
lake env lean --run test/SpanCheck.lean
python3 scripts/spec_details.py >/dev/null
