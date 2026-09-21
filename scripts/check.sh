#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
python3 scripts/sync-challenge.py --check
lake env lean scripts/AxiomAudit.lean | tee .lake/axiom-audit.log
python3 scripts/check-proof-source.py
lake env lean scripts/DependencyAudit.lean
