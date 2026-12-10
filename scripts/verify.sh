#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
mkdir -p .lake/verification
lake build
lake env lean verification/Check.lean > .lake/verification/statements-axioms.log 2>&1
python3 verification/check.py --axiom-log .lake/verification/statements-axioms.log
