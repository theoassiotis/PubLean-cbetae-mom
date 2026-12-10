#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
[[ $(lean --version) == *"commit c9afcddf514a6772bd4d649f7cfc04eff0b9f15e,"* ]]
bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc /usr/bin/true
timeout "${COMPARATOR_TIMEOUT:-30m}" lake comparator --config comparators/comparator-nanoda.json
bash scripts/verify.sh
