#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$(pwd -P)
lean_bin=$(realpath "$(command -v lean)")
lean_prefix=$(dirname "$(dirname "$lean_bin")")
test -x "$lean_prefix/bin/lake"
test -x "$lean_prefix/bin/nanoda_bin"
test -d .lake/packages/mathlib/.lake/build
# Lake's sandbox filters environment variables. Set affinity at the
# container boundary so that builds within Bubblewrap inherit the limit.
cpus=$(python3 -c 'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0))[:4])))')
image=${CBETAE_COMPARATOR_IMAGE:-cbetae-comparator-linux:local}
docker run --rm --network none --user "$(id -u):$(id -g)" --cpuset-cpus "$cpus" \
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined \
  --security-opt systempaths=unconfined \
  --mount "type=bind,source=$repo,target=/project,readonly" \
  --mount "type=bind,source=$repo/.lake,target=/project/.lake" \
  --mount "type=bind,source=$lean_prefix,target=/lean,readonly" \
  --workdir /project "$image" env PATH=/lean/bin:/usr/bin:/bin \
  bash scripts/verify-comparator.sh
