#!/usr/bin/env bash
# Run Lean 4 build, proofs, unit tests, EEST, or benchmarks inside a 4-vCPU Cloudflare Container (cfbox).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CFBOX="$HOME/.vibe-orch/bin/cfbox"

NEED_EEST="${NEED_EEST:-0}"
NEED_BENCH="${NEED_BENCH:-0}"
USE_BUILD_CACHE="${USE_BUILD_CACHE:-0}"
CMD="$*"

LEAN_URL=$("$CFBOX" sign --hours 24 cache/guillotine-lean-toolchain.tzst)
DEPS_URL=$("$CFBOX" sign --hours 24 cache/guillotine-cc-deps.tzst)
EEST_URL=$("$CFBOX" sign --hours 24 cache/guillotine-eest-v21.0.3.tzst)
GUIL_URL=$("$CFBOX" sign --hours 24 cache/evm2-turbo-guillotine-bins.tzst)
W45_URL=$("$CFBOX" sign --hours 24 cache/evm2-turbo-workloads-45.tzst)
BUILD_URL=$("$CFBOX" sign --hours 24 cache/guillotine-lean-build.tzst)

exec "$CFBOX" run --cpu 4 --r2 \
  --env "LEAN_URL=$LEAN_URL" \
  --env "DEPS_URL=$DEPS_URL" \
  --env "EEST_URL=$EEST_URL" \
  --env "GUIL_URL=$GUIL_URL" \
  --env "W45_URL=$W45_URL" \
  --env "BUILD_URL=$BUILD_URL" \
  --env "NEED_EEST=$NEED_EEST" \
  --env "NEED_BENCH=$NEED_BENCH" \
  --env "USE_BUILD_CACHE=$USE_BUILD_CACHE" \
  --env "CMD=$CMD" \
  "$REPO_ROOT" -- bash -euo pipefail -c '
export DEBIAN_FRONTEND=noninteractive
if ! command -v zstd >/dev/null 2>&1 || ! command -v clang >/dev/null 2>&1 || ! dpkg -s libgmp-dev libssl-dev >/dev/null 2>&1; then
  apt-get update -qq && apt-get install -y -qq zstd clang lld libgmp-dev libssl-dev python3 > /dev/null
fi
mkdir -p /opt /tmp/bins /tmp/workloads /tmp/eest
PIDS=()
curl -fsS "$LEAN_URL" | zstd -dcq | tar -xf - -C / &
PIDS+=($!)
curl -fsS "$DEPS_URL" | zstd -dcq | tar -xf - -C /opt &
PIDS+=($!)
if [[ "$NEED_EEST" == "1" ]]; then
  curl -fsS "$EEST_URL" | zstd -dcq | tar -xf - -C /tmp/eest &
  PIDS+=($!)
fi
if [[ "$NEED_BENCH" == "1" ]]; then
  curl -fsS "$GUIL_URL" | zstd -dcq | tar -xf - -C /tmp/bins &
  PIDS+=($!)
  curl -fsS "$W45_URL" | zstd -dcq | tar -xf - -C /tmp &
  PIDS+=($!)
fi
if [[ "$USE_BUILD_CACHE" == "1" ]]; then
  (curl -fsS "$BUILD_URL" 2>/dev/null | zstd -dcq | tar -xf - -C /work || true) &
  PIDS+=($!)
fi
for p in "${PIDS[@]}"; do wait "$p"; done

export ELAN_HOME=/opt/elan
export PATH="/opt/elan/bin:$PATH"
export EVM_DEPS=/opt/evm-deps
export EEST_DIR=/tmp/eest/fixtures/state_tests
cd /work
if [[ -n "$CMD" ]]; then
  eval "$CMD"
else
  lean --version
  targets=(Guillotine guillotine-lean-test precompile-tests)
  if [[ "$NEED_EEST" == "1" ]]; then targets+=(guillotine-lean-eest); fi
  if [[ "$NEED_BENCH" == "1" ]]; then targets+=(guillotine-lean-bench); fi
  lake build "${targets[@]}"
  .lake/build/bin/guillotine-lean-test
  .lake/build/bin/precompile-tests
  if [[ "$NEED_EEST" == "1" ]]; then
    for tier in adaptive 0 1; do
      .lake/build/bin/guillotine-lean-eest --dir "$EEST_DIR" --tier "$tier"
    done
  fi
  if [[ "$NEED_BENCH" == "1" ]]; then
    python3 scripts/parity_trace.py
    python3 scripts/parity.py --samples 1
  fi
fi
'
