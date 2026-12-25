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

ARTIFACT_ARGS=()
if [[ -n "${ARTIFACT:-}" ]]; then ARTIFACT_ARGS=(--artifact "$ARTIFACT" --output "${ARTIFACT_OUT:-/tmp/guillotine-lean-artifact.tgz}"); fi
BASE_URL=$("$CFBOX" sign --hours 24 cache/guillotine-lean-bench-baseline.zst)
CPP_URL=$("$CFBOX" sign --hours 24 cache/guillotine-lean-cpp-leader.zst)

exec "$CFBOX" run --cpu 4 --r2 ${ARTIFACT_ARGS[@]+"${ARTIFACT_ARGS[@]}"} \
  --env "BASE_URL=$BASE_URL" \
  --env "CPP_URL=$CPP_URL" \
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
cd /work
cached() {
  local code
  code=$(curl --retry 2 -sS -o /dev/null -w "%{http_code}" -r 0-0 "$1") || exit 1
  case "$code" in
    200|206) return 0 ;;
    404) return 1 ;;
    *) echo "R2 bundle check failed (HTTP $code)" >&2; exit 1 ;;
  esac
}
unpack() {
  curl --retry 2 -fsS "$1" -o "$2/package.tzst"
  tar --zstd -xf "$2/package.tzst" -C "$2"
  rm "$2/package.tzst"
}

PIDS=()
(
  if cached "$LEAN_URL"; then
    unpack "$LEAN_URL" /
  else
    # Pin the release archive, and stop if the project changes its toolchain.
    grep -qxF "leanprover/lean4:v4.35.0" lean-toolchain
    curl -fLsS --retry 3 https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst -o /tmp/lean.tar.zst
    echo "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d  /tmp/lean.tar.zst" | sha256sum -c -
    mkdir -p /opt/lean
    tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean
    rm /tmp/lean.tar.zst
  fi
) &
PIDS+=($!)
(if cached "$DEPS_URL"; then unpack "$DEPS_URL" /opt; else ./scripts/deps.sh; fi) &
PIDS+=($!)
if [[ "$NEED_EEST" == "1" ]]; then
  (if cached "$EEST_URL"; then unpack "$EEST_URL" /tmp/eest; else ./scripts/fixtures.sh eest; fi) &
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
export PATH="/opt/elan/bin:$PATH:/opt/lean/bin"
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
  ./scripts/check_proofs.sh
  .lake/build/bin/guillotine-lean-test
  .lake/build/bin/precompile-tests
  if [[ "$NEED_EEST" == "1" ]]; then
    for tier in adaptive 0 1 reference; do
      .lake/build/bin/guillotine-lean-eest --dir "$EEST_DIR" --tier "$tier"
    done
  fi
  if [[ "$NEED_BENCH" == "1" ]]; then
    leader=()
    if curl -fsS "$CPP_URL" 2>/dev/null | zstd -dcq > /tmp/guillotine-cpp-bench 2>/dev/null && [[ -s /tmp/guillotine-cpp-bench ]]; then
      chmod +x /tmp/guillotine-cpp-bench
      leader=(--leader /tmp/guillotine-cpp-bench)
    else
      echo "C++ fleet leader binary is not cached; skipping the cross-engine trace comparison" >&2
    fi
    python3 scripts/parity_trace.py ${leader[@]+"${leader[@]}"}
    python3 scripts/parity.py --warmup 1 --samples 3
  fi
fi
'
