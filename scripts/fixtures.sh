#!/usr/bin/env bash
# Cloudflare-only recovery for missing EEST fixtures.
set -euo pipefail
[[ $(uname -s) == Linux && -d /work && -n ${DEPS_URL:-} ]] || {
  echo 'Run via scripts/cf_run.sh inside Cloudflare.' >&2
  exit 1
}

unset DEPS_URL EEST_URL GUIL_URL W45_URL
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
download() {
  curl -fsSL --retry 3 "$1" -o "$2"
  echo "$3  $2" | sha256sum -c -
}

case ${1:-} in
  eest)
    # Match evmts/guillotine scripts/fetch-eest-fixtures.sh and its state-test baseline.
    download https://github.com/ethereum/execution-specs/releases/download/tests@v21.0.3/fixtures.tar.gz \
      fixtures.tar.gz 46bd48fb71a23da084218fe856fe442ab0c8d00c85c1c1aead0d2a965804fd24
    mkdir -p /tmp/eest
    tar -xzf fixtures.tar.gz -C /tmp/eest --no-anchored 'fixtures/state_tests'
    count=$(find /tmp/eest/fixtures/state_tests -type f -name '*.json' | wc -l)
    echo "EEST state-test files: $count"
    [[ $count == 10693 ]]
    ;;
  *) echo 'Expected eest.' >&2; exit 2 ;;
esac
