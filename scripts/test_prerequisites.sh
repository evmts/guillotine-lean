#!/usr/bin/env bash
# Exercise the production checks with an in-memory tool inventory.
set -euo pipefail
source ./scripts/prerequisites.sh
dpkg-query() { echo "install ok installed"; }
has_tool() { [[ $1 != "$missing" ]]; }
install_prerequisites() { installed="$*"; missing=""; }

installed=""
missing=make
ensure_runtime
[[ -z $installed ]]  # Cached native dependencies need no make.
ensure_native_build
[[ " $installed " == *" build-essential "* ]]
for missing in cc c++ g++ ar; do
  installed=""
  ensure_native_build
  [[ " $installed " == *" build-essential "* ]]
done
missing=python3
installed=""
ensure_runtime
[[ " $installed " == *" python3 "* ]]
installed=""
ensure_runtime
ensure_native_build
[[ -z $installed ]]
