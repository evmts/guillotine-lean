# Sourced inside cf_run.sh. Only the cold native bundle path needs build-essential.
has_tool() {
  command -v "$1" >/dev/null 2>&1
}

has_tools() {
  local tool
  for tool in "$@"; do has_tool "$tool" || return 1; done
}

runtime_ready() {
  has_tools zstd clang ld.lld python3 curl tar gzip sha256sum || return 1
  local package
  for package in libgmp-dev libssl-dev ca-certificates; do
    [[ $(dpkg-query -W -f='${Status}' "$package" 2>/dev/null) == "install ok installed" ]] || return 1
  done
}

install_prerequisites() {
  apt-get update -qq
  apt-get install -y -qq "$@" >/dev/null
}

ensure_runtime() {
  if ! runtime_ready; then
    install_prerequisites zstd clang lld python3 curl ca-certificates tar gzip coreutils libgmp-dev libssl-dev
    runtime_ready || { echo "Missing container prerequisites" >&2; return 1; }
  fi
}

ensure_native_build() {
  if ! has_tools make cc c++ g++ ar; then
    install_prerequisites build-essential binutils
    has_tools make cc c++ g++ ar || { echo "Incomplete native toolchain" >&2; return 1; }
  fi
}
