#!/usr/bin/env bash
# Preview a translation, or keep the development checker open for edits.
set -euo pipefail

usage() {
  cat <<'HELP'
Usage: scripts/dev-import.sh (preview|watch) [OPTIONS] FILE
       scripts/dev-import.sh --print-cache
  -O0, -O1, -O2            Input profile (default -O0)
  --dep FILE               Upstream proof and its directory (repeatable)
  -I DIR                   Additional source or proof directory
  --installed-proof-dir DIR
  -package-db DIR, -package PKG
  --baseline LOG           Compare with a matching --show-assumptions log
  --overlay TSV            Replace this profile in a baseline links table
Watch starts with a check. Send check, preview or quit on separate lines.
Development results cannot qualify a release.
HELP
  exit "$1"
}

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
mode=${1:-}
case "$mode" in
  preview|watch|--print-cache) shift ;;
  -h|--help) usage 0 ;;
  *) usage 2 >&2 ;;
esac
level=0
baseline=
overlays=()
libs=$root/../dependent-libraries
includes=(-I "${DHCORE_LIB:-$root/dhcore-lib/src}"
  -I "${DEPENDENT_BASE:-$libs/dependent-base/src}"
  -I "${DEPENDENT_MATH:-$libs/dependent-math/src}"
  -I "${DEPENDENT_CONTAINERS:-$libs/dependent-containers/src}"
  -I "${DEPENDENT_TRANSFORMERS:-$libs/dependent-transformers/src}"
  -I "${DEPENDENT_MTL:-$libs/dependent-mtl/src}" -I "$root/src")
# Keep development objects separate from release objects, including Main.
digest() {
  if command -v sha256sum >/dev/null; then sha256sum; else shasum -a 256; fi | cut -d' ' -f1
}
ghc=$(command -v "${DHCORE_GHC:-ghc}")
libdir=$("$ghc" --print-libdir)
revision=$("$ghc" --print-project-git-commit-id)
compiler=$(
  { printf '%s\0' "$root" "$ghc" "$libdir" "$revision" "${DHCORE_PACKAGE_DB:-}" "${includes[@]}"; cat "$ghc"; } | digest
)
cache=${DHCORE_BUILD_DIR:-$root/_build}/dev-import/$compiler
if [[ $mode == --print-cache ]]; then
  (( $# == 0 )) || usage 2 >&2
  echo "$cache"
  exit 0
fi

args=("${includes[@]}")
while (( $# > 1 )); do
  case "$1" in
    -O[012]) level=${1#-O}; shift; continue ;;
    --dep) args+=("$1" "$2" -I "$(dirname -- "$2")") ;;
    -I|--installed-proof-dir|-package-db|-package) args+=("$1" "$2") ;;
    --baseline) baseline=$2 ;;
    --overlay) overlays+=("$2") ;;
    *) usage 2 >&2 ;;
  esac
  shift 2
done
[[ $# == 1 && -f $1 && $1 != -* ]] || usage 2 >&2
[[ -n $baseline || ${#overlays[@]} == 0 ]] || usage 2 >&2
for path in ${baseline:+"$baseline"} "${overlays[@]}"; do
  [[ -s $path ]] || { echo "Missing comparison input: $path" >&2; exit 2; }
done

target=$(printf '%s\0' "$PWD" "$1" "${args[@]}" | digest)
native=$cache/input-O$level/$target
tool=$cache/dhcore-dev-import
mkdir -p "$native" "$cache/O2"
DHCORE_BUILD_DIR="$cache" "$root/scripts/ghc.sh" O2 --make -O2 -v0 -rtsopts \
  -package ghc -package array -package binary -package bytestring -package containers \
  -package directory -package filepath -i"$root/importer" "$root/importer/DepDev.hs" -o "$tool" >&2

# Read a complete frame before invoking awk. Some awk versions buffer pipes.
report() {
  local line rc=0
  local rows=()
  while IFS= read -r line; do
    case "$line" in
      DEV$'\t'*) rows+=("$line") ;;
      SUMMARY$'\t'*)
        printf '%s\n' "${rows[@]}" "$line" |
          awk -v profile="-O$level" -f "$root/scripts/dev-import.awk" - ${baseline:+"$baseline"} "${overlays[@]}" || rc=2
        rows=() ;;
      ERROR*|READY*) rows=() ;;
    esac
    printf '%s\n' "$line"
  done
  return "$rc"
}
"$tool" "$mode" "${args[@]}" "$libdir" "$native" "$level" "$1" | report
