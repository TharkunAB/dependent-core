#!/usr/bin/env bash
# Build the optional Tasty/QuickCheck suite with the same compiler and shared
# kernel objects as scripts/check.sh. Extra arguments go to Tasty.
# Usage: scripts/check-properties.sh [O0|O2] [Tasty options...]
# Set DHCORE_PROPERTY_PACKAGE_DB if the test libraries are in a separate package database.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$root/_build}
level=${1:-O2}
if [[ $# -gt 0 ]]; then
    shift
fi
case "$level" in
    O0) opts=(-O0 -dynamic-too) ;;
    O2) opts=(-O2) ;;
    *) echo "usage: scripts/check-properties.sh [O0|O2] [Tasty options...]" >&2; exit 2 ;;
esac
out="$build_dir/comb-properties-$level"
mkdir -p "$out"
common=(-v0 -package array -package binary -package bytestring -package containers -i"$root/importer")
test_packages=(-package tasty -package tasty-quickcheck)
if [[ -n ${DHCORE_PROPERTY_PACKAGE_DB:-} ]]; then
    test_packages+=(-package-db "$DHCORE_PROPERTY_PACKAGE_DB")
fi
"$root/scripts/ghc.sh" "$level" --make "${opts[@]}" "${common[@]}" \
    "$root/importer/DepComb.hs" -o "$out/dhcore-comb"
"$root/scripts/ghc.sh" "$level" --make "${opts[@]}" "${common[@]}" \
    "${test_packages[@]}" -package process -rtsopts -main-is TestCombProperties \
    "$root/importer/TestCombProperties.hs" -o "$out/comb-properties"
timeout 30 "$out/comb-properties" "$@" +RTS -M1G -RTS
