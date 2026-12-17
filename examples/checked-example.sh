# Source this file from an example driver. Keep each run in a fresh directory.
: "${DHCORE_SEED:?set DHCORE_SEED to a full check build directory}"
: "${GHC:?set GHC to its compiler}"
: "${GPU_PACKAGE_DB:?set GPU_PACKAGE_DB to the dependent-libraries package database}"
mkdir -p "${1:?pass an output directory}"
out=$(mktemp -d "$(realpath "$1")/replay.XXXXXXXX")
echo "Output $out"
libdir=$("$GHC" --print-libdir)
"$GHC" --print-project-git-commit-id
db=()
if [[ -n ${GPU_STORE_DB:-} ]]; then db+=(-package-db "$GPU_STORE_DB"); fi
db+=(-package-db "$GPU_PACKAGE_DB")
packages=(-package-env - -no-user-package-db "${db[@]}" -hide-all-packages -package base -package dependent-base)
host=("${packages[@]}" -package dependent-gpu -package ghc-internal -package ghc-experimental
      -package array -package binary -package bytestring -package containers -package directory -package filepath -package primitive)
mkdir "$out/host"
find "$DHCORE_SEED/O2" -type f -name '*.o' ! -name Main.o -print0 | xargs -0 ar crsT "$out/core.a"

# Build a host observer against the same kernel interfaces used by the tools.
host_compile() {
    local source=$1 name=$2
    "$GHC" -c "${host[@]}" -O1 -XGHC2024 -dcore-lint -dstg-lint -Wall -Werror \
        -i -i"$out/host" -i"$DHCORE_SEED/O2" "$source" -ohi "$out/host/$name.hi" -o "$out/host/$name.o"
}

host_link() {
    local name=$1
    shift
    "$GHC" "${host[@]}" -threaded -rtsopts "$out/host/$name.o" "$@" "$out/core.a" -o "$out/$name"
}

# Recheck the reachable bundle. Require a closed, verified entry and reject
# changed bindings before emitting the MicroHs combinators.
lower() {
    local dir=$1 source=$2 entry=$3
    shift 3
    mkdir -p "$dir/api"
    "$DHCORE_SEED/dhcore-export" "$@" "$libdir" "$dir/api" 0 "$source" "$dir/source.ohs" > "$dir/export.log"
    "$DHCORE_SEED/dhcore-check" --show-assumptions --bundle "$dir/reachable.ohs" \
        --entry "$entry" "$dir/source.ohs" plain +RTS -M2G -RTS > "$dir/bundle.log"
    "$DHCORE_SEED/dhcore-check" --inspect "$dir/reachable.ohs" > "$dir/inspect.log"
    grep -Fq 'checked=True)' "$dir/inspect.log"
    grep -Eq '(^|[ ,])0 global imports$' "$dir/inspect.log"
    grep -Eq '[ ,]0 assumed, 0 skipped$' "$dir/inspect.log"
    if grep -q '^imports:' "$dir/inspect.log"; then return 1; fi
    "$DHCORE_SEED/dhcore-check" --show-assumptions "$dir/reachable.ohs" both +RTS -M2G -RTS > "$dir/check.log"
    grep -Fq "OK   $entry ::" "$dir/check.log"
    grep -Eq '^[1-9][0-9]* checked, 0 failed, 0 outside the subset$' "$dir/check.log"
    grep -Eq '^[1-9][0-9]* changed bindings rejected, 0 accepted,' "$dir/check.log"
    if grep -Fq '[assumes:' "$dir/check.log"; then return 1; fi
    "$DHCORE_SEED/dhcore-comb" --verified --entry "$entry" --format comb \
        -o "$dir/checked.comb" "$dir/reachable.ohs" +RTS -M2G -RTS
    sha256sum "$dir/"{reachable.ohs,checked.comb}
}
