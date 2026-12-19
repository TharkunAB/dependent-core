#!/usr/bin/env bash
# Check real modules from dependent-libraries and this repository with the
# dependent Core importer, in plain+mutate ("both") and omit modes. Runs
# independent modules in parallel against disjoint per-job output directories
# backed by a locked interface cache. Both DHCore.Dep.Context profiles share
# one worker slot. At most one other importer runs alongside Roles.
# These checks count typing and mutation results, so skip evaluation of closed values.
# Keep issued installed term proofs in the private job directory.
#
# Usage: scripts/import-selfhost.sh [O2-IMPORTER]
#
# Environment:
#   DHCORE_GHC              Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DHCORE_BUILD_DIR        Build output root (default: _build in the checkout).
#   DHCORE_SELFHOST_JOBS    Total concurrent self-host workers (default: 4).
#                           Both Context profiles share one worker slot.
#   DEPENDENT_BASE          Path to dependent-base/src (default: sibling checkout).
#   DEPENDENT_MATH          Path to dependent-math/src (default: sibling checkout).
#   DHCORE_LIB              Path to dhcore-lib/src (default: in this checkout).
#   DEPENDENT_CONTAINERS    Path to dependent-containers/src (default: sibling checkout).
#   DEPENDENT_TRANSFORMERS  Path to dependent-transformers/src (default: sibling checkout).
#   DEPENDENT_MTL           Path to dependent-mtl/src (default: sibling checkout).
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
SELFHOST_JOBS=${DHCORE_SELFHOST_JOBS:-4}
DEPENDENT_BASE=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
DEPENDENT_MATH=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
DHCORE_LIB=${DHCORE_LIB:-$ROOT/dhcore-lib/src}
DEPENDENT_CONTAINERS=${DEPENDENT_CONTAINERS:-$ROOT/../dependent-libraries/dependent-containers/src}
DEPENDENT_TRANSFORMERS=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
DEPENDENT_MTL=${DEPENDENT_MTL:-$ROOT/../dependent-libraries/dependent-mtl/src}

if ! [[ "$SELFHOST_JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "FAIL import-selfhost: DHCORE_SELFHOST_JOBS must be a positive integer (got: $SELFHOST_JOBS)" >&2
  exit 1
fi

# Use the O2 importer from the full gate when it supplies one. A standalone
# run builds its own importer independently of the input optimization level.
selfhost_importer=${1-$build_dir/dhcore-selfhost}
if [[ $# -eq 0 ]]; then
  "$ROOT/scripts/ghc.sh" O2 --make -O2 -rtsopts -v0 \
    -package ghc -package array -package binary -package bytestring -package containers -package directory \
    -i"$ROOT/importer" "$ROOT/importer/DepMain.hs" -o "$selfhost_importer"
elif [[ $# -ne 1 || ! -x "$selfhost_importer" ]]; then
  echo "FAIL import-selfhost: expected one executable O2 importer" >&2
  exit 1
fi
libdir=$("$GHC" --print-libdir)
mkdir -p "$build_dir/import-selfhost/O0" "$build_dir/import-selfhost/O1" \
  "$build_dir/import-selfhost/.tmp-O0" "$build_dir/import-selfhost/.tmp-O1" "$build_dir/import-selfhost/logs"

# Capture the cache state before any worker publishes its outputs.
typing_cached=0
if [[ -f "$build_dir/import-selfhost/O0/DHCore/Dep/Typing.hi" ]]; then
  typing_cached=1
fi

WORK=$(mktemp -d)
mkdir -p "$WORK/logs" "$WORK/stats" "$WORK/failed"
trap 'rm -rf -- "$WORK"' EXIT

cp_opts=(-a)
if cp --help 2>/dev/null | grep -q -- '--reflink'; then
  cp_opts+=(--reflink=auto)
fi

# Seed a private per-job output directory from the shared opt-level cache.
seed_job_cache() {
  local opt=$1 jdir=$2
  local cache_dir="$build_dir/import-selfhost/O$opt"
  local lock_file="$build_dir/import-selfhost/.lock-O$opt"
  mkdir -p "$jdir"
  if command -v flock >/dev/null 2>&1; then
    (
      flock -s 9
      cp "${cp_opts[@]}" "$cache_dir/." "$jdir/"
    ) 9>"$lock_file"
  else
    cp "${cp_opts[@]}" "$cache_dir/." "$jdir/"
  fi
}

# Publish newly created or updated .hi/.o files back to the shared cache atomically.
publish_job_cache() {
  local opt=$1 jdir=$2
  local cache_dir="$build_dir/import-selfhost/O$opt"
  local lock_file="$build_dir/import-selfhost/.lock-O$opt"
  local tmp_stage="$build_dir/import-selfhost/.tmp-O$opt"
  if command -v flock >/dev/null 2>&1; then
    (
      flock -x 9
      local rel tmpf
      while IFS= read -r -d '' rel; do
        if [[ ! -e "$cache_dir/$rel" || "$jdir/$rel" -nt "$cache_dir/$rel" ]]; then
          mkdir -p "$cache_dir/$(dirname -- "$rel")"
          tmpf="$tmp_stage/pub.$$.$(basename -- "$rel")"
          cp -a "$jdir/$rel" "$tmpf"
          mv -f "$tmpf" "$cache_dir/$rel"
        fi
      done < <(cd "$jdir" && find . -type f \( -name '*.hi' -o -name '*.o' \) -print0)
    ) 9>"$lock_file"
  else
    local rel
    while IFS= read -r -d '' rel; do
      if [[ ! -e "$cache_dir/$rel" || "$jdir/$rel" -nt "$cache_dir/$rel" ]]; then
        mkdir -p "$cache_dir/$(dirname -- "$rel")"
        cp -a "$jdir/$rel" "$cache_dir/$rel"
      fi
    done < <(cd "$jdir" && find . -type f \( -name '*.hi' -o -name '*.o' \) -print0)
  fi
}

include_flags=(-I "$DHCORE_LIB" -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH"
  -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$DEPENDENT_MTL" -I "$ROOT/src")
vec_proof="$WORK/vec-proofs/Data.Vec.Dependent.ohs"
vec_o1_proof="$WORK/vec-o1-proofs/Data.Vec.Dependent.ohs"
bool_o1_proof="$WORK/bool-o1-proofs/Data.Bool.Dependent.ohs"
avl_proof="$WORK/avl-proofs/Data.Tree.AVL.Dependent.ohs"
map_proof="$WORK/map-proofs/Data.Map.Dependent.ohs"
nat_proof="$WORK/nat-proofs/Data.Nat.Dependent.ohs"
nat_properties_proof="$WORK/nat-properties-proofs/Data.Nat.Dependent.Properties.ohs"
thinning_proof="$WORK/thinning-proofs/Data.List.Thinning.Dependent.ohs"
syntax_proof="$WORK/syntax-proofs/DHCore.Dep.Syntax.ohs"
debruijn_proof="$WORK/debruijn-proofs/Data.Syntax.DeBruijn.Dependent.ohs"

# Stage each prerequisite at its consumer's optimization level. Only the
# numbered rows contribute to the self-host counts.
stage_provider() {
  local opt=$1 name=$2 source=$3 proof=$4
  shift 4
  local native="$WORK/$name-native" proofs="$WORK/$name-proofs"
  local log="$build_dir/import-selfhost/$name-provider.log"
  local emit=()
  if [[ -n "$proof" ]]; then
    emit=(--emit-ohs "$proof")
  fi
  seed_job_cache "$opt" "$native"
  mkdir -p "$proofs"
  if ! "$selfhost_importer" +RTS -M10500m -F1.25 -A4m -RTS --no-eval \
      --show-assumptions --installed-proof-dir "$proofs" "${emit[@]}" \
      "${include_flags[@]}" "$@" "$libdir" "$native" "$opt" "$source" both >"$log" 2>&1 \
    || { [[ -n "$proof" ]] && [[ ! -s "$proof" ]]; } \
    || ! grep -Eq '^[1-9][0-9]* checked, 0 failed, [0-9]+ outside the subset$' "$log" \
    || ! grep -Eq '^[0-9]+ changed bindings rejected, 0 accepted, [0-9]+ not changed$' "$log"; then
    echo "FAIL selfhost: $name ordinary O$opt prerequisite"
    cat "$log"
    return 1
  fi
}

require_provider_mutations() {
  local provider=$1
  shift
  local name log="$build_dir/import-selfhost/$provider-provider.log"
  for name in "$@"; do
    if ! grep -Fxq "LOCAL ASSUMPTIONS $name: none" "$log" \
      || ! grep -Fxq "OK   $name: the kernel rejects the changed binding" "$log"; then
      echo "FAIL selfhost: $provider prerequisite is missing an unconditional check or rejected mutation for $name"
      cat "$log"
      return 1
    fi
  done
}

# Context and Roles use a larger old-generation growth factor.
# Roles, Typing and Step use a 43% threshold for old-generation compaction.
run_numbered_import() {
  local label=$1 gc_factor=1.25 heap=10500m
  local compact=()
  shift
  case "$label" in
    DHCore.Dep.Context) gc_factor=2 ;;
    DHCore.Dep.Roles) heap=24G; gc_factor=2; compact=(-c43) ;;
    DHCore.Dep.Typing|DHCore.Dep.Step) compact=(-c43) ;;
  esac
  "$selfhost_importer" +RTS "-M$heap" "-F$gc_factor" -A4m "${compact[@]}" -RTS --no-eval "$@"
}

# run_check_module IDX LABEL OPTLEVEL MIN_CHECKED FILE [--dep PROOF]... [--check-local-projection NAME] [--show-assumptions] [REQUIRED_BINDINGS...] [--check-only BINDINGS...]
run_check_module() {
  local idx=$1 label=$2 opt=$3 min_checked=$4 file=$5
  shift 5
  local proof_flags=()
  while [[ ${1:-} == --dep ]]; do
    proof_flags+=(--dep "$2" -I "${2%/*}")
    shift 2
  done
  local projection=
  if [[ ${1:-} == --check-local-projection ]]; then
    projection=$2
    proof_flags+=(--check-local-projection "$projection")
    shift 2
  fi
  if [[ ${1:-} == --show-assumptions ]]; then
    proof_flags+=(--show-assumptions)
    shift
  elif [[ ${#proof_flags[@]} -gt 0 ]]; then
    proof_flags+=(--show-assumptions)
  fi
  local tag jdir full_log out rc checked failed outside rejected accepted name
  tag=$(printf '%03d' "$idx")
  jdir="$WORK/out-$tag"
  full_log="$build_dir/import-selfhost/logs/$tag.log"
  seed_job_cache "$opt" "$jdir"
  rc=0
  run_numbered_import "$label" \
    --installed-proof-dir "$jdir/.installed-proofs" \
    "${include_flags[@]}" "${proof_flags[@]}" \
    "$libdir" "$jdir" "$opt" "$file" both >"$full_log" 2>&1 || rc=$?
  out=$(<"$full_log")
  if [[ "$rc" -eq 0 ]]; then
    publish_job_cache "$opt" "$jdir"
  fi
  rm -rf -- "$jdir"
  if [[ "$rc" -ne 0 ]]; then
    {
      echo "FAIL $label (-O$opt)"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    {
      echo "FAIL $label (-O$opt): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  read -r rejected accepted < <(
    awk '/ changed bindings rejected, [0-9]+ accepted,/ { print $1, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${rejected:-}" || "$accepted" -ne 0 ]]; then
    {
      echo "FAIL $label (-O$opt mutate): expected 0 accepted, got: ${rejected:-?} rejected, ${accepted:-?} accepted"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  if [[ -n "$projection" ]] && ! awk -v name="$projection" -v checked="$checked" '
      $1 == "CHECKED" && $2 == "LOCAL" && $3 == "PROJECTION" && $4 == name &&
        NF == 5 && length($5) == 32 && $5 ~ /^[0-9a-f]+$/ { count++ }
      /^LOCAL ASSUMPTIONS .*: none$/ { clean++ }
      END { exit(count != 1 || clean != checked) }
    ' "$full_log"; then
    echo "FAIL $label (-O$opt): missing local projection or conditional row" >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  # Preserve the named binding regressions at this row.
  local guard_failure require_mutation=1
  for name in "$@"; do
    if [[ "$name" == --check-only ]]; then
      require_mutation=0
      continue
    fi
    if ! grep -Fq "OK   $name ::" <<<"$out"; then
      guard_failure="missing checked binding"
    elif [[ "$require_mutation" -eq 1 ]] && ! grep -Fxq "OK   $name: the kernel rejects the changed binding" <<<"$out"; then
      guard_failure="missing rejected mutation"
    elif [[ ${#proof_flags[@]} -gt 0 ]] && ! grep -Fxq "LOCAL ASSUMPTIONS $name: none" <<<"$out"; then
      guard_failure="missing unconditional check"
    else
      continue
    fi
    {
      echo "FAIL $label (-O$opt): $guard_failure for $name"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  done
  echo "PASS $label (-O$opt): $checked checked, $outside outside, $rejected mutated rejected" >"$WORK/logs/$tag.log"
  printf '%s %d %d %d\n' "$label" "$checked" "$rejected" "$outside" >"$WORK/stats/$tag.stat"
}

# run_check_module_omit IDX LABEL MIN_CHECKED FILE
run_check_module_omit() {
  local idx=$1 label=$2 min_checked=$3 file=$4
  local tag jdir full_log out rc checked failed outside
  tag=$(printf '%03d' "$idx")
  jdir="$WORK/out-$tag"
  full_log="$build_dir/import-selfhost/logs/$tag.log"
  seed_job_cache 0 "$jdir"
  rc=0
  run_numbered_import "$label" \
    --installed-proof-dir "$jdir/.installed-proofs" \
    "${include_flags[@]}" \
    "$libdir" "$jdir" 0 "$file" omit >"$full_log" 2>&1 || rc=$?
  out=$(<"$full_log")
  if [[ "$rc" -eq 0 ]]; then
    publish_job_cache 0 "$jdir"
  fi
  rm -rf -- "$jdir"
  if [[ "$rc" -ne 0 ]]; then
    {
      echo "FAIL $label (-O0 omit)"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    {
      echo "FAIL $label (-O0 omit): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  echo "PASS $label (-O0 omit): $checked checked, $outside outside" >"$WORK/logs/$tag.log"
  printf '%s %d 0 %d\n' "$label" "$checked" "$outside" >"$WORK/stats/$tag.stat"
}

echo "=== real-world self-hosting milestones (second kernel, jobs=$SELFHOST_JOBS) ==="

run_typing() {
  run_check_module 66 "DHCore.Dep.Typing" 0 72 "$ROOT/src/DHCore/Dep/Typing.hs" --show-assumptions \
    shiftEntry substEntry relEntry entryKind entryKinds
}

run_untyped() {
  local name log="$build_dir/import-selfhost/debruijn-provider.log"
  if ! stage_provider 0 debruijn "$DEPENDENT_MATH/Data/Syntax/DeBruijn/Dependent.hs" "$debruijn_proof" \
      --publish-native-equation shiftTm --publish-native-equation nthTm1; then
    echo "FAIL DHCore.Dep.Untyped (-O0): DeBruijn prerequisite failed" >"$WORK/logs/064.log"
    return 1
  fi
  for name in shiftArg shiftArgs shiftTm shiftTms shiftArg+shiftArgs+shiftTm+shiftTms nthTm1; do
    if ! awk -v name="$name" '
        $1 == "CHECKED" && $2 == "NATIVE" && $3 == "EQUATION" && $4 == name &&
          NF == 5 && length($5) == 32 && $5 ~ /^[0-9a-f]+$/ { count++ }
        END { exit(count != 1) }
      ' "$log"; then
      echo "FAIL DHCore.Dep.Untyped (-O0): missing checked equation for $name" >"$WORK/logs/064.log"
      return 1
    fi
  done
  run_check_module 64 "DHCore.Dep.Untyped" 0 114 "$ROOT/src/DHCore/Dep/Untyped.hs" \
    --dep "$debruijn_proof" toShiftU toShiftUs toShiftU+toShiftUs toNthU \
    cancelShiftU+cancelShiftUs cancelShiftU cancelShiftUs substShiftU substShiftUs \
    shiftParamsU shiftParamsUs shiftSubstU shiftSubstUs shiftInstU shiftInstUs \
    substSubstParamsU substSubstParamsUs shiftOpenU \
    substSubstU substSubstUs substOpenU liftSubstU \
    substSubstDesc+substSubstDescs substSubstDesc substSubstDescs \
    toDescUInj fromToU fromToUs shiftNthDesc \
    shiftParamsDesc+shiftParamsDescs shiftParamsDesc shiftParamsDescs \
    substParamsDesc+substParamsDescs substParamsDesc substParamsDescs \
    commuteShiftU+commuteShiftUs commuteShiftU commuteShiftUs \
    shiftInstDesc+shiftInstDescs shiftInstDesc shiftInstDescs \
    '$fEqVisibilityClass_$c==' '$fEqVisibilityClass_$c/=' \
    '$fShowVisibilityClass_$cshow' '$fShowVisibilityClass_$cshowsPrec' '$fShowVisibilityClass_$cshowList'
}

# Run the checks in the worker pool. The Context profiles share a slot
# when the pool has more than one worker.
run_pool() {
  local max_workers=$1
  local fifo="$WORK/pool.fifo"
  mkfifo "$fifo"
  local sem_fd
  exec {sem_fd}<>"$fifo"
  rm -f "$fifo"
  local i
  for ((i = 0; i < max_workers; i++)); do
    printf '\n' >&"$sem_fd"
  done

  local pids=()
  spawn_job() {
    local token i permits=1
    # Reserve all but one slot for the larger Roles heap.
    if [[ $1 == run_roles && $max_workers -gt 2 ]]; then
      permits=$((max_workers - 1))
    fi
    for ((i = 0; i < permits; i++)); do
      IFS= read -r -u "$sem_fd" token
    done
    (
      trap 'for ((i = 0; i < permits; i++)); do printf "\n" >&"$sem_fd"; done' EXIT
      "$@"
    ) &
    pids+=("$!")
  }

  spawn_job run_roles
  if [[ "$max_workers" -gt 1 ]]; then
    spawn_job run_context
  fi

  spawn_sig_untyped_ends() {
    spawn_job run_check_module 63 "DHCore.Dep.Sig" 0 13 "$ROOT/src/DHCore/Dep/Sig.hs" shiftKindTRK substKindTRK \
      '$fShowRole_$cshowsPrec' '$fEqSlot_$c==' '$fEqSlot_$c==1' '$fEqDecl_$c=='
    spawn_job run_untyped
    spawn_job run_check_module 65 "DHCore.Dep.Ends" 0 19 "$ROOT/src/DHCore/Dep/Ends.hs"
  }

  local cold_priority=0
  if [[ "$max_workers" -ge 4 && "$typing_cached" -eq 0 ]]; then
    # Start the long checks first when four or more workers can run them.
    cold_priority=1
    spawn_job run_typing
    spawn_job run_step
  elif [[ "$typing_cached" -eq 1 ]]; then
    spawn_job run_typing
  fi

  # Import the whole checker at O1. Require proofs for these helpers even
  # when the public entry points are outside the translation subset.
  spawn_job run_check_module 90 "DHCore.Dep.Check" 1 22 "$ROOT/src/DHCore/Dep/Check.hs" --show-assumptions \
    sameEndpoint lenDecls fieldsOfCheck isCloseCoValDec sameLenTysDec isJust isTrue isFalse findSlot sizeSortOfKind extractFieldPis
  if [[ "$cold_priority" -eq 1 ]]; then
    spawn_sig_untyped_ends
  fi

  # Base, math, containers, transformers, and mtl modules at -O0 (upstream-first).
  spawn_job run_check_module 0 "Data.Ord.Dependent" 0 1 "$DEPENDENT_BASE/Data/Ord/Dependent.hs"
  spawn_job run_check_module 1 "Data.Bool.Dependent" 0 15 "$DEPENDENT_BASE/Data/Bool/Dependent.hs"
  spawn_job run_check_module 2 "Data.Maybe.Dependent" 0 10 "$DEPENDENT_BASE/Data/Maybe/Dependent.hs"
  spawn_job run_check_module 3 "Data.List.Dependent" 0 2 "$DEPENDENT_BASE/Data/List/Dependent.hs"
  spawn_job run_check_module 4 "Data.Function.Dependent" 0 8 "$DEPENDENT_BASE/Data/Function/Dependent.hs"
  spawn_job run_check_module 5 "Data.Sigma.Dependent" 0 4 "$DEPENDENT_BASE/Data/Sigma/Dependent.hs"
  spawn_job run_check_module 6 "Data.Type.Equality.Dependent" 0 15 "$DEPENDENT_BASE/Data/Type/Equality/Dependent.hs"
  spawn_job run_check_module 7 "Data.Nat.Dependent" 0 46 "$DEPENDENT_BASE/Data/Nat/Dependent.hs" --show-assumptions \
    '$fEqNat_$c==' '$fEqLE_$c==' '$fNumNat3' '$fNumNat5' '$fNumNat7' '$fNumNat9' '$fNumNat13' '$fNumNat15' '$fNumNat17' '$fNumNat19' \
    '$fShowNat_$cshowsPrec' '$fShowLE_$cshowsPrec'
  spawn_job run_check_module 8 "Data.Decision" 0 34 "$DEPENDENT_BASE/Data/Decision.hs" \
    --show-assumptions eqNatSoundLocal '$fDecEqNat_$cdecEq' --check-only '$fDecEqNat'
  spawn_job run_check_module 9 "Data.Fin.Dependent" 0 19 "$DEPENDENT_BASE/Data/Fin/Dependent.hs" \
    --show-assumptions '$fEqFin_$c=='
  spawn_job run_check_module 10 "Data.Vec.Dependent" 0 31 "$DEPENDENT_BASE/Data/Vec/Dependent.hs" --show-assumptions \
    '$fEqVec_$c==' '$fShowVec_$cshowsPrec' mkFinVec
  spawn_job run_check_module_omit 11 "Data.Vec.Dependent" 31 "$DEPENDENT_BASE/Data/Vec/Dependent.hs"
  spawn_job run_check_module 12 "Data.Nat.Dependent.Properties" 0 21 "$DEPENDENT_BASE/Data/Nat/Dependent/Properties.hs" plusComm mulComm
  spawn_job run_check_module 13 "Data.List.Dependent.Properties" 0 2 "$DEPENDENT_BASE/Data/List/Dependent/Properties.hs" \
    appendNilR mapId lengthZip lengthReverseOnto
  spawn_job run_check_module 14 "Data.List.Dependent.All" 0 13 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  spawn_job run_check_module_omit 15 "Data.List.Dependent.All" 20 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  spawn_job run_check_module 16 "Data.Either.Dependent" 0 17 "$DEPENDENT_BASE/Data/Either/Dependent.hs"
  spawn_job run_check_module 17 "Data.Tuple.Dependent" 0 38 "$DEPENDENT_BASE/Data/Tuple/Dependent.hs"
  spawn_job run_check_module 18 "Data.List.NonEmpty.Dependent" 0 5 "$DEPENDENT_BASE/Data/List/NonEmpty/Dependent.hs"
  spawn_job run_check_module 19 "Data.List.Thinning.Dependent" 0 38 "$DEPENDENT_MATH/Data/List/Thinning/Dependent.hs"
  spawn_job run_check_module_omit 20 "Data.List.Thinning.Dependent" 41 "$DEPENDENT_MATH/Data/List/Thinning/Dependent.hs"
  spawn_job run_check_module 21 "Data.List.Env.Dependent" 0 17 "$DEPENDENT_MATH/Data/List/Env/Dependent.hs"
  spawn_job run_check_module_omit 22 "Data.List.Env.Dependent" 17 "$DEPENDENT_MATH/Data/List/Env/Dependent.hs"
  spawn_job run_check_module 23 "Data.Nat.Order.Dependent" 0 32 "$DEPENDENT_MATH/Data/Nat/Order/Dependent.hs" ltAddR addLeLt
  spawn_job run_check_module 24 "Data.Iso.Dependent" 0 48 "$DEPENDENT_MATH/Data/Iso/Dependent.hs"
  spawn_job run_check_module 25 "Data.Relation.Dependent" 0 31 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
  spawn_job run_check_module_omit 26 "Data.Relation.Dependent" 31 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
  spawn_job run_check_module 27 "Data.Relation.Rewriting.Dependent" 0 50 "$DEPENDENT_MATH/Data/Relation/Rewriting/Dependent.hs"
  spawn_job run_check_module 28 "Data.Relation.WellFounded.Dependent" 0 3 "$DEPENDENT_MATH/Data/Relation/WellFounded/Dependent.hs"
  spawn_job run_check_module 29 "Data.Algebra.Dependent" 0 54 "$DEPENDENT_MATH/Data/Algebra/Dependent.hs"
  spawn_job run_check_module 30 "Data.Lattice.Order.Dependent" 0 23 "$DEPENDENT_MATH/Data/Lattice/Order/Dependent.hs"
  spawn_job run_check_module 31 "Data.Lattice.FixedPoint.Dependent" 0 3 "$DEPENDENT_MATH/Data/Lattice/FixedPoint/Dependent.hs"
  spawn_job run_check_module 32 "Data.Category.Dependent" 0 89 "$DEPENDENT_MATH/Data/Category/Dependent.hs" \
    '$cmorSym1' '$cmorTrans1' '$fCategorykDiscrete1' '$fCategorykDiscrete' \
    '$fCategoryTYPEHask' '$fCategoryTYPEHask_$cidLeft' '$fCategoryTYPEHask_$cidRight' '$fCategoryTYPEHask_$ccompAssoc' \
    haskCatIsoToIso isoToHaskCatIso unHaskCatIso
  spawn_job run_check_module 33 "Data.Category.Functor.Dependent" 0 156 "$DEPENDENT_MATH/Data/Category/Functor/Dependent.hs" \
    --check-local-projection unOpCat --show-assumptions \
    '$fGenCatobjOpCat' '$fGenCatobjOpCat_$ccompSpec' '$fGenCatobjOpCat_$ccompCong' '$fGenCatobjOpCat_$cidLeftE' '$fGenCatobjOpCat_$cidRightE' '$fGenCatobjOpCat_$ccompAssocE' \
    '$ceqSym' '$ceqTrans' '$fPropagatesObjobjOpCat_$cp1PropagatesObj' '$fPropagatesObjobjOpCat' '$cp1GenFunctor' '$cp2GenFunctor' \
    '$fGenFunctorobjCobjDOpFOpCatOpCat' '$fGenFunctorobjCobjDOpFOpCatOpCat1' '$fGenFunctorobjCobjDOpFOpCatOpCat_$cfMapComp' '$fGenFunctorobjCobjDOpFOpCatOpCat_$cfMapSpec' \
    unOpCat unEqMor unEqMor1 unOpCatSpec '$ceqRefl2' '$ceqSym1' '$ceqTrans1' evalHask evalHaskSpec genCatIsoTrans functorPreservesIso fullFaithfulReflectsIso \
    idGenNT vCompGenNT natIsoRefl natIsoSym natIsoTrans \
    '$fGenCatTYPEHaskCat' '$fGenCatTYPEHaskCat_$ccompCong' '$fGenCatTYPEHaskCat1' '$fGenCatTYPEHaskCat2' '$fGenCatTYPEHaskCat3' \
    evalFunSpec '$fGenCatTYPEFunCat' '$fGenCatTYPEFunCat_$ccompCong' '$fGenCatTYPEFunCat_$cidLeftE' '$fGenCatTYPEFunCat_$cidRightE' '$fGenCatTYPEFunCat_$ccompAssocE' '$fPropagatesObjTYPEFunCat' \
    '$fGenFunctorTYPETYPEHaskMaybeFHaskCatHaskCat' '$fGenFunctorTYPETYPEHaskListFHaskCatHaskCat' '$fGenFunctorTYPETYPEHaskPairFHaskCatHaskCat' '$fGenFunctorTYPETYPEHaskEitherFHaskCatHaskCat' \
    maybeMapId listMapComp pairMapId eitherMapId funHComp plusLESpec succPreSpec '$fGenFunctorNatNatNatPlusFPreorderMorPreorderMor1'
  spawn_job run_check_module 34 "Data.Category.Limits.Dependent" 0 57 "$DEPENDENT_MATH/Data/Category/Limits/Dependent.hs" \
    leMaxLub leMinGlb leReflSpec preToLE setoidFstEval setoidFstOp setoidSndEval setoidSndOp \
    initialUnique terminalUnique productUnique pullbackPasting limitUnique homAdjNatRFrom \
    '$fIsSetoidPbSetoid' '$fIsSetoidEqSetoid' \
    minLeftSpec minRightSpec leReflTySpec maxLeftSpec maxRightZeroSpec maxRightSpec \
    eqElemSProof pbElemSProof
  spawn_job run_check_module 35 "Data.Category.Yoneda.Dependent" 0 89 "$DEPENDENT_MATH/Data/Category/Yoneda/Dependent.hs" \
    unEqS unEqS1 setoidDomObj setoidCodObj setoidProdMapSpec setoidExpMapSpec yonedaObjMapSpec \
    '$fGenCatTYPESetoidHom' '$fGenCatTYPEPSh' \
    '$fGenFunctorTYPETYPESetoidProdFSetoidHomSetoidHom' '$fGenFunctorTYPETYPESetoidProdFSetoidHomSetoidHom1' '$fGenFunctorTYPETYPESetoidProdFSetoidHomSetoidHom3' \
    '$fGenFunctorTYPETYPESetoidExpFSetoidHomSetoidHom' '$fGenFunctorTYPETYPESetoidExpFSetoidHomSetoidHom1' '$fGenFunctorTYPETYPESetoidExpFSetoidHomSetoidHom2' \
    '$fGenFunctorobjCTYPEYonedaObjOpCatSetoidHom' '$fGenFunctorobjCTYPEYonedaEmbhomCPSh' '$fGenFunctorobjCTYPEYonedaEmbhomCPSh_$cfMapComp' \
    applySFSpec applySHSpec evalPShActSpecWith pshRespectsWith pshNaturalityWith \
    '$cfMapId' '$cfMapId1' '$cfMapId3' \
    yonedaToSpec yonedaFrom yonedaToFrom yonedaFromTo yonedaNatObj yonedaNatPresheaf \
    yonedaFull yonedaFaithful yonedaFullAndFaithful
  spawn_job run_check_module 36 "Data.Category.Topos.Dependent" 0 81 "$DEPENDENT_MATH/Data/Category/Topos/Dependent.hs" \
    '$fGenCatUnitUnitCat_$ccompSpec' '$ceqRefl' '$ceqSym' '$ceqTrans' bDecide boolDoubleNegElim boolExcludedMiddle \
    exponentialUnique subobjectClassifierUnique toposPowerObj heytingMeetDistributesOverJoin \
    propTrueOp1 propTrueOp2 propTrueOp withPropTrue
  # GHC gives the PosMap equality method a NatMap name with a generated suffix.
  spawn_job run_check_module 37 "Data.NatMap.Dependent" 0 107 "$DEPENDENT_CONTAINERS/Data/NatMap/Dependent.hs" --show-assumptions \
    '$fEqNatMap_$c==1' '$fEqPosMap_$c/=' '$fEqPosMap' '$fEqNatMap_$c==' '$fEqNatMap_$c/=' '$fEqNatMap'
  # GHC gives the PosSet equality method a NatSet name with a generated suffix.
  # Check the raw row log for this method after a compiler update.
  spawn_job run_check_module 38 "Data.NatSet.Dependent" 0 47 "$DEPENDENT_CONTAINERS/Data/NatSet/Dependent.hs" \
    '$fEqNatSet_$c==1'
  spawn_job run_check_module 39 "Data.Tree.Dependent" 0 40 "$DEPENDENT_CONTAINERS/Data/Tree/Dependent.hs" '$fEqTree_$c=='
  spawn_job run_check_module 40 "Data.Trie.Dependent" 0 61 "$DEPENDENT_CONTAINERS/Data/Trie/Dependent.hs" --show-assumptions \
    '$fEqBal_$c==' '$fEqBal_$c/=' balLeft balRight \
    '$fEqChildMap_$c==' '$fEqChildMap_$c/=' '$fEqChildMap' \
    '$fEqTrie+$fEqTrie_$c==+$fEqTrie_$c/=' '$fEqTrie' '$fEqTrie_$c==' '$fEqTrie_$c/='
  spawn_job run_check_module 41 "Data.Tree.BST.Dependent" 0 36 "$DEPENDENT_CONTAINERS/Data/Tree/BST/Dependent.hs" --show-assumptions \
    '$fEqExt_$c==' '$fEqExt_$c/=' '$fEqExt' '$fEqPlainBST_$c==' '$fEqPlainBST_$c/=' '$fEqPlainBST'
  spawn_job run_check_module 42 "Data.Tree.AVL.Dependent" 0 21 "$DEPENDENT_CONTAINERS/Data/Tree/AVL/Dependent.hs"
  # dependent-libraries@606589f (ef42e6e) indexed RNode/BNode directly (22 -> 15; 0 failed).
  spawn_job run_check_module 43 "Data.Tree.RedBlack.Dependent" 0 15 "$DEPENDENT_CONTAINERS/Data/Tree/RedBlack/Dependent.hs"
  spawn_job run_check_module 44 "Data.Heap.Dependent" 0 19 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent.hs" \
    rankLeftist rankHeap makeT
  spawn_job run_check_module 45 "Data.List.Sorted.Dependent" 0 10 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent.hs"
  spawn_job run_check_module 46 "Data.Queue.Dependent" 0 22 "$DEPENDENT_CONTAINERS/Data/Queue/Dependent.hs" \
    --dep "$vec_proof" appendQ fromListQ snocQ toVecQ
  spawn_job run_check_module 47 "Data.Deque.Dependent" 0 21 "$DEPENDENT_CONTAINERS/Data/Deque/Dependent.hs" \
    --dep "$vec_proof" fromListD fromVecD toVecD
  spawn_job run_check_module 48 "Data.Graph.Dependent" 0 47 "$DEPENDENT_CONTAINERS/Data/Graph/Dependent.hs" \
    --show-assumptions isValidTopOrder
  spawn_job run_check_module 49 "Data.Sequence.Dependent" 0 100 "$DEPENDENT_CONTAINERS/Data/Sequence/Dependent.hs" \
    splitFin viewLSeq viewRSeq
  # Map uses checked AVL values. Set also uses Map.singleton.
  spawn_job run_check_module 50 "Data.Map.Dependent" 0 11 "$DEPENDENT_CONTAINERS/Data/Map/Dependent.hs" \
    --dep "$avl_proof" --check-only empty singleton null size lookup member insert fromList toAscList mapValues toPlain
  spawn_job run_check_module 51 "Data.Set.Dependent" 0 8 "$DEPENDENT_CONTAINERS/Data/Set/Dependent.hs" \
    --dep "$avl_proof" --dep "$map_proof" fromList insert singleton toAscList --check-only empty null size member
  spawn_job run_check_module 52 "Control.Monad.Chain.Dependent" 0 19 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"
  spawn_job run_check_module 53 "Control.Monad.Lawful.Dependent" 0 35 "$DEPENDENT_TRANSFORMERS/Control/Monad/Lawful/Dependent.hs" \
    --show-assumptions '$cmBindCongL' '$cmBindCongL1' '$fLawfulMonadEither1' '$fLawfulMonadMaybe1' '$cmAssoc' '$cmAssoc1' '$fLawfulMonadIdentity'
  spawn_job run_check_module 54 "Control.Monad.Trans.Identity.Dependent" 0 20 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Identity/Dependent.hs" \
    --show-assumptions '$fLawfulMonadIdentityT2' '$cmLeftId' '$cmRightId' '$cmAssoc' '$fLawfulMonadIdentityT' '$fLawfulMonadTransIdentityT'
  spawn_job run_check_module 55 "Control.Monad.Trans.Except.Dependent" 0 49 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Except/Dependent.hs" \
    --show-assumptions '$fLawfulMonadExceptT2' '$cmLeftId' '$cmRightId' '$cmAssoc' '$fLawfulMonadExceptT' '$fLawfulMonadTransExceptT'
  spawn_job run_check_module 56 "Control.Monad.Trans.Reader.Dependent" 0 31 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Reader/Dependent.hs" \
    --show-assumptions '$fLawfulMonadReaderT2' '$cmLeftId' '$cmRightId' '$cmAssoc' '$fLawfulMonadReaderT' '$fLawfulMonadTransReaderT' localId localComp askLocal askBindDrop
  spawn_job run_check_module 57 "Control.Monad.Trans.State.Dependent" 0 34 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/State/Dependent.hs" \
    --show-assumptions '$fLawfulMonadStateT2' '$cmLeftId' '$cmRightId' '$cmAssoc' '$fLawfulMonadStateT' '$fLawfulMonadTransStateT' putPut putGet getPut getGet
  spawn_job run_check_module 58 "Control.Monad.Trans.Writer.Dependent" 0 42 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Writer/Dependent.hs" \
    --show-assumptions '$fLawfulMonadWriterT2' '$cmLeftId' '$cmRightId' '$cmAssoc' '$fLawfulMonadWriterT' '$fLawfulMonadTransWriterT' '$fLawfulMonoidNat' '$fLawfulMonoidList' tellMempty tellAppend listenPure listenTell passPureId1 passPureId
  spawn_job run_check_module 59 "Control.Monad.Error.Class.Dependent" 0 57 "$DEPENDENT_MTL/Control/Monad/Error/Class/Dependent.hs" \
    --show-assumptions '$cp2LawfulMonadError4' '$fLawfulMonadErroreEither1' '$fLawfulMonadErroreEither2' '$fLawfulMonadErroreEither3' '$fLawfulMonadErroreEither4' '$fLawfulMonadErroreExceptT1' '$fLawfulMonadErroreIdentityT1' '$fLawfulMonadErroreReaderT1' '$fLawfulMonadErroreStateT1' '$fLawfulMonadErroreWriterT1' '$cmeCatchAssoc' '$cmeCatchAssoc1' '$cmeCatchAssoc2' '$cmeCatchAssoc3' '$cmeCatchAssoc4' '$cmeCatchAssoc5'

  # Non-Context kernel self-host modules at -O0 (upstream-first).
  spawn_job run_check_module 60 "DHCore.Type" 0 16 "$ROOT/src/DHCore/Type.hs" '$fEqTy_$c=='
  spawn_job run_check_module 61 "DHCore.Subst" 0 14 "$ROOT/src/DHCore/Subst.hs"
  spawn_job run_check_module 62 "DHCore.Dep.Syntax" 0 401 "$ROOT/src/DHCore/Dep/Syntax.hs" --show-assumptions \
    '$fEqMatchFlag_$c==' '$fEqMatchFlag_$c/=' '$fEqArg_$c==' \
    '$fEqExpr_$c==' '$fEqRArg_$c==' '$fShowMatchFlag_$cshowList' '$fShowMatchFlag_$cshowsPrec' \
    '$fShowArg_$cshowsPrec' '$fShowExpr_$cshow' '$fShowRepl_$cshowsPrec' \
    '$fEqEntry_$c==' '$fEqEntry_$c/=' '$fShowEntry_$cshowsPrec' '$fShowEntry_$cshow' '$fShowEntry_$cshowList' \
    --check-only '$fEqEntry' '$fShowEntry'
  if [[ "$cold_priority" -eq 0 ]]; then
    spawn_sig_untyped_ends
    if [[ "$typing_cached" -eq 0 ]]; then
      spawn_job run_typing
    fi
    spawn_job run_step
  fi

  # Base, math, containers, and transformers modules at -O1.
  spawn_job run_check_module 71 "Data.Ord.Dependent" 1 1 "$DEPENDENT_BASE/Data/Ord/Dependent.hs"
  spawn_job run_check_module 72 "Data.Bool.Dependent" 1 15 "$DEPENDENT_BASE/Data/Bool/Dependent.hs"
  spawn_job run_check_module 73 "Data.Either.Dependent" 1 17 "$DEPENDENT_BASE/Data/Either/Dependent.hs"
  spawn_job run_check_module 74 "Data.Maybe.Dependent" 1 10 "$DEPENDENT_BASE/Data/Maybe/Dependent.hs"
  spawn_job run_check_module 75 "Data.Tuple.Dependent" 1 38 "$DEPENDENT_BASE/Data/Tuple/Dependent.hs"
  spawn_job run_check_module 76 "Data.List.Dependent" 1 2 "$DEPENDENT_BASE/Data/List/Dependent.hs"
  spawn_job run_check_module 77 "Data.Function.Dependent" 1 8 "$DEPENDENT_BASE/Data/Function/Dependent.hs"
  spawn_job run_check_module 78 "Data.Sigma.Dependent" 1 4 "$DEPENDENT_BASE/Data/Sigma/Dependent.hs"
  spawn_job run_check_module 79 "Data.Iso.Dependent" 1 53 "$DEPENDENT_MATH/Data/Iso/Dependent.hs"
  spawn_job run_check_module 80 "Data.Relation.Dependent" 1 29 "$DEPENDENT_MATH/Data/Relation/Dependent.hs" \
    --dep "$nat_proof" compareNatRefl compareNatEq natTotalOrder1
  spawn_job run_check_module 81 "Data.Algebra.Dependent" 1 47 "$DEPENDENT_MATH/Data/Algebra/Dependent.hs" \
    --dep "$nat_proof" --dep "$nat_properties_proof" --dep "$bool_o1_proof" \
    natIsSemiring1 natMulCommMonoid1 natPlusCommMonoid1 natPlusIsMonoid1 natIsSemiring natPlusIsMonoid natMulIsMonoid \
    boolSemiring2 \
    --check-only natPlusIsSemigroup natPlusIsCommMonoid natMulIsSemigroup natMulIsCommMonoid \
    natMulCommMonoid natMulMonoid natMulSemigroup natPlusCommMonoid natPlusMonoid natPlusSemigroup natSemiring \
    boolAndCommMonoid4 boolOrCommMonoid4 boolAndCommMonoid boolOrCommMonoid boolSemiring
  spawn_job run_check_module 82 "Data.Heap.Dependent" 1 25 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent.hs" \
    --dep "$nat_proof" rankLeftist rankHeap '$wmakeT' sizeLeftist sizeHeap
  spawn_job run_check_module 83 "Data.List.Sorted.Dependent" 1 10 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent.hs"
  spawn_job run_check_module 84 "Data.List.Dependent.All" 1 28 "$DEPENDENT_BASE/Data/List/Dependent/All.hs" \
    --dep "$nat_proof" dropLookup
  spawn_job run_check_module 85 "Data.List.Env.Dependent" 1 17 "$DEPENDENT_MATH/Data/List/Env/Dependent.hs"
  spawn_job run_check_module 86 "Data.Relation.Rewriting.Dependent" 1 50 "$DEPENDENT_MATH/Data/Relation/Rewriting/Dependent.hs"
  spawn_job run_check_module 87 "Data.Relation.WellFounded.Dependent" 1 4 "$DEPENDENT_MATH/Data/Relation/WellFounded/Dependent.hs"
  spawn_job run_check_module 88 "Data.Category.Dependent" 1 77 "$DEPENDENT_MATH/Data/Category/Dependent.hs" \
    --dep "$nat_proof" --dep "$nat_properties_proof" --dep "$vec_o1_proof" \
    compPreorder '$fCategoryNatPreorderMor1' '$fCategoryNatPreorderMor2' \
    '$cmorSym1' '$cmorTrans1' '$fCategorykDiscrete1' \
    '$fCategoryTYPEHask' '$fCategoryTYPEHask_$cidLeft' '$fCategoryTYPEHask_$cidRight' '$fCategoryTYPEHask_$ccompAssoc' \
    mapFlipVec toListFlipVec certifiedFmap certifiedToIsFunctor \
    identityFunctor certifiedIdentityFunctor1 certifiedIdentityFunctor \
    maybeFunctor certifiedMaybeFunctor1 certifiedMaybeFunctor certifiedVecFunctor1 \
    pairFunctor certifiedPairFunctor1 certifiedPairFunctor \
    eitherFunctor certifiedEitherFunctor1 certifiedEitherFunctor \
    idNatTrans1 idNatTrans \
    --check-only '$fCategoryOpsNatPreorderMor'
  spawn_job run_check_module 89 "Control.Monad.Chain.Dependent" 1 21 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"

  local pid rc=0
  for pid in "${pids[@]}"; do
    wait "$pid" || rc=1
  done
  exec {sem_fd}>&-
  return "$rc"
}

run_roles() {
  local group
  local members=(
    bumpTyOk bumpAppOk bumpExprOk bumpKindOk bumpRuntimeOk bumpAltsOk bumpRCoOk
    bumpKArgsTysOk bumpRCoArgsOk bumpSlotsOkXs bumpSlotsOkKos bumpSlotsOkEs
    bumpKUTupleRepsOk bumpRCoListOk bumpSubMultOk bumpUTupleRepsOk bumpUTupleTysOk
    bumpUTupleExprsOk bumpKUTupleTysOk bumpUSumAltsOk bumpLitBranches bumpAltsROk
    bumpSizeSubOk bumpHKLTysOk bumpCloseCoOk bumpKRepTysOk bumpResultKindOk bumpTysOk
  )
  group=$(IFS=+; echo "${members[*]}")
  run_check_module 69 "DHCore.Dep.Roles" 0 153 "$ROOT/src/DHCore/Dep/Roles.hs" \
    --dep "$thinning_proof" --dep "$syntax_proof" roleGeTrans notPhantGe rolesLeTrans inferLeastRoles1 \
    "$group" "${members[@]}" bumpTyActOk \
    paramCtxAccLen belowNominal revAppendRolesSuffixLe inferLeastRoles2 \
    bumpAt bumpVar 'bumpTy+bumpTyAct+bumpApp+bumpTys+bumpKind+bumpExpr+bumpExprs+bumpRCo+bumpRArgs+bumpSizeSub+bumpRCos+bumpSubMult+bumpCloseCo+bumpAppStep' \
    bumpTy bumpTyAct bumpApp bumpKind bumpTys bumpExpr bumpExprs bumpAppStep \
    bumpAtMono bumpVarMono lookupBumpAt lookupBumpVar \
    'bumpTyMono+bumpTyActMono+bumpTysMono+bumpKindMono+bumpExprMono+bumpExprsMono+bumpRCoMono+bumpRArgsMono+bumpSizeSubMono+bumpRCosMono+bumpSubMultMono+bumpCloseCoMono' \
    bumpTyMono bumpTyActMono bumpKindMono bumpTysMono bumpExprMono bumpExprsMono \
    bumpAtLe bumpVarLe stepDeclsMono splitRolesLe \
    'bumpTyLe+bumpTyActLe+bumpTysLe+bumpKindLe+bumpAppApplyLe+bumpExprLe+bumpExprsLe+bumpRCoLe+bumpRArgsLe+bumpSizeSubLe+bumpRCosLe+bumpSubMultLe+bumpCloseCoLe' \
    bumpTyLe bumpTyActLe bumpTysLe bumpKindLe bumpAppApplyLe bumpExprLe bumpExprsLe \
    bumpRCoLe bumpRArgsLe bumpSizeSubLe bumpRCosLe bumpSubMultLe bumpCloseCoLe \
    bumpKindsLe bumpSlotsLe bumpConsLe stepDeclsLe bumpTyPairLe bumpEqSlotLe bumpFieldSlotLe \
    bumpCon bumpCons bumpConsMono bumpKinds bumpKindsMono bumpSlots stepDecl stepDecls \
    bumpRCo bumpRArgs bumpSizeSub bumpRCos bumpSubMult bumpCloseCo \
    bumpRCoMono bumpRArgsMono bumpSizeSubMono bumpRCosMono bumpSubMultMono bumpCloseCoMono \
    peelApplyKind splitApplyKindsByTys splitApplyKindsByRArgsL splitApplyKindsByRArgsR
}

run_step() {
  run_check_module 70 "DHCore.Dep.Step" 0 101 "$ROOT/src/DHCore/Dep/Step.hs" \
    --dep "$thinning_proof" --dep "$syntax_proof" funViewUnique funViewMultUnique literalNoReduction lamNoStep subMultUnique \
    coArgsUniqueWith rcoListUniqueWith rcoArgsUniqueWith \
    kcoUniqueWith kcoReflCompare kcoSymCompare kcoTransCompare kcoTyCompare kcoFunCompare \
    kcoCoFunCompare kcoAllDomCompare kcoKindCompare typeHeadVoidCompare \
    kindUniqueWith fixedKindOfCompare fixedKindRightCompare kindVarCompare kindHiddenCompare kindFamilyCompare \
    kindConCompare kindAppCompare kindCAppCompare kindCastCompare kindTmCompare 'kindBy+kcoBy' kindBy kcoBy \
    runtimeArrow binderAll repView repFixedCompare repUnaryCompare \
    repInsts repTerms repBinders repSelectors repVectors \
    rcoArrCompare rcoPiCompare rcoPiDCompare rcoUniqueWith \
    'rcoBy+rcoListBy+rcoArgsBy' rcoBy rcoListBy rcoArgsBy \
    lazyTag badLazy badErased selectLiteral badAtom badSpine stepView inertStep \
    noFields noPayload noSize noMult badClose noClose castMove
  local log="$build_dir/import-selfhost/logs/070.log"
  [[ ! -e "$WORK/failed/070" ]] || return 0
  # The point-free valueNoStep wrapper may have no mutation site.
  if ! grep -Fq 'OK   valueNoStep ::' "$log" ||
    ! grep -Eq '^LOCAL ASSUMPTIONS valueNoStep: (none|coUniqueAgree@[0-9]+)$' "$log"; then
    echo "FAIL DHCore.Dep.Step (-O0): missing checked valueNoStep proof or unexpected local assumptions" >"$WORK/logs/070.log"
    echo "DHCore.Dep.Step" >"$WORK/failed/070"
    return 0
  fi
  local name allowed
  for name in valueNoStepAgree castRDelayNoStepAgree sizeSubUnique \
    coArgsUnique rcoUnique rcoListUnique rcoArgsUnique kcoUnique kindUnique; do
    case "$name" in
      valueNoStepAgree|castRDelayNoStepAgree|sizeSubUnique|coArgsUnique|rcoUnique|rcoListUnique|rcoArgsUnique) allowed='coUniqueAgree@[0-9]+' ;;
      kcoUnique|kindUnique) allowed='coUniqueAgree@[0-9]+, tyUniqueAgree@[0-9]+' ;;
    esac
    if ! grep -Fq "OK   $name ::" "$log" ||
      ! grep -Fxq "OK   $name: the kernel rejects the changed binding" "$log" ||
      ! grep -Eq "^LOCAL ASSUMPTIONS $name: (none|$allowed)$" "$log"; then
      echo "FAIL DHCore.Dep.Step (-O0): missing checked $name proof or unexpected local assumptions" >"$WORK/logs/070.log"
      echo "DHCore.Dep.Step" >"$WORK/failed/070"
      return 0
    fi
  done
}

run_context() {
  local rc=0 tag log group
  local members=(
    shiftPairK shiftPairTy shiftPairTys shiftPairE shiftPairEs shiftPairCo shiftPairCos
    shiftPairRArgs shiftPairRCo shiftPairKCo shiftPairRCos shiftPairSizeOrd shiftPairSizeSub
    shiftPairSubMultCo shiftPairCloseCoTarget shiftPairCloseCoPlans shiftPairCloseCoSlots
  )
  group=$(IFS=+; echo "${members[*]}")
  # GHC inlines the single call to shiftShiftK into shiftShiftEntry.
  local proofs=(under shiftPairVar "$group" "${members[@]}" shiftShiftTy shiftShiftEntry lookupWkWith lookupWk)
  run_check_module 67 "DHCore.Dep.Context" 0 115 "$ROOT/src/DHCore/Dep/Context.hs" \
    --show-assumptions shiftSelected noCoerEntryAt "${proofs[@]}" || rc=1
  run_check_module_omit 68 "DHCore.Dep.Context" 117 "$ROOT/src/DHCore/Dep/Context.hs" || rc=1
  for tag in 067 068; do
    [[ ! -e "$WORK/failed/$tag" ]] || continue
    log="$build_dir/import-selfhost/logs/$tag.log"
    if ! awk -v proofs="${proofs[*]}" '
        /\[assumes:/ { conditional=1 }
        $1 == "OK" && $3 == "::" { checked[$2]=1 }
        END {
          count=split(proofs, names)
          for (i=1; i<=count; i++) if (!checked[names[i]]) exit 1
          exit conditional
        }
      ' "$log"; then
      echo "FAIL DHCore.Dep.Context ($tag): conditional proof or missing weakening proof" >"$WORK/logs/$tag.log"
      echo "DHCore.Dep.Context" >"$WORK/failed/$tag"
    fi
  done
  return "$rc"
}

stage_provider 0 vec "$DEPENDENT_BASE/Data/Vec/Dependent.hs" "$vec_proof"
require_provider_mutations vec appendVec mapVec packListVec reverseVec1
stage_provider 0 avl "$DEPENDENT_CONTAINERS/Data/Tree/AVL/Dependent.hs" "$avl_proof"
require_provider_mutations avl singletonAVLMap
# Keep the original constructor mutation before Map's linked alias uses the checked AVL slot.
stage_provider 0 map-standalone "$DEPENDENT_CONTAINERS/Data/Map/Dependent.hs" ""
require_provider_mutations map-standalone singleton
stage_provider 0 map "$DEPENDENT_CONTAINERS/Data/Map/Dependent.hs" "$map_proof" --dep "$avl_proof" -I "${avl_proof%/*}"
# Issue Nat and its laws again for these O1 clients in a private proof directory.
stage_provider 1 nat "$DEPENDENT_BASE/Data/Nat/Dependent.hs" "$nat_proof"
require_provider_mutations nat plus mul compareNat
stage_provider 1 nat-properties "$DEPENDENT_BASE/Data/Nat/Dependent/Properties.hs" "$nat_properties_proof" \
  --dep "$nat_proof" -I "${nat_proof%/*}"
require_provider_mutations nat-properties \
  plusAssoc plusZero plusComm mulAssoc mulComm mulDistribL mulDistribR mulOneL1 mulOneR mulZero leTrans
# Preserve the monoid constructor mutations before Algebra links Bool.
stage_provider 1 algebra-standalone "$DEPENDENT_MATH/Data/Algebra/Dependent.hs" "" \
  --dep "$nat_proof" -I "${nat_proof%/*}" \
  --dep "$nat_properties_proof" -I "${nat_properties_proof%/*}"
require_provider_mutations algebra-standalone boolAndCommMonoid2 boolOrCommMonoid2
stage_provider 1 bool-o1 "$DEPENDENT_BASE/Data/Bool/Dependent.hs" "$bool_o1_proof"
require_provider_mutations bool-o1 andComm orComm andAssoc orAssoc
# The O1 Category wrappers need the checked Vec bodies from the same profile.
stage_provider 1 vec-o1 "$DEPENDENT_BASE/Data/Vec/Dependent.hs" "$vec_o1_proof"
require_provider_mutations vec-o1 mapVec toListVec
# Only Roles and Step use these proofs. Typing and Context keep their ordinary inputs.
stage_provider 0 thinning "$DEPENDENT_MATH/Data/List/Thinning/Dependent.hs" "$thinning_proof"
stage_provider 0 syntax "$ROOT/src/DHCore/Dep/Syntax.hs" "$syntax_proof"

rc=0
run_pool "$SELFHOST_JOBS" || rc=1
if [[ "$SELFHOST_JOBS" -eq 1 ]]; then
  run_context || rc=1
fi

for idx in $(seq -f '%03g' 0 90); do
  if [[ -f "$WORK/logs/$idx.log" ]]; then
    cat "$WORK/logs/$idx.log"
  else
    echo "FAIL selfhost: missing output for row $idx"
    rc=1
  fi
done

failed_files=("$WORK/failed/"*)
if [[ "$rc" -ne 0 || -e "${failed_files[0]}" ]]; then
  echo "FAIL selfhost: see the failed rows above"
  exit 1
fi

read -r total_modules distinct_modules total_checked total_rejected total_outside < <(
  awk '{ n++; seen[$1]=1; c+=$2; r+=$3; outside+=$4 } END { print n+0, length(seen), c+0, r+0, outside+0 }' "$WORK/stats/"*.stat
)
echo "PASS selfhost: $total_modules runs ($distinct_modules distinct modules), $total_checked bindings checked (0 failed), $total_rejected mutated rejected, $total_outside of $((total_checked + total_outside)) bindings outside the subset"
