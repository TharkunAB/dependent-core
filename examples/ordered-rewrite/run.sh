#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/../checked-example.sh"
mode=${2:-comb}
case $mode in
    comb|inet) ;;
    *) echo "Choose comb or inet." >&2; exit 1 ;;
esac
lower "$out/ordered" "$here/Ordered.hs" normalize
host_compile "$here/Fixture.hs" Fixture
host_compile "$here/Replay.hs" replay
host_link replay "$out/host/Fixture.o"
timeout 180 "$out/replay" "$mode" "$out/ordered/reachable.ohs" "$out/ordered/checked.comb" +RTS -M1400M -K32M -RTS
