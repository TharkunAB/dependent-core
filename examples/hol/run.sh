#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/../checked-example.sh"
: "${LIBRARIES:?set LIBRARIES to the dependent-libraries Git checkout}"
: "${CFTA:?set CFTA to the CFTA Git checkout}"
: "${REF_GHC:?set REF_GHC to a stock GHC for CFTA}"
mode=${2:-cpu}
case $mode in
    cpu|cuda) ;;
    *) echo "Choose cpu or cuda." >&2; exit 1 ;;
esac
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
provider=Data/Logic/Adjoint/HOL/Dependent
cfta_ref=7c34a45e413f31f5b1631a2344e33ffe50aa4feb
git -C "$CFTA" archive "$cfta_ref" cfta | tar -xf - -C "$out"
mapfile -t extensions < <(awk '
    /^  default-extensions:/ { active=1; next }
    active && /^    [[:alpha:]]+$/ { print "-X" $1; next }
    active { exit }
' "$out/cfta/cfta.cabal")
ref_db=()
if [[ -n ${REF_DB:-} ]]; then ref_db+=(-package-db "$REF_DB"); fi
ref_pkgs=(-package text -package hashable -package unordered-containers)
if [[ -n ${REF_TEXT:-} || -n ${REF_HASHABLE:-} || -n ${REF_UNORDERED:-} ]]; then
    ref_pkgs=(-package-id "${REF_TEXT:?set all three reference unit IDs}" -package-id "${REF_HASHABLE:?set all three reference unit IDs}" -package-id "${REF_UNORDERED:?set all three reference unit IDs}")
fi
"$REF_GHC" --make -v0 -O0 -rtsopts -package-env - -no-user-package-db "${ref_db[@]}" \
    -hide-all-packages -package base -package array -package containers -package mtl -package transformers \
    "${ref_pkgs[@]}" -i -i"$out/cfta/src" "${extensions[@]}" \
    -outputdir "$out/cfta-objects" "$here/Gta.hs" -o "$out/gta"
timeout 20 "$out/gta" +RTS -M512M -RTS > "$out/gta.rows"
timeout 20 "$out/gta" changed-scope +RTS -M512M -RTS > "$out/gta.narrow"

host_compile "$here/Inputs.hs" Inputs
for observer in RankReplay ResidualReplay RankCUDA; do
    host_compile "$here/$observer.hs" "$observer"
    host_link "$observer" "$out/host/Inputs.o"
done

# Change the two witness lifts and the literal proof indices together.
# The historical provider performs an additional shift at the binder.
historical_lift() {
    sed -i -e 's/^liftWitness V0 = V1/liftWitness V0 = V2/' -e 's/^liftWitness V1 = V2/liftWitness V1 = V3/' "$src/FiniteHol.hs"
    sed -i -e 's/^liftWitness False = I1/liftWitness False = I2/' -e 's/^liftWitness True = I2/liftWitness True = I3/' "$src/Residual.hs"
    sed -i -e 's/(substLinTerm (\.\.))/(shiftLinTerm (..), substLinTerm (..))/' \
        -e 's/(Succ Zero) (denote w)/(Succ Zero) (shiftLinTerm Zero (denote w))/' "$src/FiniteBridge.hs"
    sed -i -e 's/WitV0 LitV1 = LitV1/WitV0 LitV1 = LitV2/' -e 's/WitV1 LitV1 = LitV2/WitV1 LitV1 = LitV3/' "$src/RankedProof.hs"
    sed -i 's/:~: True/:~: False/' "$src/WrongResidual.hs"
}

# Hide the installed HOL module. Require the exact home interface even for
# rejected controls so a package lookup cannot change the comparison.
check_proof() {
    local m=$1 verdict=$2 rc=0
    "$GHC" -c "${packages[@]}" "${options[@]}" -i -i"$obj" -v3 -ddump-if-trace "$src/$m.hs" > "$run/$m.log" 2>&1 || rc=$?
    grep -Fxq "readIFace $obj/$provider.hi" "$run/$m.log"
    if [[ $verdict == reject ]]; then
        [[ $rc == 1 ]]
        grep -Fq GHC-83865 "$run/$m.log"
    else
        [[ $rc == 0 ]]
        "$GHC" --show-iface "$obj/$m.hi" > "$run/$m.iface"
        awk -v binding="$verdict" '
            index($0, "  " binding " ::") == 1 { found = 1; next }
            found && /^  Totality: total$/ { total = 1; exit }
            found && /^[0-9a-f]+$/ { exit }
            END { exit !total }
        ' "$run/$m.iface"
    fi
    echo "$v $m $verdict"
}

python3 "$here/oracle.py" "$out"
for v in old fixed; do
    run=$out/$v-O0
    src=$run/src
    obj=$run/obj
    mkdir -p "$src/$(dirname "$provider")" "$obj"
    cp "$here"/*.hs "$src/"
    ref=7ca8b769de2b6a44954ea7ad42e81f01c42e428b
    wrong=LitV2
    if [[ $v == old ]]; then
        ref=2af99924416d507cc1f62d03db529a1b70499485
        historical_lift
        wrong=LitV1
    fi
    git -C "$LIBRARIES" show "$ref:dependent-math/src/$provider.hs" > "$src/$provider.hs"
    sed -e 's/module RankedProof /module WrongRankedProof /' \
        -e "s/^residualLiteral WitV0 LitV1 = .*/residualLiteral WitV0 LitV1 = $wrong/" "$src/RankedProof.hs" > "$src/WrongRankedProof.hs"

    options=(-O0 -XGHC2024 -Wall -Werror -fwrite-totality -dcore-lint -dstg-lint -hidir "$obj" -odir "$obj")
    "$GHC" --make -v0 "${packages[@]}" -package dependent-math "${options[@]}" -i -i"$src" \
        -rtsopts "$src/Native.hs" -o "$run/native"
    timeout 10 "$run/native" source "$out/deck" +RTS -M512M -RTS > "$run/deck.actual"
    timeout 10 "$run/native" ranked +RTS -M512M -RTS > "$run/native.rows"
    timeout 10 "$run/native" residual +RTS -M512M -RTS > "$run/residual.rows"
    python3 "$here/oracle.py" "$out/deck" "$run/deck.actual" "$v"
    check_proof FiniteBridge termBridge
    check_proof FormulaBridge formulaBridge
    check_proof RankedProof rankedAgreement
    check_proof FormulaProof residualAgreement
    check_proof ObserverProof closureAgreement
    for m in WrongRankedProof WrongResidual WrongOperand; do check_proof "$m" reject; done
done
python3 "$here/verify.py" "$out"

for v in old fixed; do
    run=$out/$v-O0
    src=$run/src
    for test in rank atoms fused residual; do
        case $test in
            rank) entry=observeRank; module=Rank ;;
            atoms) entry=closesAtoms; module=RankedHOL ;;
            fused) entry=closesRanks; module=RankedHOL ;;
            residual) entry=closesSmall; module=Residual ;;
        esac
        path=$run/$test
        lower "$path" "$src/$module.hs" "$entry" "${db[@]}" -package dependent-base -i "$src"
        if [[ $test == residual ]]; then
            DGPU_DVM_MODE=thread timeout 75 "$out/ResidualReplay" "$mode" "$path/reachable.ohs" \
                "$path/checked.comb" "$run/residual.rows" +RTS -M1G -RTS
        else
            timeout 30 "$out/RankReplay" "$test" "$path/reachable.ohs" "$path/checked.comb" "$run/native.rows" +RTS -M1G -RTS
        fi
    done
done
if [[ $mode == cuda ]]; then
    for v in old fixed; do
        run=$out/$v-O0
        for channel in admission closure; do
            path=$run/fused
            if [[ $channel == admission ]]; then path=$run/rank; fi
            timeout 120 "$out/RankCUDA" "$channel" "$path/reachable.ohs" "$path/checked.comb" \
                "$run/native.rows" "$out/$v.$channel" +RTS -M1G -RTS > "$out/$v.$channel.log"
        done
    done
    python3 "$here/verify.py" "$out" cuda
fi
