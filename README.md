# dependent-haskell-core

`dependent-haskell-core` is an independently verified type-checking kernel for Dependent GHC Core. The kernel is written in Dependent Haskell (`-XDependentTypes`) for [TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc) (`dependent-haskell` branch).

Following the Lean4Lean architecture, this repository implements the typing rules, metatheory, and executable checker for GHC's dependent Core language inside Dependent Haskell. `dhcore-export` translates compiled Haskell modules into standalone binary `.ohs` artifacts. A GHC-free executable (`dhcore-check`) verifies those artifacts without linking `-package ghc`.

GHC's built-in `-dcore-lint` trusts `UnivCo` coercions (such as `unsafeCoerce` and `PluginProv` coercions) and cached interface metadata. An independent kernel provides a small, auditable verification boundary for real compiled modules.

See [docs/MANUAL.md](docs/MANUAL.md) for the complete architecture, CLI reference, library overview, and verification guide.

## Capabilities

* **Verified Dependent Core kernel (`src/DHCore/Dep/`, 386 modules):** Formalizes Dependent GHC Core with unified Option A2 kinds (`KTy KTyClass Ty`, `KFun`, `KCoFun`) and representation heads (`TTypeHead` for `TYPE r` and `CONSTRAINT r`), `RuntimeRep` and `Levity` algebra, `IsConcreteRep` binder checks, and homogeneous representation-head enforcement on casts. Proves progress, preservation, closed and open coercion consistency (`DHCore.Dep.Complete`), forward and converse erasure (`DHCore.Dep.EraseThm`), lazy existential progress across all 17 evaluation contexts (`DHCore.Dep.ScopedSelector`), two-way call-by-need adequacy (`DHCore.Dep.EraseThm.CallByNeed`), and closed module-environment soundness (`DHCore.Dep.Env`).
* **Coercions, regularity, and full raw scoping:** Includes irreducible kind coercions (`KCoKind`), explicit endpoint kinds on `TCoArr` and `SEq`, full raw scoping across all seven judgments (Lemma C.12), unconditional kind and proposition regularity (Lemmas C.43, C.44, and C.89), and unconditional kind-joinability completeness (Lemma C.62 part 2).
* **Machine primitives, unboxed aggregates, and `State#`:** Models all 16 primitive types (`Int#`, `Char#`, `Word#`, `Float#`, `Double#`, `ByteArray#`, `Unit#`, `Addr#`, `Int8#`..`Int64#`, `Word8#`..`Word64#`), all 172 total pure GHC primops (`41` unary `PrimOp1` and `131` binary `PrimOp2` in `DHCore.Dep.Prim.Ops`), unboxed tuples and sums (`TUnboxedTuple`, `TUnboxedSum`, `EUTuple`, `ECaseUTuple`, `EUSum`, `ECaseUSum`), and `State#` (`TStatePrim`, `StateReturn`, `SequentialIO`). Partial operations, unchecked shifts, floating-point arithmetic, SIMD vectors, and type-family representations fail closed.
* **Logical soundness, graded linearity, and adjoint mode checking:** `DHCore.Dep.Logical` proves normalization and logical consistency for a stratified predicative fragment with structural recursion. `DHCore.Dep.Sized` adds sized inductive recursion and guarded corecursion. `DHCore.Dep.SystemDE` formalizes mode separation and scoped equality reflection. `DHCore.Dep.Linear` checks graded multiplicities (`TMultiplicity`, `SubMultCo`, `--check-linear`). `DHCore.Dep.Adjoint` composes mode checking and graded usage checking into one product-mode pass (`AdjointOk`).
* **Function extensionality semantic model (`src/DHCore/Dep/FunExt/`, 17 modules):** Mechanizes a consistency-free logical-relations model (`T-sem`) for fragment F of function extensionality, including apartness refutation, open fixed-point unfolding, and the standalone `funExtSemStep` bridge (`test/FunExtModel.hs`).
* **Binary `.ohs` v25 artifacts and lossless `.dhs` surface syntax:** `dhcore-export` emits hash-consed `.ohs` v25 files with per-item ABI hashes. `dhcore-check` verifies single-module and multi-module closures (`--dep`, `-I`, `-i`, `--bundle`, `--entry`, `--check-linear`, `--check-declared-premises`) without linking `-package ghc`. `dhcore-surface` parses `.dhs` inside the kernel, converts `.ohs` to lossless `.dhs` (`--from-ohs`), and emits standalone Haskell (`--emit-hs`).
* **GHC-free combinator execution and proof certificates (`dhcore-comb`):** Compiles verified `.ohs` closures to MicroHs `.comb` (`v8.4`), Tromp Binary Lambda Calculus (`blc`, `blc-opt`), four pure-beta one-point bases (`zeta`, `kappa`, Rosser `rho`, Barker `iota`), Gödel System T (`system-t`), flat DAG Edinburgh LF certificates (`lf`), and contextual proof-carrying superoptimization (`--superopt`). See [combinators.md](combinators.md).
* **Real-world self-hosting:** `scripts/import-selfhost.sh` runs 90 checks across `dependent-libraries` and the `DHCore.Dep.*` kernel modules with mutation rejection and zero failed bindings.
* **Companion verified libraries (`dhcore-lib/` and `dependent-math`):**
  * `dhcore-lib/` (16 modules, zero `DHCore.*` imports) provides verified dependent transformers (`Data.Transformer.*`: length-indexed `DRASP`, forward Tracr compilation and lossless decompilation, `LoopedDRASP` and `LoopedTProgram`, orthogonal-key DeltaNet fast-weight RAM, hybrid `DeltaLoopedTP`, and a GoI/interaction-net virtual machine), dependent adjoint session types (`Data.Session.Dependent`), and deadlock-free dependent choreographies (`Data.Choreo.Dependent`).
  * [dependent-math](https://github.com/TharkunAB/dependent-libraries) (`>= 0.5.1.0`) provides the canonical upstream combinatory algebra, Geometry of Interaction and Lafont interaction combinators (`Data.Algebra.Combinatory.GoI.*`), realizability and tripos/topos modules, and Adjoint Logic Layers 1 through 5 (`Data.Logic.Adjoint.*`).
* **Plain System F kernel (`src/DHCore/`, 10 modules):** A compact System F + algebraic datatypes kernel with sound-and-complete synthesis, progress, preservation, and its own Core importer (`importer/Main.hs`).

## Tools and formats

```text
                    dhcore-export (links -package ghc)
       .hs ───────────────────────────────────────────────────▶ .ohs (v25)
        ▲                                                      ▲  │  │
        │                                  dhcore-surface      │  │  │ dhcore-check
        │ dhcore-surface --emit-hs        (GHC-free, verified) │  │  │ (GHC-free)
        │ (GHC-free)                      ┌────────────────────┘  │  ▼
        │                                 │  dhcore-surface       │ checked / bundled
        │                                 │  --from-ohs           │ .ohs
       .dhs ◀─────────────────────────────┴───────────────────────┘  │
                                                                     │ dhcore-comb --cert=...
                                                                     │ (GHC-free)
                                                                     ▼
                                                          MicroHs .comb (v8.4),
                                                          Tromp BLC / BLC-opt,
                                                          ζ / κ / ρ / ι, LF DAG
```

| Tool | Inputs | Outputs | Links `-package ghc`? |
| :--- | :--- | :--- | :--- |
| `dhcore-export` | `.hs` (+ `--dep`, `-I`, `-package-db`, `-package`) | `.ohs` (v25) | Yes |
| `dhcore-check` | `.ohs` (+ `--dep`, `-I`, `-i`, `--check-linear`, `--check-declared-premises`) | checked or bundled `.ohs` | No |
| `dhcore-surface` | `.dhs` or `.ohs` (`--from-ohs`) | verified `.ohs`, `.dhs`, or `.hs` (`--emit-hs`) | No |
| `dhcore-comb` | verified `.ohs` (+ `--cert=...`, `--superopt`, `--verified`) | `.comb`, JSON, `blc`, `blc-opt`, `zeta`/`kappa`/`rho`/`iota`, `lf` | No |
| `dhcore-import-dep` | `.hs` (single-process export + check driver) | verification report (+ optional `--emit-ohs`) | Yes |

## Quick start

Set `DHCORE_GHC` to a `ghc` binary built from [TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc) (`dependent-haskell` branch). By default, `scripts/ghc.sh` expects [TharkunAB/dependent-libraries](https://github.com/TharkunAB/dependent-libraries) (`dependent-math >= 0.5.1.0`) next to this checkout. Override paths with `DEPENDENT_BASE`, `DEPENDENT_MATH`, and `DEPENDENT_TRANSFORMERS`, or use an installed package database with `DHCORE_PACKAGE_DB`.

```sh
# Full verification gate: -O0 and -O2 builds with Core/STG lint, kernel tests,
# compile-time checks, host tools, .ohs/.dhs round-trips, combinators,
# negative controls, TyVarTrap audit, and 90-run self-hosting
scripts/check.sh full

# Fast -O0 verification suite
scripts/check.sh fast

# Strict compiler-checked totality audit across kernel and dhcore-lib modules
# (requires 100.00% total, 0 unknown, 0 partial, 0 assumed)
runhaskell -package-env=- scripts/check-totality.hs --strict

# Run the standalone FunExt semantic model test suite
scripts/ghc.sh O0 --make -O0 -dcore-lint -dstg-lint -rtsopts \
  -main-is FunExtModel test/FunExtModel.hs -o _build/fun-ext-model
_build/fun-ext-model +RTS -M1G -RTS

# Check one Dependent Haskell module with mutation controls
scripts/import-dep.sh importer/examples/DepTag.hs 0 2

# Run the 90-run self-hosting suite
scripts/import-selfhost.sh
```

### Kernel feedback at `-O0`

Run these commands from the repository root with the sibling source paths
configured as above. The three builds share the same `O0` object directory.
This subset runs the kernel, FunExt and primitive operation tests with Core and
STG lint and compiles the three compile-time checks. Use `scripts/check.sh full`
for release qualification, including `-O2`, importer checks and self-hosting.

```sh
export DHCORE_BUILD_DIR=${DHCORE_BUILD_DIR:-"$PWD/_build"}
unset DHCORE_PACKAGE_DB
scripts/ghc.sh O0 --make -O0 -dynamic-too -dcore-lint -dstg-lint -rtsopts \
  test/Main.hs src/DHCore/Lemmas.hs \
  src/DHCore/Dep/Logical/MobileEnum.hs src/DHCore/Dep/Logical/MapNullObservation.hs \
  src/DHCore/Dep/Logical/UnitWorker.hs src/DHCore/Dep/Logical/ValidateMap.hs \
  src/DHCore/Dep/Logical/ValidateRows.hs src/DHCore/Dep/Logical/SequenceOrder.hs \
  src/DHCore/Dep/Prim/StateReturn.hs src/DHCore/Dep/Prim/SequentialIO.hs \
  -o "$DHCORE_BUILD_DIR/quick-kernel"
timeout 30 "$DHCORE_BUILD_DIR/quick-kernel" +RTS -M1G -RTS
scripts/ghc.sh O0 --make -O0 -dynamic-too -dcore-lint -dstg-lint -rtsopts \
  test/DepPrimOps.hs -o "$DHCORE_BUILD_DIR/quick-prim-ops"
timeout 30 "$DHCORE_BUILD_DIR/quick-prim-ops" +RTS -M1G -RTS
scripts/ghc.sh O0 --make -O0 -dynamic-too \
  test/CompileTime.hs test/FamilySelect.hs test/FunExtObservation.hs
```

### Property tests

The optional property suite compares checked Boolean programs with an independent
interpreter. It runs the compiled MicroHs combinators and the serialized,
superoptimized BLC. The suite also checks which CLI modes accept a primitive
literal case. It enforces coverage for both Boolean results, ordinary cases,
let bindings, lambda applications and pair elimination.

The test packages must use the same compiler as the kernel. If you already
have a package database with `tasty` and `tasty-quickcheck`, set
`DHCORE_PROPERTY_PACKAGE_DB` to that database. Otherwise, export
`DHCORE_GHC` and install the pinned versions into a separate Cabal store.
Run `cabal update` first if you need to refresh the Hackage index.

```sh
test_store=$(mktemp -d)
cabal --store-dir="$test_store" install --ignore-project \
  --with-compiler="$DHCORE_GHC" --lib --package-env "$test_store/environment" \
  tasty-1.5.5 tasty-quickcheck-0.11.1 QuickCheck-2.19.0.0
test_db=$(find "$test_store" -type d -name package.db -print -quit)
test -n "$test_db"
DHCORE_PROPERTY_PACKAGE_DB="$test_db" \
  scripts/check-properties.sh O2 --quickcheck-replay=1605
```

The runner uses the kernel build directory selected by `DHCORE_BUILD_DIR`.
Use `O0` or `O2` to select the build, and pass `--quickcheck-replay` to
repeat a seed. Keep the Cabal store if you want to reuse its test packages.

Running the decoupled `.ohs`, `.dhs`, and combinator pipeline directly after building the host tools:

```sh
LIBDIR="$("$DHCORE_GHC" --print-libdir)"

# 1. Export GHC Core to a binary .ohs v25 artifact
_build/dhcore-export "$LIBDIR" _build/out 2 importer/examples/DepTag.hs DepTag.ohs

# 2. Verify the artifact and reject mutations without linking -package ghc
_build/dhcore-check --show-assumptions --write-checked DepTag.checked.ohs DepTag.ohs both

# 3. Round-trip .ohs to lossless .dhs and back without GHC
_build/dhcore-surface --from-ohs DepTag.checked.ohs -o DepTag.dhs
_build/dhcore-surface DepTag.dhs -o DepTag.rt.ohs
_build/dhcore-check DepTag.rt.ohs plain

# 4. Lower a verified binding to Tromp BLC-opt or inspect resource tiers
_build/dhcore-comb --verified --cert=blc-opt --entry deepTwo DepTag.checked.ohs
_build/dhcore-comb --verified --cert=auto --entry deepTwo DepTag.checked.ohs
```

## Documentation map

* [docs/MANUAL.md](docs/MANUAL.md) — full architecture, Dependent Core specification summary, CLI reference, libraries, and verification guide.
* [combinators.md](combinators.md) — call-by-need adequacy, multi-module `.ohs` linking, MicroHs `.comb`, Tromp BLC, the `zeta`/`kappa`/`rho`/`iota` combinator square, System T, proof-carrying superoptimization, and flat DAG LF certificates.
* [GOALS.md](GOALS.md) — completed and open project goals.
* [PLAN.md](PLAN.md) — slice-by-slice specification, checkpoints, and remaining proof obligations.
* [NOTES.md](NOTES.md) — detailed design notes, projection boundaries, and differences from Eisenberg's Pico thesis.
* [HANDOFF.md](HANDOFF.md) — operational status and verification notes.
* [repros/](repros/) — standalone compiler reproducers found during kernel development.
