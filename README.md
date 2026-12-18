# dependent-core

[`dependent-core`](https://github.com/TharkunAB/dependent-core) contains an independent type-checking kernel for a fragment of Dependent GHC Core. The GitHub repository was previously named `dependent-haskell-core`. The kernel is written in Dependent Haskell (`-XDependentTypes`) for [TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc) (`dependent-haskell` branch).

Following the Lean4Lean architecture, this repository implements the typing rules, metatheory, and executable checker for GHC's dependent Core language inside Dependent Haskell. `dhcore-export` translates compiled Haskell modules into standalone binary `.ohs` artifacts. A GHC-free executable (`dhcore-check`) verifies those artifacts without linking `-package ghc`.

GHC's built-in `-dcore-lint` trusts `UnivCo` coercions (such as `unsafeCoerce` and `PluginProv` coercions) and cached interface metadata. An independent kernel provides a small, auditable verification boundary for real compiled modules.

See [docs/MANUAL.md](docs/MANUAL.md) for the complete architecture, CLI reference, library overview, and verification guide.

## Capabilities

* **Dependent Core kernel (`src/DHCore/Dep/`, 387 modules):** Defines typing with unified Option A2 kinds and explicit runtime representations. The kernel proves progress, preservation, and type-erasure simulation for its own typing and reduction judgments. The coercion consistency results cover closed coercions and open coercions in coercion-free contexts. The erasure development includes lazy existential progress, two-way call-by-need adequacy, and soundness for assumption-free checked module environments. Import tests compare supported GHC Core cases against the checked artifacts.
* **Coercions, regularity, and raw scoping:** Includes irreducible kind coercions (`KCoKind`) and explicit endpoint kinds on `TCoArr` and `SEq`. Raw scoping adapts Pico C.12 to the kernel judgments. Coercion endpoint regularity holds in the relevance-adjusted context. The C.62 part 2 result uses an almost-devoid coercion witness. See the [theorem correspondence](NOTES.md#appendix-c-theorem-mapping-slice-11d).
* **Machine primitives, unboxed aggregates, and `State#`:** Models 16 primitive literal types and supports a set of 172 pure GHC primops (41 unary and 131 binary). The kernel also models unboxed tuples and sums and selected `State#` token flow. The importer rejects unsupported forms such as partial division, unchecked shifts, floating-point arithmetic, SIMD vectors, and unsupported type-family representations.
* **Logical soundness, graded linearity, and adjoint mode checking:** `DHCore.Dep.Logical` proves normalization and logical consistency for a stratified predicative fragment with structural recursion. `DHCore.Dep.Sized` adds sized inductive recursion and guarded corecursion. `DHCore.Dep.SystemDE` formalizes mode separation and scoped equality reflection. `DHCore.Dep.Linear` checks graded multiplicities (`TMultiplicity`, `SubMultCo`, `--check-linear`). `DHCore.Dep.Adjoint` composes mode checking and graded usage checking into one product-mode pass (`AdjointOk`).
* **Function extensionality semantic model (`src/DHCore/Dep/FunExt/`, 17 modules):** Mechanizes logical relations for fragment F, with closed corollaries under the stated ground declarations for empty, Bool, and Nat. The standalone `funExtSemStep` theorem uses a checked pointwise witness. The ordinary kernel checker rejects raw `CoFunExt`.
* **Binary `.ohs` v26 artifacts and `.dhs` surface syntax:** `dhcore-export` emits hash-consed `.ohs` v26 files with per-item ABI hashes. `dhcore-check` verifies single-module and multi-module closures (`--dep`, `-I`, `-i`, `--bundle`, `--entry`, `--check-linear`, `--check-declared-premises`) without linking `-package ghc`. `dhcore-surface` parses `.dhs` inside the kernel, renders supported `.ohs` artifacts as `.dhs` (`--from-ohs`), and emits standalone Haskell (`--emit-hs`).
* **GHC-free combinator execution and proof certificates (`dhcore-comb`):** Compiles supported terms in checked `.ohs` closures to MicroHs `.comb` (`v8.4`), Tromp Binary Lambda Calculus (`blc`, `blc-opt`), four pure-beta one-point bases (`zeta`, `kappa`, Rosser `rho`, Barker `iota`), Gödel System T (`system-t`), flat DAG Edinburgh LF certificates (`lf`), and contextual proof-carrying superoptimization (`--superopt`). See [combinators.md](combinators.md).
* **Self-hosting:** `scripts/import-selfhost.sh` imports bindings from `dependent-libraries` and `DHCore.Dep.*`, rechecks artifacts, and tests mutation rejection. Use the full gate to check the current checkout.
* **Companion verified libraries (`dhcore-lib/` and `dependent-math`):**
  * `dhcore-lib/` (16 modules, zero `DHCore.*` imports) provides verified dependent transformers (`Data.Transformer.*`: length-indexed `DRASP`, forward Tracr compilation and lossless decompilation, `LoopedDRASP` and `LoopedTProgram`, orthogonal-key DeltaNet fast-weight RAM, hybrid `DeltaLoopedTP`, and a GoI/interaction-net virtual machine), dependent adjoint session types (`Data.Session.Dependent`), and finite two-endpoint choreographies with a checked projection step and progress at well-typed projected states (`Data.Choreo.Dependent`).
  * [dependent-math](https://github.com/TharkunAB/dependent-libraries) (`>= 0.5.1.0`) provides the canonical upstream combinatory algebra, Geometry of Interaction and Lafont interaction combinators (`Data.Algebra.Combinatory.GoI.*`), realizability and tripos/topos modules, and Adjoint Logic Layers 1 through 5 (`Data.Logic.Adjoint.*`).
* **Plain System F kernel (`src/DHCore/`, 10 modules):** A compact System F + algebraic datatypes kernel with sound-and-complete synthesis, progress, preservation, and its own Core importer (`importer/Main.hs`).

## Tools and formats

```text
                    dhcore-export (links -package ghc)
       .hs ───────────────────────────────────────────────────▶ .ohs (v26)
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
| `dhcore-export` | `.hs` (+ `--dep`, `-I`, `-package-db`, `-package`) | `.ohs` (v26) | Yes |
| `dhcore-check` | `.ohs` (+ `--dep`, `-I`, `-i`, `--check-linear`, `--check-declared-premises`) | checked or bundled `.ohs` | No |
| `dhcore-surface` | `.dhs` or `.ohs` (`--from-ohs`) | verified `.ohs`, `.dhs`, or `.hs` (`--emit-hs`) | No |
| `dhcore-comb` | verified `.ohs` (+ `--cert=...`, `--superopt`, `--verified`) | `.comb`, JSON, `blc`, `blc-opt`, `zeta`/`kappa`/`rho`/`iota`, `lf` | No |
| `dhcore-import-dep` | `.hs` (single-process export + check driver) | verification report (+ optional `--emit-ohs`) | Yes |

## Quick start

Use a `ghc` binary from the `dependent-haskell` branch of [TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc). Clone this repository and [TharkunAB/dependent-libraries](https://github.com/TharkunAB/dependent-libraries) into the same parent directory.

```sh
git clone https://github.com/TharkunAB/dependent-libraries.git
git clone https://github.com/TharkunAB/dependent-core.git
cd dependent-core
export DHCORE_GHC=/path/to/dependent-ghc/_build/stage1/bin/ghc
```

The commands below use the sibling library sources by default. Override paths with `DEPENDENT_BASE`, `DEPENDENT_MATH`, and `DEPENDENT_TRANSFORMERS`, or use an installed package database with `DHCORE_PACKAGE_DB`. For Cabal clients, see [migrating from `dhcore-lib`](docs/MANUAL.md#migrating-from-dhcore-lib).

```sh
# Full verification gate: -O0 and -O2 builds with Core/STG lint, kernel tests,
# compile-time checks, host tools, .ohs/.dhs round-trips, combinators,
# negative controls, TyVarTrap audit, and 91-run self-hosting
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

# Run the 91-run self-hosting suite
scripts/import-selfhost.sh
```

### Preview and recheck one module

```sh
scripts/dev-import.sh preview importer/examples/OpaqueDependency.hs
scripts/dev-import.sh watch importer/examples/OpaqueDependency.hs
```

`preview` translates the input and reports provisional assumption names.
It skips the kernel checks on the target and linked rows. The loader still
checks installed terms when you supply `--installed-proof-dir`.

`watch` starts with a full check of the target and its supplied proofs.
After each `READY`, edit the source and enter `check`, `preview` or `quit`.
Each request reloads the input. A check can reuse results from the last
successful check in this process. A preview never updates that cache.
An error keeps the previous cache. Only a successful check clears the
error for the exit status. For a batch job, pipe commands to the script.

```sh
printf 'preview\ncheck\nquit\n' | scripts/dev-import.sh watch importer/examples/OpaqueDependency.hs
```

A check can reuse a verified scope after you reorder independent
definitions. If the previous order puts a use before its definition,
the checker keeps the new order. For an opaque definition, only its type
enters the scope. If you edit its body at the same type, the checker
rechecks that definition and its direct and indirect users. A change to
the type or a transparent equation requires new checks from that row on.

If upstream proofs change order, the current files must also link in
the previous order and reproduce the previous declarations and bodies.
If declaration numbers move, the checker validates the fresh signature.
It matches declarations by key and updates references in the target
types and bodies. Applying a mutation before or after this renumbering
must give the same result. If the match fails, or if the signature has
registered families and its numbers move, the checker starts from scratch.
Reports follow the current translation. The checker recomputes assumption
roots, so a reused result can show a new slot number.

The first invocation builds the development tool at `-O2`. Later
invocations use GHC's recompilation check. Input profiles default to
`-O0`. Use a separate `DHCORE_BUILD_DIR` for concurrent runs. To seed an
empty tool cache, set `previous` to a completed build with the same GHC,
library sources and flags. Copy its objects without the other executable's
`Main`. Omit this step if the inputs differ.

```sh
cache=$(scripts/dev-import.sh --print-cache)
mkdir -p "$cache/O2"
rsync -a --exclude '/Main.*' "$previous/O2/" "$cache/O2/"
```

For `Step`, use the matching `-O0` Thinning and Syntax proofs with their
installed term proofs and pins. Set `thinning` and `syntax` to the two
proof directories. Reissue proofs after editing a provider. The importer
checks exported names for missing rows. It cannot detect a changed body
with the same type. See [Note on stale artifacts](importer/DHCoreHost/GhcExport.hs).

```sh
scripts/dev-import.sh preview -O0 \
  --dep "$thinning/Data.List.Thinning.Dependent.ohs" \
  --dep "$syntax/DHCore.Dep.Syntax.ohs" --installed-proof-dir "$syntax" \
  --baseline "$previous/import-selfhost/logs/070.log" \
  --overlay "$links" --overlay "$assumptions" src/DHCore/Dep/Step.hs
```

The comparison flags are optional. Use a matching verified
`--show-assumptions` log for `--baseline`. Each `--overlay` takes a tab-separated
table such as `links.tsv` or `assumptions.tsv` from that run. It replaces
only this module and profile, then counts distinct module and assumption
name pairs across the table. Slot renumbering does not change the count.

Use only reports that end in `SUMMARY`. `DEV-ROOTS` counts the distinct
assumptions used by the module. `ADDED` and `REMOVED` identify caller and
assumption pairs. Inspect `UNAVAILABLE` first. A missing caller can reduce
the count without discharging any proof. These commands do not publish
artifacts. Run the full gate for verification.

### Kernel feedback at `-O0`

```sh
scripts/check.sh kernel
```

This runs the `-O0` kernel, FunExt and primitive operation tests with Core and
STG lint, the compile-time checks and both pointwise examples. The build reuses
one `O0` object directory. Use `scripts/check.sh full` for release qualification,
including `-O2`, importer checks and self-hosting.

### Property tests

The optional property suite compares checked Boolean programs with an independent
interpreter. It runs the compiled MicroHs combinators and the serialized,
superoptimized BLC. The suite also checks which CLI modes accept a primitive
literal case. It enforces coverage for both Boolean results, ordinary cases,
let bindings, lambda applications and pair elimination. It also compares host
combinators and BLC to the source interpreter and runtime erasure for unboxed
sums of arity two to five, including nested payload captures and each arity's
last constructor.

The machine primitive properties compare 41 unary and 131 binary operations
with an independent integer and rational reference at both modeled target
widths. A smaller native check runs at the actual GHC word width.
The separate recognizer tests exercise rejection of unsupported operations,
including division, unchecked shifts, `chr#`, floating arithmetic and IO.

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

# 1. Export GHC Core to a binary .ohs v26 artifact
_build/dhcore-export "$LIBDIR" _build/out 2 importer/examples/DepTag.hs DepTag.ohs

# 2. Verify the artifact and reject mutations without linking -package ghc
_build/dhcore-check --show-assumptions --write-checked DepTag.checked.ohs DepTag.ohs both

# 3. Round-trip the example through .dhs without GHC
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
