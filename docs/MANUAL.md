# dependent-core manual

This manual describes the architecture, verified Dependent Core kernel, binary `.ohs` v26 format, `.dhs` surface language, CLI tools, self-hosting workflow, companion verified libraries, and verification gates of [`dependent-core`](https://github.com/TharkunAB/dependent-core).

## 1. Architecture and trust boundary

`dependent-core` separates untrusted GHC Core translation from independent kernel verification.

```text
  .hs source
     │
     ▼  dhcore-export (links -package ghc; outside the kernel TCB)
  module.ohs (hash-consed v26 binary IR)
     │
     ▼  dhcore-check (no -package ghc; ignores advisory on-disk flags)
  1. Checks WfSig sig from scratch
  2. Replays every binding into kernel CheckedEnv
  3. Optionally checks graded linearity, declared premises, or mutations
     │
     ├──▶ module.checked.ohs / module.bundle.ohs
     ├──▶ dhcore-surface --from-ohs ──▶ .dhs ──▶ --emit-hs .hs
     └──▶ dhcore-comb --verified    ──▶ .comb, BLC, ζ/κ/ρ/ι, LF DAG
```

### Trusted Computing Base (TCB)

* **Host compiler and totality checker:** Haskell is lazy and partial, so a derivation proves a judgment only when the value is total. The strict totality audit (`scripts/check-totality.hs --strict`) checks every kernel and `dhcore-lib` module. Runtime tests force derivations strictly through `DHCore.Dep.Force`.
* **Untrusted Core importer (`DHCore.DepImport`, `dhcore-export`):** Translation from GHC Core to `.ohs` sits outside the kernel TCB. A translation bug cannot make `dhcore-check` accept an ill-typed `.ohs` term. Semantic equivalence between GHC Core and the emitted `.ohs` IR is validated by differential tests and mutation rejection rather than a mechanized proof.
* **Signature precondition:** `HasType` assumes `WfSig sig`. Every checker entry point checks `WfSig sig` before checking bindings.
* **No `UnivCo` rule:** The kernel omits `UnivCo`. Non-phantom `UnivCo` coercions (including `unsafeCoerce` and `PluginProv`) fail closed even when GHC accepts them under `-dcore-lint`.

### Repository layout

| Path | Modules | Role |
| :--- | ---: | :--- |
| `src/DHCore/` | 10 | Plain System F + algebraic datatypes kernel (`synth`, progress, preservation) |
| `src/DHCore/Dep/` | 387 | Verified Dependent GHC Core kernel and metatheory |
| `dhcore-lib/src/` | 16 | Standalone non-math libraries (`Data.Transformer.*`, `Data.Session.Dependent`, `Data.Choreo.Dependent`; zero `DHCore.*` imports) |
| `importer/DHCoreHost/` | 26 | Host codec (`.ohs`), linking, mutation, surface emission, combinator/BLC/LF export |
| `importer/` | — | CLI executables (`DepExport`, `DepCheck`, `DepComb`, `DepSurfaceEmit`, `DepMain`, `Main`) and integration checks |
| `test/` | 96 | Kernel unit, metatheory, compile-time, and model test suites |

## 2. Verified Dependent Core kernel (`src/DHCore/Dep/`)

The Dependent Core kernel formalizes Dependent GHC Core following Eisenberg's Pico (2016), System DC (Weirich et al. 2017), and System DR (Weirich et al. 2019) in one de Bruijn namespace for type, term, and coercion variables.

### 2.1 Option A2 kinds, representation heads, and `RuntimeRep`

`DHCore.Dep.Syntax` and `DHCore.Dep.Typing` unify kinds under Option A2:

* **Unified `Kind`:** `KTy KTyClass Ty | KFun Ty Kind Kind | KCoFun Ty Ty Kind`, where `KTyClass = KClassSort | KClassVal Ty`.
* **Representation heads:** `TTypeHead SortTyCon Ty` represents `TYPE r` (`SortType`) and `CONSTRAINT r` (`SortConstraint`). Standard lifted types use the synonym `KType = KTy KClassSort TypeHeadLifted`, and value indices use `KVal a = KTy (KClassVal TypeHeadLifted) a`.
* **`RuntimeRep` and `Levity` algebra (`DHCore.Dep.Prim.RuntimeRep`):** Encodes `TRuntimeRep`, `TLevity`, `TRepBoxed`, `TRepScalar`, `TRepTuple`, `TRepSum`, and `TLevVal` (`LevLifted`, `LevUnlifted`).
* **Head-indexed arrows and representation discipline:** `TArr` carries explicit domain and codomain representation heads (`h1`, `h2`). Binders enforce concrete runtime representations (`IsConcreteRep`), and `ECast`/`ECastR` enforce matching representation heads across casts.

### 2.2 Coercions, regularity, and Appendix C metatheory

* **Coercion families:** Nominal coercions (`Co`), representational coercions (`RCo`), and kind coercions (`KCo`), including heterogeneous universal coercions (`CoAllD`, `RCoAllD`), expression binder congruences (`CoLam`..`CoAbsurd`), and irreducible kind coercions (`KCoKind Co`).
* **Endpoint kinding:** `TCoArr` and `SEq` carry explicit endpoint kinds (`k1`, `k2`).
* **Appendix C (`DHCore.Dep.AppendixC/`, 19 modules):** Mechanizes unconditional structural strengthening (C.11), raw scoping for the kernel judgments (adapted from C.12), kind and coercion endpoint regularity in the relevance-adjusted context (C.43 and C.44), and kind joinability for almost-devoid nominal coercions (C.62 part 2). The C.89 conclusion in the original context follows when `relCtx g :~: g`. The general original-context statement remains open. See [the theorem correspondence](../NOTES.md#appendix-c-theorem-mapping-slice-11d).
* **Type safety and erasure (`Complete`, `Preserve`, `Par`, `EraseThm`, `ScopedSelector`):** Proves two-polarity confluence (`ParNom`/`ParRep`), closed and coercion-free open coercion consistency, preservation, progress, forward and converse type-erasure simulation, multi-frame lazy existential progress across all 17 evaluation contexts, and two-way call-by-need adequacy.

### 2.3 Machine primitives, unboxed aggregates, and `State#`

`DHCore.Dep.Prim/` (9 modules) models GHC's pure machine-primitive layer inside the kernel:

* **16 primitive types:** `Int#`, `Char#`, `Word#`, `Float#`, `Double#`, `ByteArray#`, `Unit#`, `Addr#`, `Int8#`, `Int16#`, `Int32#`, `Int64#`, `Word8#`, `Word16#`, `Word32#`, and `Word64#`.
* **172 supported pure GHC primops (`DHCore.Dep.Prim.Ops`):** `41` unary operations (`PrimOp1`) and `131` binary operations (`PrimOp2`) covering exact wrapping integer arithmetic, bitwise operations, comparisons, narrowing and widening conversions, `ord#` and `Char#` comparisons, `Addr#` pointer-offset torsor operations, and IEEE-754 `Float#`/`Double#` total comparisons and bit-casts. `TestPrimOpsRecognize` verifies the exact bijection against GHC's `allThePrimOps` (`172` recognized, `1,439` rejected fail-closed) and compares selected `-O0` kernel evaluations with GHC `-O2` constant folding.
* **Unboxed tuples and sums:** `TUnboxedTuple`, `TUnboxedSum`, `EUTuple`, `ECaseUTuple`, `EUSum`, `ECaseUSum`, and their nominal/representational congruence coercions (`CoUTuple`, `CoUSum`, `RCoUTuple`, `RCoUSum`).
* **`State#` tokens:** `TStatePrim` models `State# s` (with `RealWorld` mapped to an empty abstract declaration in `DHCore.DepImport`), supporting `StateReturn` and `SequentialIO` verification.
* **Fail-closed exclusions:** Partial division and remainder, unchecked shifts, `chr#`, floating-point arithmetic, `addr2Int#`, SIMD `VecRep`, and type-family `RuntimeRep` expressions are rejected fail-closed.

### 2.4 Logical soundness, graded linearity, and adjoint modes

* **Logical fragment (`DHCore.Dep.Logical/`, 128 modules):** Proves normalization (typed small-step, erased call-by-name, and erased call-by-need) and logical consistency (`logicalConsistent`) for a two-level predicative fragment (`L0`/`L1`) with strictly positive algebraic datatypes, acyclic newtypes, and structural recursion (`LTyFixNat`, `LTyFixNatR`, `LTyFixData`).
* **Sized types (`DHCore.Dep.Sized/`, 6 modules):** Formalizes sized inductive recursion and guarded corecursion with finite-observation stream productivity.
* **System DE (`DHCore.Dep.SystemDE/`, 5 modules):** Formalizes logical/programmatic mode separation, scoped equality reflection, and tree induction.
* **Graded linearity (`DHCore.Dep.Linear/`, 19 modules):** Implements multiplicity types (`TMultiplicity`, `TMultOne`, `TMultMany`, `TMultMul`), directed `SubMultCo`/`ESubMult`, monomorphic CBN and call-by-need single-use preservation, typed call-by-need steps (`TypedNeed`), and polymorphic `HasType`-layered usage checking (`TypedUsageOk`, wired to `--check-linear`).
* **Adjoint mode certification (`DHCore.Dep.Adjoint/`, 2 modules):** `DHCore.Dep.Adjoint.Mode` instantiates `Data.Logic.Adjoint.Mode.Dependent` for termination (`TermMode`), linearity (`Mult`), relevance (`EvalMode`), substructural tiers (`Tier`), and their Cartesian product (`CoreMode`). `DHCore.Dep.Adjoint.Check` provides `AdjointOk` and single-pass `checkAdjointOk`, composing `ModeSideOk` and `TypedUsageOk`.

## 3. Binary `.ohs` v26 format and `.dhs` surface language

### 3.1 Binary `.ohs` v26 (`DHCoreHost.OHS`, `DHCoreHost.Link`)

* `ohsVersion = 26` stores hash-consed tables for signatures, Option A2 kinds and representation heads, the 16 modeled primitive types, the 172 supported primops, unboxed tuples/sums, `State#`, `KCoKind`, explicit `TCoArr`/`SEq` endpoint kinds, and named declarations and bindings.
* Each item carries an ABI hash. Multi-module linking supports `--dep`, `-I`/`-i` search paths, structural twin separation, cross-module `OhsTransparent` unfolding, and `--bundle` with `--entry` tree-shaking.
* Readers require version `26`. Re-export every module and its dependencies with the same version of the tools. A version 25 artifact lacks two fields on each directed arrow coercion.

The field order follows `TArr`. Both `SMCoOne` and `SMCoArr` store the
domain classifier and then the result classifier after the multiplicity.
Each classifier includes the sort and the runtime representation.
The kernel compares both fields with the heads of the corresponding
types. A representation mismatch rejects the coercion.

### 3.2 `.dhs` surface language (`DHCore.Dep.Surface/`, 8 modules)

`.dhs` is an explicit-delimiter surface syntax (`{ ... ; ... }`, `;`-terminated declarations, no layout rule, no user fixity) parsed inside the 100%-total kernel parser (`DHCore.Dep.Surface.Parse`) and elaborated soundly into `WfSig`, `CheckedDefs`, and `HasType`.

* **Round-trip:** `dhcore-surface --from-ohs` renders artifacts that use the supported binary syntax as `.dhs`. The exercises in `TestOhsLink` check representative render, elaborate, and replay cases. The surface renderer rejects some binary forms, including `MkIdxFamilyDecl` and `CoAppE`.
* **Target width:** Optional `@target 32;` or `@target 64;` records machine integer width.
* **Family equations:** Binders in a family equation name `_` captures from left to right. Promoted constructors in patterns use a quote (for example `('BLit 'True)`).
* **Haskell emission:** `dhcore-surface --emit-hs` erases Core coercions and emits standalone `-XDependentTypes` Haskell for native GHC compilation.

The renderer writes both classifiers for directed arrow coercions.
Use these forms when a variable's representation depends on a binder.
The optional mode defaults to `%P`.

```text
smOneHead [mode] matchability multiplicity domainHead resultHead domain result
smArrHead [mode] matchability multiplicity domainHead resultHead argumentCo resultCo
```

The argument coercion runs in the reverse direction. The result coercion
runs in the forward direction. The parser still accepts `smOne` and
`smArr`. These shorter forms recover heads from the operands where
possible and otherwise use the lifted type head. The kernel checks the
result in both forms.

## 4. CLI tools reference

Build the host tools via `scripts/check.sh` or directly with `scripts/ghc.sh`.

### `dhcore-export` (links `-package ghc`)

```sh
dhcore-export [--dep UPSTREAM.ohs ...] [--omit] [-I DIR ...] [-i DIR ...] \
  [-package-db PATH ...] [-package PKG ...] LIBDIR OUTDIR OPTLEVEL FILE OUT.ohs
```

Compiles `FILE` through the GHC API at `OPTLEVEL` (`0`, `1`, or `2`) with `-dcore-lint`, translates the supported Dependent Core subset via `DHCore.DepImport`, and writes a binary `.ohs` v26 file to `OUT.ohs`.

### `dhcore-check` (GHC-free)

```sh
dhcore-check [--dep UPSTREAM.ohs ...] [-I DIR ...] [-i DIR ...] \
  [--registry-ref FILE ...] [--registry-ref-dir DIR ...] \
  [--no-eval] [--check-linear] [--check-declared-premises] [--show-assumptions] \
  [--inspect] [--write-checked OUT.ohs] [--bundle OUT.ohs] [--entry NAME ...] \
  FILE.ohs [plain|mutate|both]
```

Links zero GHC libraries. Re-checks `WfSig` and every binding from scratch, ignoring any on-disk advisory check bit.

* `plain` checks the bindings and evaluates closed datatype values (disable evaluation with `--no-eval`).
* `mutate` / `both` injects typing and linearity mutations and verifies that the kernel rejects every mutated binding.
* `--check-linear` runs `DHCore.Dep.Linear.TypedUsage` across all checked bindings.
* `--check-declared-premises` checks unary and binary finite-result premises on verified linked rows.
* `--bundle OUT.ohs --entry NAME` writes a self-contained tree-shaken `.ohs` bundle.

### `dhcore-surface` (GHC-free)

```sh
dhcore-surface FILE.dhs -o OUT.ohs [--module NAME] [--entry NAME]
dhcore-surface --from-ohs FILE.ohs -o OUT.dhs
dhcore-surface --emit-hs FILE.dhs -o OUT.hs [--module NAME] [--entry NAME]
```

Parses `.dhs` inside the kernel, renders supported `.ohs` v26 terms as `.dhs`, or emits standalone `-XDependentTypes` Haskell.

### `dhcore-comb` (GHC-free)

```sh
dhcore-comb [--verified] [--superopt] \
  [--cert iota|blc|blc-opt|zeta|kappa|rho|system-t|hilbert|lf|auto|auto-tier|auto-size] \
  [--wrap raw|halt|total] [--dep UPSTREAM.ohs ...] [-I DIR ...] [-i DIR ...] \
  [--entry NAME] [--format comb|comb-print|json|iota|blc|blc-opt|bin|sexp|eval] \
  [--fuel N] [--list] [-o OUT] FILE.ohs
```

Compiles verified `.ohs` closures to MicroHs `.comb` (`v8.4`), Tromp `BLC` / `BLC-opt`, pure-beta one-point combinators (`zeta` linear `= 1`, `kappa` affine `<= 1`, Rosser `rho` relevant `>= 1`, Barker `iota` universal `>= 0`), Gödel System T (`system-t`), or flat DAG Edinburgh LF proof certificates (`lf`). Pass `--verified` for kernel-verified lowering and `--superopt` for contextual proof-carrying superoptimization (`DHCore.Dep.Superopt`). See [combinators.md](../combinators.md).

### `dhcore-import-dep` and `dhcore-import` (link `-package ghc`)

```sh
dhcore-import-dep [--dep UPSTREAM.ohs ...] [--installed-proof-dir DIR] \
  [--no-eval] [--check-linear] [--check-logical] [--show-assumptions] \
  [--emit-ohs OUT.ohs] [--publish-native-equation NAME ...] \
  [-I DIR ...] [-i DIR ...] [-package-db PATH ...] [-package PKG ...] \
  LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]

dhcore-import LIBDIR OUTDIR OPTLEVEL FILE [mutate]
```

`dhcore-import-dep` (`scripts/import-dep.sh`) exports and checks a Dependent Haskell module in one process. `dhcore-import` (`scripts/import.sh`) checks a module against the 10-module plain System F kernel (`src/DHCore/`).

## 5. Self-hosting the second kernel

`scripts/import-selfhost.sh` runs `dhcore-import-dep` 91 times on modules from `dependent-base`, `dependent-math`, `dependent-containers`, `dependent-transformers`, `dependent-mtl`, and the kernel. The kernel targets include `Syntax`, `Context`, `Roles`, `Step`, `Typing` and `Check`.

The checker compiled by GHC checks the types of translated bindings with `--no-eval`. The importer counts a binding outside the subset if it assumes only its type or skips the binding entirely. The translated code does not run the checker.

Row `090` imports the full `DHCore.Dep.Check` module at `-O1`. It requires at least 22 checked bindings. Eleven named helpers, including `fieldsOfCheck`, `findSlot` and `sizeSortOfKind`, must have no local assumptions and must reject mutations. The importer skips public entry points such as `synth`, `check` and `checkClosed`. This is partial self-hosting.

* Each run requires a minimum number of checked bindings and zero failures. The `both` profile also requires rejection of every injected mutation. The `omit` profile removes eligible pattern-match failures before translation to check omitted alternatives. It does not inject mutations.
* Provider staging exports checked `.ohs` artifacts for upstream modules (`Data.Vec.Dependent`, `Data.Tree.AVL.Dependent`, `Data.Map.Dependent`, `Data.Nat.Dependent`, `Data.Nat.Dependent.Properties`, `Data.List.Thinning.Dependent`, `DHCore.Dep.Syntax`) so downstream self-host runs verify against linked proofs.
* Installed proof directories (`--installed-proof-dir`) and native equation publication (`--publish-native-equation`) allow checking installed definitions that lack usable unfoldings while pinning exact fingerprints.
* Set `DHCORE_SELFHOST_JOBS` (default `4`) to control parallel worker lanes.

## 6. Function extensionality semantic model (`src/DHCore/Dep/FunExt/`)

`DHCore.Dep.FunExt.Fundamental` proves consistency, erased Bool and Nat canonicity, and coercion soundness for closed derivations in fragment F. The proof uses the semantic relation in place of the kernel's nominal completeness theorem.

* **`ClosedErase`, `IdxEq`, `World`, `TyEq`** define closing substitutions, observational equality at closed index kinds, coercion worlds, and semantic equality with apartness refutation.
* **`SemRel`** relates erased terms at `Empty`, `Bool`, `Nat`, nominal equality types, and the supported arrow types.
* **`Overlay` and `FixUnfold`** restrict logical applications to finite arguments. The ordinary and retained Peano recursors use programmatic induction hypotheses.
* **`funExtSemStep`** derives semantic equality of two logical functions from a checked pointwise witness over a ground datatype. This is a separate theorem. The ordinary kernel checker rejects raw `CoFunExt`.
* **`test/FunExtModel.hs`** runs seven assertions in the ordinary kernel test runner. Its empty-type and apartness refutations are checked during compilation.

## 7. Companion verified libraries

The shared math and logic modules live in [`dependent-math`](https://github.com/TharkunAB/dependent-libraries). The 16 modules in `dhcore-lib` cover transformers, session types, and choreographies.

### Migrating from `dhcore-lib`

For a Cabal component that imports a moved module, add `dependent-math >= 0.5.1.1 && < 0.6` to `build-depends`. Keep `dhcore-lib` if the component also imports one of its remaining modules. The moved modules retain their names, so ordinary imports can stay as written. For a package-qualified import, change the package name and keep `PackageImports` enabled.

```haskell
import "dependent-math" Data.Algebra.Combinatory.Term.Dependent
  (combTermIsCombinatoryAlgebra)
```

[The Dependent Haskell Hackage overlay](https://dh-hackage.tharkun.se/package/dependent-math-0.5.1.1/docs/) provides `0.5.1.1`. Version `0.5.0.0`, used by the PLFH browser bundle for GHC `12b7340f52`, omits four moved modules. They are `Data.Logic.Adjoint.Dual.Dependent`, `Data.Logic.Adjoint.HOL.Dependent`, `Data.Logic.Adjoint.Level.Dependent`, and `Data.Logic.Adjoint.NonComputable.Dependent`.

### 7.1 Geometry of Interaction and Lafont interaction nets (`dependent-math`)

`Data.Algebra.Combinatory.GoI.*` in `dependent-math` provides:

* **`GoI.Machine` and `GoI`:** Reversible Geometry of Interaction token machine and sound compilation of linear combinators.
* **`GoI.Exp` and `GoI.Exp.Machine`:** Exponential Geometry of Interaction with explicit box/copy tokens.
* **`GoI.INet.Syntax` and `GoI.INet`:** Lafont interaction combinators (`Gamma`, `Delta`, `Epsilon`), verified active-pair reduction, lock-free parallel confluence, and sound compilation of `I`, `B`, and `C`.

### 7.2 Dependent RASP, Tracr, Looped Transformers, and `DeltaLoopedTP` (`dhcore-lib`)

`dhcore-lib/src/Data/Transformer/` (14 modules) formalizes verified transformer programs in Dependent Haskell:

* **Core transformer semantics:** `Number`, `Classes`, `Attention`, `Forward`, `Agree`, `Compile`, `Decompile`, `Example`, and `Rasp`.
* **`Data.Transformer.RASP.Dependent`:** Length-indexed total RASP (`DRASP`) and lossless decompilation of discrete Transformer Programs.
* **`Data.Transformer.RASP.Tracr.Dependent`:** Verified forward Tracr-style compilation from `DRASP` to discrete Transformer Programs, bidirectional compile/decompile equivalence, length-polymorphic Dyck-1 verification, and two-layer induction-head associative recall.
* **`Data.Transformer.RASP.Looped.Dependent`:** Verified `LoopedDRASP` and `LoopedTProgram` with bidirectional compilation, adaptive fixed-point halting stability, length-polymorphic running-XOR parity beyond `AC0`, and a constant-weight GoI traced routing machine.
* **`Data.Transformer.RASP.VM.Dependent`:** Orthogonal-key DeltaNet recurrent fast-weight RAM, hybrid `DeltaLoopedTP`, and a certified analytical weight compiler for a general-graph GoI and Lafont interaction-combinator virtual machine.

### 7.3 Adjoint Logic Layers 1 through 5 (`dependent-math`)

`Data.Logic.Adjoint.*` in `dependent-math` provides five layered formalizations:

* **Layer 1 (`Mode`, `Sequent`, `NatDed`, `DependentLNL`, `Herbelin`):** Intuitionistic adjoint mode theories `(M, >=, sigma)` (including `lnlModeTheory`, `affineModeTheory`, `laxModeTheory`, `cbpvModeTheory`, and `prodModeTheory`), cut-admissible sequent calculus, natural deduction with soundness/completeness, dependent LNL, and Herbelin's LJT.
* **Layer 2 (`Dual`):** Involutive dual adjoint mode theories `(M, >=, dual, sigma)`, pairwise sequent compatibility, dual completion, forced single-conclusion shape, and mode-collapse proofs showing universe levels cannot be strict order gaps.
* **Layer 3 (`HOL`):** Three-mode classical HOL dual mode theory (`v >= c >= d`), Lafont critical-pair proof irrelevance, constructive value non-degeneracy, and mode sensitivity of Hilbert epsilon.
* **Layer 4 (`Level`):** Predicative universe-level join-semilattice (`LevelExpr`, `LevelLe`), canonical ACUI normal forms, decidable entailment, strict irreflexivity, and a stratified Tarski universe enforcing the Hook-Howe strong-Sigma boundary.
* **Layer 5 (`NonComputable`):** Four-mode `(soundness x executability)` lattice separating logical, programmatic, ghost, and opaque modes, plus the 5-mode dual ghost-doubling bridge to classical HOL.

### 7.4 Session types and choreographies (`dhcore-lib`)

* **`Data.Session.Dependent`** defines an involutive five-mode theory,
  value-indexed send and receive, choice, and mode shifts. It includes
  dual mode homomorphisms from linear adjoint logic and Ghost Doubling.
  `dualProgress` steps a paired configuration. `stepPreservesDual`
  extracts the continuation duality stored in its `StepRel`.
* **`Data.Choreo.Dependent`** projects finite choreographies to two
  endpoints, `CPU` and `GPU`. `stepMatched` pairs one selected source
  step with a projected step that has the same label, residual
  choreography, and length environment. The caller supplies the
  length environment at the declared depth. `choreoDeadlockFree`
  gives progress at well-typed projected states. `eppSoundStar`
  constructs one complete schedule. The static trace bridge proves
  duality for a shared length and branch choice. The pure linear GPU
  maps preserve vector length.

## 8. Verification workflows

### Environment variables

| Variable | Default | Purpose |
| :--- | :--- | :--- |
| `DHCORE_GHC` | `ghc` on `PATH` | Dependent GHC binary |
| `DHCORE_BUILD_DIR` | `_build` | Build output root (use an out-of-tree path for clean gates) |
| `DHCORE_JOBS` | `8` | Parallelism for `ghc --make` |
| `DHCORE_TEST_JOBS` | `8` | Parallel workers inside `scripts/check.sh` |
| `DHCORE_SELFHOST_JOBS` | `4` | Parallel lanes inside `scripts/import-selfhost.sh` |
| `DHCORE_PACKAGE_DB` | unset | Optional Cabal package DB instead of sibling source directories |
| `DEPENDENT_BASE` | `../dependent-libraries/dependent-base/src` | Path to `dependent-base` sources |
| `DEPENDENT_MATH` | `../dependent-libraries/dependent-math/src` | Path to `dependent-math` (`>= 0.5.1.0`) sources |
| `DEPENDENT_TRANSFORMERS` | `../dependent-libraries/dependent-transformers/src` | Path to `dependent-transformers` sources |
| `DHCORE_LIB` | `dhcore-lib/src` | Path to `dhcore-lib` sources |
| `MICROHS_EVAL_C` | unset | Optional path to MicroHs `eval.c` for external combinator execution |

### Standard commands

```sh
# 1. Full gate: -O0 and -O2 (-dcore-lint -dstg-lint), all kernel tests,
#    compile-time tests, host tools, .ohs v26 and .dhs round-trips,
#    combinators/BLC/LF, negative controls, TyVarTrap audit, 91-run self-host
scripts/check.sh full

# 2. Fast -O0 gate for development iteration
scripts/check.sh fast

# 3. Strict compiler-checked totality audit across src/DHCore/ and dhcore-lib/src/
#    Exits non-zero if unknown + partial + assumed > 0
runhaskell -package-env=- scripts/check-totality.hs --strict

# 4. Standalone binary-premise replay at -O0 and -O2
scripts/check-binary-premises.sh

# 5. Standalone FunExt semantic model suite
build_dir=${DHCORE_BUILD_DIR:-_build}
scripts/ghc.sh O0 --make -O0 -dcore-lint -dstg-lint -rtsopts \
  -main-is FunExtModel test/FunExtModel.hs -o "$build_dir/fun-ext-model"
"$build_dir/fun-ext-model" +RTS -M1G -RTS

# 6. Check dhcore-lib cabal formatting
cabal-gild --mode check dhcore-lib/dhcore-lib.cabal
```

## 9. Primary literature and references

* **Dependent Haskell Core and roles:** Richard A. Eisenberg, *Dependent Types in Haskell: Theory and Practice* (PhD thesis, University of Pennsylvania, 2016); Stephanie Weirich, Antoine Voizard, Pedro Henrique Azevedo de Amorim, and Richard A. Eisenberg, *A Specification for Dependent Types in Haskell* (ICFP 2017); Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A. Eisenberg, *A Role for Dependent Types in Haskell* (ICFP 2019).
* **Linearity and graded types:** Jean-Philippe Bernardy, Mathieu Boespflug, Ryan R. Newton, Simon Peyton Jones, and Arnaud Spiwack, *Linear Haskell: Practical Linearity in a Higher-Order Polymorphic Language* (POPL 2018); Pritam Choudhury, Harley Eades III, Richard A. Eisenberg, and Stephanie Weirich, *A Graded Dependent Type System with a Usage-Aware Semantics* (POPL 2021).
* **Normalization, sized types, and logical equality:** Andreas Abel, Andrea Vezzosi, and Théo Winterhalter, *Normalization by Evaluation for Sized Dependent Types* (ICFP 2017); Chris Casinghino, Vilhelm Sjöberg, and Stephanie Weirich, *Combining Proofs and Programs in a Dependently Typed Language* (POPL 2014); Yiyun Liu and Stephanie Weirich, *Dependently-Typed Programming with Logical Equality Reflection* (ICFP 2023); Antonius J. C. Hurkens, *A Simplification of Girard's Paradox* (TLCA 1995).
* **Adjoint logic, classical HOL, and proof irrelevance:** P. N. Benton, *A Mixed Linear and Non-Linear Logic: Proofs, Terms and Models* (CSL 1994); Hugo Herbelin, *A Lambda-Calculus Structure Isomorphic to Gentzen-Style Sequent Calculus Structure* (CSL 1994); Yves Lafont, *Interaction Nets* (POPL 1990) and *Interaction Combinators* (Information and Computation 1997); Jason Reed, *A Judgmental Deconstruction of Modal Logic* (2009); Daniel R. Licata and Michael Shulman, *Adjoint Logic with a 2-Category of Modes* (LFCS 2016); Klaas Pruiksma, William Chargin, Frank Pfenning, and Jason Reed, *Adjoint Logic* (2018); Junyoung Jang, Sophia Roshal, Frank Pfenning, and Brigitte Pientka, *Adjoint Natural Deduction* (FSCD 2024); Alonzo Church, *A Formulation of the Simple Theory of Types* (JSL 1940); Michael J. C. Gordon and Thomas F. Melham, *Introduction to HOL* (Cambridge University Press, 1993). See also Aram Hăvărneanu, *Adjoint Logic* (manuscript, December 2026) for the involutive dual-mode packaging.
* **Geometry of Interaction and combinators:** Jean-Yves Girard, *Geometry of Interaction I* (1989); Ian Mackie, *The Geometry of Interaction Machine* (POPL 1995); J. Barkley Rosser (Ann. Math. 1935); Kurt Gödel (Dialectica 1958); J. Roger Hindley (TCS 1989); Robert Harper, Furio Honsell, and Gordon Plotkin (JACM 1993); Chris Barker (*Iota and Jot*, 2001); John Tromp (*Binary Lambda Calculus and Combinatory Logic*, 2008); Lennart Augustsson (*MicroHs*).
* **Transformers, RASP, Tracr, and DeltaNet:** Gail Weiss, Yoav Goldberg, and Eran Yahav, *Thinking Like Transformers* (ICML 2021); David Lindner, János Kramár, Sebastian Farquhar, Matthew Rahtz, Tom McGrath, and Vladimir Mikulik, *Tracr: Compiled Transformers as a Laboratory for Interpretability* (NeurIPS 2023); Songlin Yang, Bailin Wang, Yu Zhang, Yikang Shen, and Yoon Kim, *Parallelizing Linear Transformers with the Delta Rule over Sequence Length* (NeurIPS 2024).
* **Session types and choreographies:** Kohei Honda, *Types for Dyadic Interaction* (CONCUR 1993); Philip Wadler, *Propositions as Sessions* (ICFP 2012); Klaas Pruiksma and Frank Pfenning, *A Message-Passing Interpretation of Adjoint Logic* (ESOP 2021); Fabrizio Montesi, *Choreographic Programming* (PhD thesis, 2013); Gan Shen, Shun Kashiwa, and Lindsey Kuper, *HasChor: Functional Choreographic Programming for All* (ICFP 2023); Johannes Åman Pohjola, Alejandro Gómez-Londoño, James Shaker, and Michael Norrish, *Kalas: A Verified, End-to-End Compiler for a Choreographic Language* (ITP 2022).
* **Verified kernels and call-by-need:** Mario Carneiro, *Lean4Lean* (2024) and *Metamath Zero* (CICM 2020); Matthieu Sozeau et al., *Coq Coq Correct!* (POPL 2020); Zena M. Ariola and Matthias Felleisen (JFP 1997); John Maraist, Martin Odersky, and Philip Wadler (JFP 1998); Joachim Breitner (JFP 2018).
