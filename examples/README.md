# Examples

## Refined function types

[Refinement examples](refinement/) show why equality at zero does not
imply equality on all natural numbers. They also prove a function
subtyping rule and include two examples that GHC must reject.

## Replay the checked programs

Run the following commands at the repository root with a separate build
directory. Use Bash, GNU binutils, GNU coreutils, GNU sed, Git and Python
3.11 or later. Set these variables to absolute paths.

| Variable | Input |
| --- | --- |
| `GHC` | Dependent Haskell compiler used for the tools and libraries |
| `DHCORE_SEED` | Build directory from `scripts/check.sh full` with `O2/`, `dhcore-export`, `dhcore-check` and `dhcore-comb` |
| `GPU_PACKAGE_DB` | Project package database with `dependent-base`, `dependent-math` and `dependent-gpu` |
| `GPU_STORE_DB` | Store package database, if the build uses a separate store |
| `OUT` | Writable directory for temporary builds and observations |

Use one compiler and one ABI across these inputs. The examples below use
the interaction-net and Delta VM library at [566581c5][libraries].
Each script creates a fresh directory under `OUT`. The scripts export each
entry at `-O0`, check its reachable bundle with the independent kernel,
reject assumptions and skipped bindings, and require mutation rejections.
The emitter reads that bundle with `--verified`. The CPU observers compare
the resulting combinator program with the input fixtures.

### Ordered rewriting

```sh
bash examples/ordered-rewrite/run.sh "$OUT"
bash examples/ordered-rewrite/run.sh "$OUT" inet
```

[Ordered.hs](ordered-rewrite/Ordered.hs) normalizes saturated list terms.
[Fixture.hs](ordered-rewrite/Fixture.hs) supplies runtime terms and ordered
rules from the fifth law of [Specftacular lists-kbo-5][lists]. Each row
records the input and the complete expected result. The first 64 rows
cover both sides of 32 FIFO occurrences, including repeats. Ten right
sides are diagnostic observations because the original run stopped these
pairs after the left size check. The next six rows compare older and newer
rule snapshots. The last three check priority, exhaustion and an unbound
variable in a replacement.

The default mode compares the full normal forms and traces in two CPU
evaluators. It also checks the changed outcomes at offsets 29 and 30.
The `inet` mode additionally runs a CPU interaction net for the status
of `29-5-L`. It validates each queue and bounds the next allocation
before each round. Only the status crosses this net. Specftacular owns
the typed inputs, critical pairs, orientation and commit decisions.
The example replays a fixed capture. It does not run completion on a GPU.

### HOL witness search

Use full Git checkouts for the pinned revisions. Set these additional paths.

| Variable | Input |
| --- | --- |
| `LIBRARIES` | [dependent-libraries][libraries] Git checkout with the two HOL revisions below |
| `CFTA` | [CFTA source][grammar] Git checkout with revision `7c34a45e4` |
| `REF_GHC` | Ordinary GHC for the CFTA reference, tested with 9.14.1 |
| `REF_DB` | Optional package database for that compiler with `text`, `hashable`, and `unordered-containers` |

If the reference package database contains incompatible builds of these
packages, set `REF_TEXT`, `REF_HASHABLE`, and `REF_UNORDERED` to matching
unit IDs. Use `ghc-pkg field PACKAGE id,depends` against that database
to check the dependencies.

```sh
bash examples/hol/run.sh "$OUT" cpu
```

The script reads the historical HOL source at `2af9992` and the corrected
source at `7ca8b769` from Git. It compiles each as a home module. It then
hides the installed math package and checks the corresponding equations
through the exact home interface. The old operation shifts a witness
twice at a binder. The historical variant reproduces that extra shift in
the finite program. Both variants must agree with their own source. The
corrected source must also agree with [named substitution](hol/oracle.py)
on 251 scoped inputs.

- [Gta.hs](hol/Gta.hs) uses CFTA to enumerate a finite grammar for a
  witness and two complementary atoms under a quantifier. The Query
  transition checks the scope of the witness. [Rank.hs](hol/Rank.hs)
  decodes raw bytes. The script compares all fields in traversal order.
  Ranks 0–143 are admitted. Ranks 144–255 are outside the grammar.
  [RankedProof.hs](hol/RankedProof.hs) relates decoded inputs to the
  source substitution. The separate exhaustive test connects the bytes
  to the grammar. The first historical false acceptance is rank 94.
  Rank 95 supplies a valid derivation of the same sequent.
- [Residual.hs](hol/Residual.hs) specializes the same operation to three
  input bits. [FormulaProof.hs](hol/FormulaProof.hs) checks both residual
  terms and [ObserverProof.hs](hol/ObserverProof.hs) checks the Boolean.
  All eight inputs per revision run through CPU interaction nets, the GoI
  token machine and the compiled Delta looped transformer. The static
  route uses only this small specialization.

### Optional CUDA replay

Build `dependent-gpu` with its `cuda` flag enabled and other native
backends disabled. Use an NVIDIA driver and `nvcc`. The following command
selects explicit CUDA dispatch and refuses fallback.

```sh
bash examples/hol/run.sh "$OUT" cuda
```

The ranked route compares separate admission and closure observations for
all bytes. The small residual checks the full raw Delta state at ticks 1,
139 and 192. These measurements apply only to the supplied inputs.
The native interaction-net API can report overflow after a dispatch.
It does not check every allocation before writing, and the roots-only
result omits the final queue. The example checks the returned extent,
strict fuel bound and actual observations. Do not use this experiment
with unbounded or untrusted inputs. Neither the sampled observations nor
the executable kernel checks prove a general backend correspondence.

See [surface](surface/) for source and rejection fixtures for the surface language.

[libraries]: https://github.com/TharkunAB/dependent-libraries/tree/566581c5c42364c7b236870c14c30587bf230e4e
[grammar]: https://github.com/TharkunAB/cfta/tree/7c34a45e413f31f5b1631a2344e33ffe50aa4feb
[lists]: https://github.com/TharkunAB/cfta/blob/7c34a45e413f31f5b1631a2344e33ffe50aa4feb/specftacular/test/golden/lists-kbo-5.laws
