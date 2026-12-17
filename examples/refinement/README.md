# Refinement of a function domain

The identity function and the constant zero function agree at zero.
At one, the identity returns one and the other function returns zero.
A checker that compares the results only on the restricted domain
would lose this distinction when it erases the restriction.

[CIRT, section 5.2.3 and Theorem 5.4](https://arxiv.org/pdf/2611.20867#page=12)
give two obligations for function equality. These examples use the
[existing System T interpretation](../../src/DHCore/Dep/Realizability/CwF.hs)
over the S and K combinators. A partial equivalence relation (PER)
specifies which terms represent equal values.

1. Check the result relation for every related pair of inputs that
   satisfies the input predicate.
2. Keep the function relation at the underlying type. This proof
   still applies after erasure.

[RefinedArrow.hs](RefinedArrow.hs) proves agreement for **all** terms
that represent zero. An underlying equality proof at one would imply
that one and zero have convertible encodings. `skNumeralInj` then gives
the impossible equality `Succ Zero :~: Zero`. The identity paired with
itself satisfies both obligations.

[RefinedSubtyping.hs](RefinedSubtyping.hs) adds predicates on the common
input and output numerals. A caller can supply a narrower range of inputs
and accept a weaker guarantee on the result. The function that accepts
all naturals and returns zero can serve a caller that passes only zero
and expects a natural. The second proof stays unchanged.

## Check the examples

Follow the [quick start](../../README.md#quick-start) to set `DHCORE_GHC`
and place `dependent-libraries` next to this repository. Run this Bash
block from the repository root. It builds both examples from source in
a fresh directory. It then uses the compiled interfaces to check the
two expected failures.

```bash
set -eu
unset DHCORE_PACKAGE_DB
export DHCORE_BUILD_DIR="$(mktemp -d)"
for profile in O0 O2; do
  scripts/ghc.sh "$profile" --make -j2 "-$profile" -dcore-lint -dstg-lint \
    examples/refinement/RefinedArrow.hs examples/refinement/RefinedSubtyping.hs
  for bad in RestrictedAsFull ReversedDomain; do
    log="$DHCORE_BUILD_DIR/$profile/$bad.log"
    if scripts/ghc.sh "$profile" "-$profile" -i -i"$DHCORE_BUILD_DIR/$profile" \
      -c "examples/refinement/negative/$bad.hs" >"$log" 2>&1; then
      echo "Unexpected success for $bad" >&2
      exit 1
    fi
    grep -F 'GHC-83865' "$log"
  done
done
```

[RestrictedAsFull](negative/RestrictedAsFull.hs) supplies the restricted
proof twice. [ReversedDomain](negative/ReversedDomain.hs) gives the input
implication in the wrong direction. The positive module proves that the
required reverse implication would fail at one.

## Scope and next steps

The [paper](https://arxiv.org/abs/2611.20867) treats a richer semantics.
These proofs use total System T terms and explicit predicate implications.
They do not cover divergence, dependent result predicates, or a solver.
The commands use GHC and its totality checker. They do not run the
independent kernel.

For library integration, put the general PER and arrow laws in
`dependent-math`. Keep the connection to `TTyPERBody` here. A client
in `dhcore-lib` can then use the general laws through its existing
`dependent-math` dependency without importing the kernel.

For the user-facing interface, test
[`dependent-refined`](https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-refined)
on `Valid (Sub a p q)` for Boolean predicates. Compare each solver result
with an explicit implication proof on numerals. Record where correctness
depends on solver soundness. Then extend the result predicate to depend
on the input.
