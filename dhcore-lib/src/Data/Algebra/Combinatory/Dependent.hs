{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Total combinatory algebras whose laws hold up to an equivalence
relation ('IsCombinatoryAlgebra').

See Note [Combinatory algebra up to an equivalence] and
Note [Upstreaming to dependent-math].
-}
module Data.Algebra.Combinatory.Dependent (
    -- * Combinatory algebras up to an equivalence
    IsCombinatoryAlgebra (..),
) where

import Data.Kind (Type)
import Data.Relation.Dependent (Reflexive, Transitive)
import Data.Type.Equality.Dependent (Inspect, Matchability)

{- Note [Upstreaming to dependent-math]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
dhcore-lib is a local counterpart of dependent-math (PLAN.md, Slice 14a).
It holds the definitions that do not depend on the kernel and that are
useful outside it. We keep it in this repository for speed: a change to it
goes into the same commit as the kernel change that needs it, and it needs
no release of dependent-libraries.

Rules:

  * A library module never imports a @DHCore@ module. The gate checks this.
  * Module names follow dependent-math (@Data.<Topic>.Dependent@), so a
    module can move upstream with no rename.
  * A definition about the syntax of the kernel stays in @src/DHCore@. An
    instance of a library structure for the kernel syntax (for example
    on @Expr@) also stays there. The combinator term model is in the
    library, because the combinator terms are.

To move a module upstream: copy it into dependent-math with the same name,
release dependent-math, raise the version bound in @dhcore-lib.cabal@, and
delete the module here.

We expect these to move upstream:

  * This module: combinatory algebras whose laws hold up to an
    equivalence. This record holds the evaluator of the application as
    the field 'caApply', as the class @GenCat@ of
    @Data.Category.Functor.Dependent@ holds its method @compSpec@. The law
    records of dependent-math (for example @IsMonoid@) hold no evaluator:
    a function that needs the operation at the term level takes it as a
    separate retained argument (@foldrAppend@ in @Data.Algebra.Dependent@).
    We must make the two forms agree when this module moves upstream.
  * @Data.Algebra.Combinatory.Morphism.Dependent@ (14b) and
    @Data.Algebra.Combinatory.Density.Dependent@ (14g): applicative
    morphisms, their preorder, adjunctions, equivalences of combinatory
    algebras, Johnstone's computational density criterion ('CompDense'),
    closure under identity and composition, density of left adjoints, and
    density of @{S, K}@ lowering ('skLoweringDense').
  * @Data.Algebra.Combinatory.Lowering.Dependent@ (14b): the @{S, K}@
    algebra, its inclusion in the combinator term model, the lowering
    adjunction, the retraction onto @{S, K}@, and the lemmas that the
    round trip through @{S, K}@ is not comparable with the identity.
    Upstream it sits next to the term model.
  * @Data.Algebra.Combinatory.Iota.Dependent@ (14b): the Iota calculus as
    a combinatory algebra, and the compilation of @{S, K}@ to Iota as an
    applicative morphism.
  * @Data.Lambda.Scott.Dependent@ (14i): Scott-encoded constructor shift
    and substitution commutation, weak call-by-name case dispatch, and
    observable probe reduction over untyped de Bruijn lambda terms.
  * @Data.Category.Slice.Rel.Dependent@ and its submodules (14c): slice
    objects and morphisms with the triangle as a relation, the identity
    and the composite, the identity and associativity laws on the arrows,
    slice functors and adjunctions, laws with the bare family @MorEq@,
    and the slices of @NatLECat@ with pullbacks, @f*@,
    @Sigma_f -| f*@, @f* -| Pi_f@ and the record of locally Cartesian
    closed structure. They are a workaround for the positivity rule of
    the fork (Note [Slices as a positivity workaround] in
    "Data.Category.Slice.Rel.Dependent"). They do not move upstream as
    they are: the slice library moves onto the @Category@ class of
    dependent-math when the fork or dependent-math allows it.
  * @Data.Realizability.Assembly.CwF.Dependent@ (14e): Category with
    Families (CwF) structure on assemblies over any 'IsCombinatoryAlgebra':
    fiberwise assembly families, reindexing, tracked sections with
    substitution laws, context comprehension (@Gamma . T@) with beta/eta
    laws, and lifting of modest exponentials and PER families.
  * @Data.Realizability.Assembly.Dependent@ (14d): setoid-enriched
    assemblies over any 'IsCombinatoryAlgebra', derived @{S, K}@ pairing
    and currying combinators, explicit and relational-graph morphisms,
    category laws, and finite limits (terminal object, binary products,
    equalizers, and pullbacks).
  * @Data.Realizability.Assembly.Exponential.Dependent@ (14d): general
    assembly of explicit maps ('AsmHom') and unrestricted Cartesian closed
    exponentials with modest codomain ('ModExp', evaluation, currying,
    beta and eta laws, proving @Mod(A)@ is a CCC and an exponential ideal
    in @Asm(A)@).
  * @Data.Realizability.Assembly.Functor.Dependent@ (14g): Longley's
    finite-limit-preserving functors @Asm(gamma) : Asm(A) -> Asm(B)@,
    natural transformations from @AMLe@, adjunction units and counits,
    and concrete compiler instances for @{S, K}@ lowering and Iota.
  * @Data.Realizability.Assembly.LCCC.Dependent@: locally cartesian closed
    structure of @Asm(A)@ over any 'IsCombinatoryAlgebra': slice categories
    @Asm(A) / I@, pullbacks and reindexing @f*@, left adjoint @Sigma_f -| f*@,
    unrestricted right adjoint @f* -| Pi_f@ (unit, counit, naturality,
    triangle identities), Beck-Chevalley isomorphisms for @Sigma@ and @Pi@,
    and the packaged LCCC record ('AsmLCCC') aligned with 'SliceLCCC'.
  * @Data.Realizability.Assembly.Modest.Dependent@ (14d): modest sets,
    partial equivalence relations, the object-level equivalence
    @Mod(A) ≃ PER(A)@, PER morphisms, and impredicative System F PER
    intersections.
  * @Data.Realizability.Assembly.Nat.Dependent@ (14d): the natural-number
    assembly over the combinator term model and the @{S, K}@ algebra,
    tracked successor, modesty of Scott numerals, and non-modesty of the
    degenerate @CI@ successor.
  * @Data.Realizability.Assembly.RegSub.Dependent@: subobject Heyting
    hyperdoctrine @Sub_(Asm(A))(X)@ (sub-assemblies tracked by
    @P(A)@-valued predicates modulo realizability bi-entailment), regular
    monomorphism (equalizer) sub-doctrine, Heyting prealgebra structure,
    reindexing @f*@, regular image factorization and @Exists_f -| f*@,
    @f* -| Forall_f@ directly via LCCC @Pi_f@ ('asmPiSubIso'), Frobenius
    reciprocity, Beck-Chevalley, and the equivalence
    @Sub_(Asm(A))(nabla(I)) =~= P_A(I)@ over codiscrete assemblies.
  * @Data.Realizability.Topos.Limits.Dependent@,
    @Data.Realizability.Topos.Dependent@,
    @Data.Realizability.Topos.Embed.Dependent@ (14f),
    @Data.Realizability.Topos.Functor.Dependent@, and
    @Data.Realizability.Topos.Geometric.Dependent@ (14g): the realizability topos
    @RT(A)@ over any 'IsCombinatoryAlgebra' built directly via tracked partial
    setoids, with category laws, finite limits (terminal object, binary
    products, equalizers, pullbacks), kernel-pair monomorphism injectivity,
    the subobject classifier @Omega@ (with characteristic pullback and
    uniqueness), exponentials @Y^X@ and power objects @Omega^X@, the local
    elementary topos record ('IsRealizabilityTopos'), the full faithful
    finite-limit-preserving embedding @Asm(A) -> RT(A)@, induced finite-limit-
    preserving functors @RT(gamma) : RT(A) -> RT(B)@, geometric morphisms
    @RT(B) -> RT(A)@ from Johnstone's computational density criterion, regular
    direct-image comparison @RT(delta) =~= F_*@ for PCA adjunctions, and the
    concrete lowering geometric morphism @RT({S, K}) -> RT(MicroHs)@.
  * @Data.Algebra.Combinatory.Term.Dependent@: the combinator terms as a
    combinatory algebra up to convertibility. Upstream it sits next to
    this module.
  * @Data.Realizability.SystemT.Dependent@: realizability of System T types
    over the combinator term model, with the fundamental theorem and the
    compiled lambda bridge. Upstream it sits next to this module.
  * Integers as differences (@Data.Transformer.Number.Dependent@) and the
    verified transformer compilation modules (@Data.Transformer.*@): the
    difference-integer representation may belong in dependent-base next to
    @Data.Nat.Dependent@.
  * @Data.Algebra.Combinatory.Linear.Syntax.Dependent@,
    @Data.Algebra.Combinatory.Linear.Dependent@,
    @Data.Algebra.Semiring.Dependent@, @Data.Matrix.Semiring.Ops.Dependent@,
    and @Data.Matrix.Semiring.Dependent@ (14h): linear (@BCI@), affine
    (@BCK@), relevant (@BCIW@), and exponential linear combinatory algebras
    after Abramsky, Haghverdi, and Scott (MSCS 2002) with Girard's Kleisli
    construction ('expLinearToCA'), the 3-element multiplicity semiring
    'MultGrade' with 'natToGradeHom', and dimension-indexed matrices over any
    verified semiring with associative multiplication, identity, transpose
    involution, @(A * B)^T = B^T * A^T@, and square matrix semiring instances.
  * @Data.Algebra.Combinatory.GoI.Machine.Dependent@ and
    @Data.Algebra.Combinatory.GoI.Dependent@: particle-style partial-injection
    Geometry of Interaction linear combinatory algebra ('goiIsLinearCA'),
    partial-injection preservation of Girard's Execution Formula ('execFun',
    'execInj'), exact @n@-bounce partial-sum correspondence
    ('cutTokenMatchesPartialSum'), fixed read-only 'GoINet' single-token
    machine soundness and completeness ('execToRunToken', 'runTokenToExec'),
    and @BCI@ 'HTerm' beta-conversion soundness ('bciConvSound').
  * @Data.Algebra.Combinatory.GoI.INet.Syntax.Dependent@ and
    @Data.Algebra.Combinatory.GoI.INet.Dependent@: Lafont Interaction
    Combinators (@CON@, labeled @DUP@, @ERA@) with prefix-free binary-trie cell
    identifiers, exact 1-step Disjoint Active-Pair Diamond strong confluence
    ('stepPairCommutes'), lock-free parallel batch execution soundness
    ('stepParallelLockFreeEqSeq', 'stepParallelSwap'), pure @CON@-only @BCI@
    compilation ('compileBCIIsConOnly', 'compileBCIValidNet',
    'compileBCIGoIAgree'), and universal @CON-CON@ contraction theorems for
    @I@, @B@, and @C@ ('inetIContract', 'inetBContract', 'inetCContract').
  * @Data.Algebra.Combinatory.GoI.Exp.Machine.Dependent@ and
    @Data.Algebra.Combinatory.GoI.Exp.Dependent@: exponential (@!@) Geometry
    of Interaction partial-injection model with Mackie copy-tag stacks,
    Abramsky-Haghverdi-Scott 'IsExpLinearCA' instance ('goiExpIsExpLinearCA'),
    Girard Kleisli 'IsCombinatoryAlgebra' for full @SKI@ ('goiExpKleisliCA'),
    static copy-free 'GoIExpNet' single-token soundness and completeness
    ('eExecToRunToken', 'runExpTokenToEExec'), and @SKI@ reduction soundness
    ('skiReducesSound', 'skiReducesSameNetResult').

Already upstreamed to @dependent-math >= 0.4.1.0@ (34 modules plus
@leMinGlb@ in @Data.Category.Limits.Dependent@ and @DichR@/@dichR@ in
@Data.Nat.Order.Dependent@):

  * @Data.Retained.Dependent@ (1)
  * @Data.Automata.ECTA.Dependent@ (1)
  * @Data.Lambda.*@ (4)
  * @Data.Combinator.*@ (9)
  * @Data.Logic.Hilbert.*@ (10)
  * @Data.Logic.LF.*@ (4)
  * @Data.Logic.SystemT.*@ (5)

The kernel keeps every definition that mentions the kernel syntax. The
System T compiler (@DHCore.Dep.Hilbert.SystemTCompile@), the System T type
descriptors and the runtime adequacy relation of
@DHCore.Dep.Hilbert.SystemTCompileCore@ are of this kind. The kernel
modules that held moved definitions are shims that re-export the library
modules. @DHCore.Dep.Comb.Realizability@ keeps the compiled realizers
('CompiledRealizer') of the System T compiler.
-}

{- Note [Combinatory algebra up to an equivalence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A total combinatory algebra is a carrier @a@ with an application @app@ and
two elements @k@ and @s@. The K law is @k x y = x@. The S law is
@s x y z = x z (y z)@. A total combinatory algebra is a partial combinatory
algebra (PCA) whose application is total. This is the base structure of
the realizability route in Miquel, "Implicative algebras: a new foundation
for realizability and forcing", MSCS 2020 (arXiv:1802.00528). Miquel builds
an implicative structure on the subsets of such an algebra. Its arrow is
@U => V = { r | for each a in U, r a is in V }@.

The Lean counterparts are these:

  * paperlib, @PaperLib/Computability/TypeTheory/CombinatoryAlgebra.lean@,
    class @CombinatoryAlgebra@: application through @Mul A@, the fields
    @kComb@ and @sComb@, and the laws @mul_kComb@ and @mul_sComb@.
  * paperlib, @PaperLib/Computability/Realizability/Defs.lean@, class
    @Realizability.PartialCombinatoryAlgebra@: the partial version, with
    application in @Part A@.
  * EffectiveTopos,
    @EffectiveTopos/Computability/PartialCombinatoryAlgebra.lean@, structure
    @EffectiveTopos.Computability.PartialCombinatoryAlgebra@: the fields
    @app@, @k@, @s@, @k_rule@ and @s_rule@.
  * lean-rz, @Rz/Algebra/PCA.lean@, class @PCA@: it extends a partial
    applicative structure with an abstraction operation (@abs@ and
    @abs_eval@), not with K and S.
  * paperlib, @PaperLib/CategoryTheory/Logic/ImplicativeAlgebra.lean@,
    @CategoryTheory.ImplicativeAlgebra.ofCombinatoryAlgebra@: the arrow
    above, from a total combinatory algebra.

Each Lean version states the laws with @=@. A term model cannot do that:
its carrier is syntax, and @app (app k x) y@ is a different term from @x@.
The laws hold only up to convertibility. Lean can take a quotient. This
compiler has no quotient types. Thus the record carries its equivalence
@eqv@ and states every law up to @eqv@. A predicate on the carrier must
then be closed under @eqv@ before it can serve as a set of realizers.

The record follows the style of @IsOrderedMonoid@ in
@Data.Lattice.Order.Dependent@ (dependent-math): the operation and the
constants are type indices, and the relation has kind @a -> a -> Type@.
The application has a matchability-polymorphic kind, as in
@EquivalenceBundle@ (dependent-math), so that a constructor can serve as
the application.

Each field keeps as 'foreach' only the elements that a proof of @eqv@ can
need:

  * Symmetry keeps the left endpoint. A proof of convertibility can store
    the intermediate terms but not the source: a K step erases its second
    argument, so the source of a step cannot be recovered. Thus
    @Symmetric@ of @Data.Relation.Dependent@, with implicit endpoints, does
    not fit, and the record states symmetry itself.
  * The congruences keep the side that does not change.
  * The K law keeps @x@, the target. The discarded argument @y@ is a
    specified type argument.
  * The S law keeps @x@, @y@ and @z@, because the target contains them.

The application and the constants are type indices, and a type index
cannot be applied at the term level. A generic proof must build new
elements (for example @S K K@) and give them to the retained arguments of
the laws. Thus the record holds an evaluator 'caApply' of the application.
It returns the value of @app x y@ together with a proof of the equation.
This is the 'Inspect' idiom of "Data.Type.Equality.Dependent" (see
Note [The Inspect view idiom] there). For a constructor application, the
evaluator returns the constructor and 'Refl'. The elements @k@ and @s@
stay erased indices. A generic proof that applies them takes them as
retained arguments next to the record.

The record is not an instance of the category classes of dependent-math.
Those classes do not require composition to respect the equivalence on
arrows, and every law here holds only up to @eqv@.

Non-triviality (@k@ and @s@ are not equivalent) is not a field. Each
instance proves it separately.
-}

{- | Law record of a total combinatory algebra whose laws hold up to the equivalence @eqv@.
See Note [Combinatory algebra up to an equivalence].
-}
type IsCombinatoryAlgebra ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data IsCombinatoryAlgebra a app k s eqv where
    MkIsCombinatoryAlgebra ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
        { caApply :: foreach (x :: a) (y :: a) -> Inspect (app x y)
        , caRefl :: Reflexive @a eqv
        , caSym :: forall {y :: a}. foreach (x :: a) -> eqv x y -> eqv y x
        , caTrans :: Transitive @a eqv
        , caAppL :: forall {f :: a} {f' :: a}. foreach (x :: a) -> eqv f f' -> eqv (app f x) (app f' x)
        , caAppR :: forall {x :: a} {x' :: a}. foreach (f :: a) -> eqv x x' -> eqv (app f x) (app f x')
        , caK :: forall (y :: a). foreach (x :: a) -> eqv (app (app k x) y) x
        , caS ::
            foreach (x :: a) (y :: a) (z :: a) ->
            eqv (app (app (app s x) y) z) (app (app x z) (app y z))
        } ->
        IsCombinatoryAlgebra a app k s eqv
