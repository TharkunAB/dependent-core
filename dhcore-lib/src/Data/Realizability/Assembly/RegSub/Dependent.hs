{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Subobject Heyting hyperdoctrine of @Asm(A)@, regular image factorization,
regular monomorphism sub-doctrine, LCCC universal quantification via @Pi_f@,
Beck-Chevalley, Frobenius reciprocity, and the explicit equivalence
@Sub_(Asm(A))(nabla(I)) =~= P_A(I)@ recovering the realizability tripos @P_A@.

See Note [Subobjects vs. regular monomorphisms in Asm(A)] and
Note [Recovering the realizability tripos P_A from Asm(A)].
-}
module Data.Realizability.Assembly.RegSub.Dependent (
    -- * Predicates, saturation, and sub-assemblies
    AsmPred,
    SatAsmPred (..),
    satAsmPredIntro,
    satAsmPredSat,
    satAsmPredResp,
    AsmSubReal (..),
    asmSubObj,
    asmSubIncl,
    AsmIsMono (..),
    asmSubInclIsMono,

    -- * Subobject preorder and slice-category equivalence
    SubEntails (..),
    SubEquiv (..),
    subRefl,
    subTrans,
    subEquivRefl,
    subEquivSym,
    subEquivTrans,
    subEntailsToSliceMor,
    sliceMorToSubEntails,

    -- * Regular monomorphisms (equalizers) sub-doctrine
    IsRegMonoPred (..),
    AsmEqualizerPred (..),
    asmEqualizerIsRegMono,
    asmRegMonoStableReidx,
    asmRegMonoPreservedForall,

    -- * Heyting prealgebra structure on Sub_(Asm(A))(X)
    SubTop (..),
    subTopIntro,
    SubBot,
    subBotElim,
    SubAnd (..),
    subAndProj1,
    subAndProj2,
    subAndIntro,
    SubOr (..),
    subOrInl,
    subOrInr,
    subOrElim,
    SubImp (..),
    subImpEval,
    subImpIntro,
    AsmHeytingPrealg (..),
    asmHeytingPrealg,

    -- * Reindexing f* and Heyting preservation
    SubReidx (..),
    subReidxMono,
    subReidxId,
    subReidxComp,
    subReidxTop,
    subReidxBot,
    subReidxAnd,
    subReidxOr,
    subReidxImp,

    -- * Regular image factorization and existential quantification (Exists_f -| f*)
    AsmImPred (..),
    asmImObj,
    asmImIncl,
    asmRegEpiFactor,
    asmImFactorEq,
    AsmRegEpiWitness (..),
    asmRegEpiSurj,
    SubExists (..),
    subExistsUnit,
    subExistsElim,
    subExistsAdjLR,
    subExistsAdjRL,
    subExistsMono,
    subExistsViaImEquiv,

    -- * Universal quantification (f* -| Forall_f) via LCCC Pi_f
    SubForall (..),
    subForallCounit,
    subForallIntro,
    subForallAdjLR,
    subForallAdjRL,
    subForallMono,
    PiToForallGr (..),
    SubIdSec (..),
    ForallToPiGr (..),
    asmPiSubIso,

    -- * Frobenius reciprocity and Beck-Chevalley
    subFrobenius,
    subBeckChevalleyExists,
    subBeckChevalleyForall,

    -- * Codiscrete assemblies and equivalence with the realizability tripos P_A
    CodiscReal (..),
    codiscreteAsmSet,
    CodiscFunGr (..),
    codiscreteAsmMor,
    PAEntails (..),
    PAEquiv (..),
    paRefl,
    paTrans,
    PAExists (..),
    PAForall (..),
    paToSubEntails,
    subToPAEntails,
    subCodiscreteExistsEquivPA,
    subCodiscreteForallEquivPA,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (apply2)
import Data.Realizability.Assembly.LCCC.Dependent (
    AsmCompGr (..),
    AsmPbEq (..),
    AsmPbFstGr (..),
    AsmPbReal (..),
    AsmPbSndGr (..),
    AsmPiEq (..),
    AsmPiProjGr (..),
    AsmPiReal (..),
    AsmSecRel,
    AsmSet (..),
    AsmSetMor (..),
    AsmSetMorEq (..),
    AsmSliceIso (..),
    AsmSliceMor (..),
    AsmSliceMorEq (..),
    AsmSliceObj (..),
    SomeAsmVal (..),
    SomeEq (..),
    asmPbFstMor,
    asmPiEqRefl,
    asmPiEqSym,
    asmPiEqTrans,
    asmPiObj,
    asmPiSet,
    asmSetMorCod,
    asmSetMorDom,
 )
import Data.Realizability.Topos.Limits.Dependent (
    Arg21C (..),
    Arg22C (..),
    Arg31C (..),
    Arg32C (..),
    Arg33C (..),
    B2C (..),
    B3C (..),
    CompC (..),
    ConstC (..),
    FlipC (..),
    Fork1C (..),
    Fork2C (..),
    IdC (..),
    K2C (..),
    P1,
    P2,
    PairFst,
    PairOps (..),
    RTPair (..),
    S1C (..),
    S2C (..),
    S3C (..),
    SatPred (..),
    kiComb,
    mkArg21C,
    mkArg22C,
    mkArg31C,
    mkArg32C,
    mkArg33C,
    mkB2C,
    mkB3C,
    mkCompC,
    mkConstC,
    mkFlipC,
    mkFork1C,
    mkFork2C,
    mkIdC,
    mkK2C,
    mkPairOps,
    mkS1C,
    mkS2C,
    mkS3C,
    p1Eq,
    p2Eq,
    satPredSat,
    useB2,
    useB3,
    useComp,
    useP1Of,
    useP2Of,
    useS1,
    useS2,
    useS3,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability (Matchable), sym, trans, (:~:) (Refl))

{- Note [Subobjects vs. regular monomorphisms in Asm(A)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The category of assemblies @Asm(A)@ is a regular locally cartesian closed
category, not a balanced topos (van Oosten, "Realizability: an introduction to
its categorical side", 2008, section 1.5). Two classes of monomorphisms play
distinct roles:

  1. General monomorphisms (sub-assemblies) @Sub_(Asm(A))(X)@:
     Up to isomorphism over @X@, a monomorphism @m : S -> X@ corresponds to a
     @P(A)@-valued predicate @phi :: x -> a -> Type@ on @|X|@ with sub-assembly
     @asmSubObj X phi@ carrying realizers @<r_X, r_phi>@ and inclusion
     @asmSubIncl : asmSubObj X phi -> X@ tracked by @fst@.

     * Because @Asm(A)@ is regular, every morphism factors as a regular
       epimorphism followed by a monomorphism ('asmRegEpiFactor', 'asmImIncl',
       'asmImFactorEq'). Applying this factorization to @Sigma_f(S_phi)@ yields
       the left adjoint @Exists_f -| f*@ ('SubExists', 'subExistsViaImEquiv').
     * Because @Asm(A)@ is locally cartesian closed, the right adjoint @Pi_f@
       preserves monomorphisms and restricts directly to the universal
       quantifier @f* -| Forall_f@ ('SubForall', 'asmPiSubIso').
     * Together with @SubTop@, @SubBot@, @SubAnd@, @SubOr@ (Church-boolean
       tagged union via @K@ and @K I@), and @SubImp@, @Sub_(Asm(A))@ forms a
       full first-order Heyting hyperdoctrine satisfying Frobenius reciprocity
       ('subFrobenius') and Beck-Chevalley ('subBeckChevalleyExists',
       'subBeckChevalleyForall').

  2. Regular monomorphisms (equalizers) 'IsRegMonoPred':
     A monomorphism @S -> X@ is regular (an equalizer of two arrows @X -> Y@)
     when the predicate realizers are uniformly recoverable from the realizers
     of @X@ ('IsRegMonoPred'). Equalizers satisfy this property
     ('asmEqualizerIsRegMono'), and regular monomorphisms are stable under
     reindexing @f*@ ('asmRegMonoStableReidx') and preserved by @Forall_f@
     ('asmRegMonoPreservedForall'). They form the double-negation-closed
     sub-doctrine inside @Sub_(Asm(A))@.
-}

{- Note [Recovering the realizability tripos P_A from Asm(A)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Let @nabla(I)@ ('codiscreteAsmSet') be the codiscrete assembly on a discrete
carrier @I@, where every element of @A@ realizes every element of @I@.

  * A @P(A)@-valued predicate on @I@ in the realizability tripos @P_A(I)@ has
    uniform entailment 'PAEntails': @exists e. forall i r. r in phi(i) ->
    e r in psi(i)@.
  * In @Sub_(Asm(A))(nabla(I))@, entailment 'SubEntails' allows the tracker to
    read a realizer @rx@ of @i@ in @nabla(I)@. Since every element of @A@
    (in particular @k@) realizes every @i@ in @nabla(I)@, 'paToSubEntails'
    (tracked by @K e@) and 'subToPAEntails' (tracked by @e k@) give an order
    equivalence @Sub_(Asm(A))(nabla(I)) =~= P_A(I)@.
  * Along any function @f : I -> J@ lifted to @nabla(f)@ ('codiscreteAsmMor'),
    the subobject quantifiers @Exists_(nabla(f))@ and @Forall_(nabla(f))@
    coincide up to bi-entailment with the realizability tripos quantifiers
    @PAExists@ (union along fibers) and @PAForall@ (intersection along fibers)
    ('subCodiscreteExistsEquivPA', 'subCodiscreteForallEquivPA').
-}

-- ---------------------------------------------------------------------------
-- 1. Predicates, saturation, sub-assemblies, and monomorphisms
-- ---------------------------------------------------------------------------

-- | @P(A)@-valued predicate on a carrier @x@.
type AsmPred :: Type -> Type -> Type
type AsmPred a x = x %Matchable -> a %Matchable -> Type

-- | Saturation of an arbitrary predicate under both @eqX@ and @eqv@.
type SatAsmPred ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    AsmPred a x ->
    x ->
    a ->
    Type
data SatAsmPred a eqv x eqX phi v r where
    MkSatAsmPred ::
        forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) {v :: x} {v0 :: x} {r :: a}.
        eqX v v0 ->
        foreach (r0 :: a) ->
        eqv r r0 ->
        phi v0 r0 ->
        SatAsmPred a eqv x eqX phi v r

-- | Introduce a saturated predicate witness directly.
satAsmPredIntro ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) {v :: x}.
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    foreach (r :: a) ->
    phi v r ->
    SatAsmPred a eqv x eqX phi v r
satAsmPredIntro ca setX r pv = MkSatAsmPred (asmSetRefl setX) r (caRefl ca r) pv

-- | Saturation under @eqv@ for 'SatAsmPred'.
satAsmPredSat ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) {v :: x}.
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r1 :: a) (r2 :: a) ->
    eqv r1 r2 ->
    SatAsmPred a eqv x eqX phi v r2 ->
    SatAsmPred a eqv x eqX phi v r1
satAsmPredSat ca _ _ e12 (MkSatAsmPred ev r0 e20 pv) =
    MkSatAsmPred ev r0 (caTrans ca e12 e20) pv

-- | Invariance under @eqX@ for 'SatAsmPred'.
satAsmPredResp ::
    forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) {v1 :: x} {v2 :: x} {r :: a}.
    AsmSet a eqv x eqX relX ->
    eqX v1 v2 ->
    SatAsmPred a eqv x eqX phi v1 r ->
    SatAsmPred a eqv x eqX phi v2 r
satAsmPredResp setX e12 (MkSatAsmPred ev r0 er pv) =
    MkSatAsmPred (asmSetTrans setX (asmSetSym setX e12) ev) r0 er pv

-- | Realizability relation of the sub-assembly @S_phi@ of @X@ determined by @phi@.
type AsmSubReal ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    AsmPred a x ->
    x ->
    a ->
    Type
data AsmSubReal a app eqv k s x eqX relX phi v r where
    MkAsmSubReal ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (phi :: AsmPred a x)
            {v :: x}
            {r :: a}.
        relX v (P1 app k r) ->
        SatAsmPred a eqv x eqX phi v (P2 app k s r) ->
        AsmSubReal a app eqv k s x eqX relX phi v r

-- | Sub-assembly @S_phi@ of @X@ carved out by a @P(A)@-valued predicate @phi@.
asmSubObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    AsmSet a eqv x eqX (AsmSubReal a app eqv k s x eqX relX phi)
asmSubObj k s ca setX =
    MkAsmSet
        { asmSetRefl = asmSetRefl setX
        , asmSetSym = asmSetSym setX
        , asmSetTrans = asmSetTrans setX
        , asmSetSat = \r1 r2 e12 (MkAsmSubReal rx sp) ->
            case kiComb k s ca of
                Reveal ki Refl -> case caApply ca r1 k of
                    Reveal r11 Refl -> case caApply ca r2 k of
                        Reveal r21 Refl -> case caApply ca r1 ki of
                            Reveal r12 Refl -> case caApply ca r2 ki of
                                Reveal r22 Refl ->
                                    MkAsmSubReal
                                        (asmSetSat setX r11 r21 (p1Eq k ca r1 r2 e12) rx)
                                        (satAsmPredSat ca r12 r22 (p2Eq k s ca r1 r2 e12) sp)
        , asmSetResp = \r e12 (MkAsmSubReal rx sp) ->
            case caApply ca r k of
                Reveal r1 Refl ->
                    MkAsmSubReal
                        (asmSetResp setX r1 e12 rx)
                        (satAsmPredResp setX e12 sp)
        }

-- | Canonical sub-assembly inclusion @S_phi -> X@ tracked by @fst@.
asmSubIncl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    AsmSetMor a app eqv x eqX (AsmSubReal a app eqv k s x eqX relX phi) x eqX relX eqX
asmSubIncl k s ca setX =
    let subX = asmSubObj @a @app @eqv @x @eqX @relX @phi k s ca setX
     in case mkPairOps k s ca of
            MkPairOps _ _ pFst lFst _ _ _ _ _ ->
                MkAsmSetMor
                    subX
                    setX
                    (\_ _ -> MkSomeAsmVal (asmSetRefl setX))
                    (\_ _ _ _ ex e1 e2 -> asmSetTrans setX (asmSetSym setX e1) (asmSetTrans setX ex e2))
                    (\_ _ ex ey e1 -> asmSetTrans setX (asmSetSym setX ex) (asmSetTrans setX e1 ey))
                    pFst
                    ( \r (MkAsmSubReal rx _) ex -> case caApply ca r k of
                        Reveal r1 Refl -> case caApply ca pFst r of
                            Reveal cr Refl -> asmSetResp setX cr ex (asmSetSat setX cr r1 (lFst r) rx)
                    )

-- | Categorical monomorphism property in @Asm(A)@: left-cancellable morphism.
type AsmIsMono ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    (x -> y -> Type) ->
    Type
data AsmIsMono a app eqv x eqX relX y eqY relY grF where
    MkAsmIsMono ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (relY :: y -> a -> Type)
            (grF :: x -> y -> Type).
        ( forall (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (gr1 :: z -> x -> Type) (gr2 :: z -> x -> Type).
          AsmSetMor a app eqv z eqZ relZ x eqX relX gr1 ->
          AsmSetMor a app eqv z eqZ relZ x eqX relX gr2 ->
          AsmSetMorEq a z relZ y eqY (AsmCompGr z x y gr1 grF) (AsmCompGr z x y gr2 grF) ->
          AsmSetMorEq a z relZ x eqX gr1 gr2
        ) ->
        AsmIsMono a app eqv x eqX relX y eqY relY grF

-- | Every sub-assembly inclusion @asmSubIncl : S_phi -> X@ is a monomorphism.
asmSubInclIsMono ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
    AsmSet a eqv x eqX relX ->
    AsmIsMono a app eqv x eqX (AsmSubReal a app eqv k s x eqX relX phi) x eqX relX eqX
asmSubInclIsMono setX =
    MkAsmIsMono
        ( \_ _ (MkAsmSetMorEq eqComp) ->
            MkAsmSetMorEq (\r rz g1 g2 -> eqComp r rz (MkAsmCompGr g1 (asmSetRefl setX)) (MkAsmCompGr g2 (asmSetRefl setX)))
        )

-- ---------------------------------------------------------------------------
-- 2. Subobject entailment preorder and equivalence with slice morphisms
-- ---------------------------------------------------------------------------

{- | Tracked entailment @phi |-_X psi@ in @Sub_(Asm(A))(X)@: a combinator @e@
mapping a realizer @rx@ of @v@ in @X@ and a realizer @rp@ of @phi(v)@ to a
realizer @e rx rp@ of @psi(v)@.
-}
type SubEntails ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    AsmPred a x ->
    AsmPred a x ->
    Type
data SubEntails a app eqv x eqX relX phi psi where
    MkSubEntails ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (phi :: AsmPred a x)
            (psi :: AsmPred a x).
        foreach (e :: a) ->
        ( forall {v :: x}.
          foreach (rx :: a) (rp :: a) ->
          relX v rx ->
          SatAsmPred a eqv x eqX phi v rp ->
          SatAsmPred a eqv x eqX psi v (app (app e rx) rp)
        ) ->
        SubEntails a app eqv x eqX relX phi psi

-- | Bi-entailment @phi -||-_X psi@ in @Sub_(Asm(A))(X)@.
type SubEquiv ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    AsmPred a x ->
    AsmPred a x ->
    Type
data SubEquiv a app eqv x eqX relX phi psi where
    MkSubEquiv ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (phi :: AsmPred a x)
            (psi :: AsmPred a x).
        SubEntails a app eqv x eqX relX phi psi ->
        SubEntails a app eqv x eqX relX psi phi ->
        SubEquiv a app eqv x eqX relX phi psi

-- | Reflexivity of 'SubEntails': @phi |-_X phi@.
subRefl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEntails a app eqv x eqX relX phi phi
subRefl k s ca = case mkArg22C k s ca of
    MkArg22C c law ->
        MkSubEntails
            c
            ( \rx rp _ sp -> case apply2 ca c rx rp of
                Reveal cr Refl -> satAsmPredSat ca cr rp (law rx rp) sp
            )

-- | Transitivity of 'SubEntails': @phi |-_X psi@ and @psi |-_X chi@ imply @phi |-_X chi@.
subTrans ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) (chi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEntails a app eqv x eqX relX phi psi ->
    SubEntails a app eqv x eqX relX psi chi ->
    SubEntails a app eqv x eqX relX phi chi
subTrans k s ca (MkSubEntails e1 h1) (MkSubEntails e2 h2) =
    case mkArg21C k ca of
        MkArg21C a1 l1 -> case mkB2C k s ca e2 a1 of
            MkB2C f2 lF2 -> case mkS2C k s ca f2 e1 of
                MkS2C c lC ->
                    MkSubEntails
                        c
                        ( \rx rp rvx sp -> case apply2 ca e1 rx rp of
                            Reveal r1 Refl -> case caApply ca e2 rx of
                                Reveal e2x Refl -> case caApply ca e2x r1 of
                                    Reveal r2 Refl -> case apply2 ca c rx rp of
                                        Reveal cr Refl ->
                                            let eAll = useS2 ca e1 rx rp e2x (lC rx rp) (useB2 ca e2 (lF2 rx rp) (l1 rx rp)) (caRefl ca r1)
                                             in satAsmPredSat ca cr r2 eAll (h2 rx r1 rvx (h1 rx rp rvx sp))
                        )

-- | Reflexivity of 'SubEquiv'.
subEquivRefl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEquiv a app eqv x eqX relX phi phi
subEquivRefl k s ca = MkSubEquiv (subRefl k s ca) (subRefl k s ca)

-- | Symmetry of 'SubEquiv'.
subEquivSym ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    SubEquiv a app eqv x eqX relX phi psi ->
    SubEquiv a app eqv x eqX relX psi phi
subEquivSym (MkSubEquiv lr rl) = MkSubEquiv rl lr

-- | Transitivity of 'SubEquiv'.
subEquivTrans ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) (chi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEquiv a app eqv x eqX relX phi psi ->
    SubEquiv a app eqv x eqX relX psi chi ->
    SubEquiv a app eqv x eqX relX phi chi
subEquivTrans k s ca (MkSubEquiv lr1 rl1) (MkSubEquiv lr2 rl2) =
    MkSubEquiv (subTrans k s ca lr1 lr2) (subTrans k s ca rl2 rl1)

-- | Convert a subobject entailment @phi |-_X psi@ into a slice morphism @S_phi -> S_psi@ over @X@.
subEntailsToSliceMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX phi psi ->
    AsmSliceMor
        a
        app
        eqv
        x
        eqX
        relX
        x
        eqX
        (AsmSubReal a app eqv k s x eqX relX phi)
        eqX
        x
        eqX
        (AsmSubReal a app eqv k s x eqX relX psi)
        eqX
        eqX
subEntailsToSliceMor k s ca setX (MkSubEntails e hE) =
    let sub1 = asmSubObj @a @app @eqv @x @eqX @relX @phi k s ca setX
        sub2 = asmSubObj @a @app @eqv @x @eqX @relX @psi k s ca setX
        sl1 = MkAsmSliceObj (asmSubIncl @a @app @eqv @x @eqX @relX @phi k s ca setX)
        sl2 = MkAsmSliceObj (asmSubIncl @a @app @eqv @x @eqX @relX @psi k s ca setX)
     in case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) -> case mkCompC k s ca e pFst of
                MkCompC e1 lE1 -> case mkS1C s ca e1 pSnd of
                    MkS1C rPsi lRPsi -> case mkFork1C k s ca po pFst rPsi of
                        MkFork1C tr lF1 lF2 ->
                            let mor =
                                    MkAsmSetMor
                                        sub1
                                        sub2
                                        (\_ _ -> MkSomeAsmVal (asmSetRefl setX))
                                        (\_ _ _ _ ex e1' e2' -> asmSetTrans setX (asmSetSym setX e1') (asmSetTrans setX ex e2'))
                                        (\_ _ ex ey e1' -> asmSetTrans setX (asmSetSym setX ex) (asmSetTrans setX e1' ey))
                                        tr
                                        ( \r (MkAsmSubReal rx sp) ex -> case kiComb k s ca of
                                            Reveal ki Refl -> case caApply ca r k of
                                                Reveal r1 Refl -> case caApply ca r ki of
                                                    Reveal r2 Refl -> case caApply ca e r1 of
                                                        Reveal er1 Refl -> case caApply ca er1 r2 of
                                                            Reveal er12 Refl -> case caApply ca tr r of
                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                        Reveal cr2 Refl ->
                                                                            let eLeft = caTrans ca (lF1 r) (lFst r)
                                                                                eRight = caTrans ca (lF2 r) (useS1 ca pSnd r er1 (lRPsi r) (useComp ca e (lE1 r) (lFst r)) (lSnd r))
                                                                             in MkAsmSubReal
                                                                                    (asmSetResp setX cr1 ex (asmSetSat setX cr1 r1 eLeft rx))
                                                                                    (satAsmPredResp setX ex (satAsmPredSat ca cr2 er12 eRight (hE r1 r2 rx sp)))
                                        )
                                tri =
                                    MkAsmSetMorEq
                                        (\_ _ (MkAsmCompGr e1' e2') e3' -> asmSetTrans setX (asmSetSym setX e2') (asmSetTrans setX (asmSetSym setX e1') e3'))
                             in MkAsmSliceMor sl1 sl2 mor tri

-- | Recover a subobject entailment @phi |-_X psi@ from any slice morphism @S_phi -> S_psi@ over @X@.
sliceMorToSubEntails ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) (grM :: x -> x -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    AsmSliceMor
        a
        app
        eqv
        x
        eqX
        relX
        x
        eqX
        (AsmSubReal a app eqv k s x eqX relX phi)
        eqX
        x
        eqX
        (AsmSubReal a app eqv k s x eqX relX psi)
        eqX
        grM ->
    SubEntails a app eqv x eqX relX phi psi
sliceMorToSubEntails k s ca setX (MkAsmSliceMor _ _ (MkAsmSetMor _ _ hTot _ _ tm hTr) (MkAsmSetMorEq triM)) =
    case mkPairOps k s ca of
        MkPairOps _ _ _ _ pSnd lSnd pp p1L p2L -> case mkB2C k s ca tm pp of
            MkB2C mp lMP -> case mkB2C k s ca pSnd mp of
                MkB2C e lE ->
                    MkSubEntails
                        e
                        ( \rx rp rvx sp -> case kiComb k s ca of
                            Reveal ki Refl -> case apply2 ca pp rx rp of
                                Reveal pr Refl -> case caApply ca pr k of
                                    Reveal pr1 Refl -> case caApply ca pr ki of
                                        Reveal pr2 Refl ->
                                            let rSub =
                                                    MkAsmSubReal
                                                        (asmSetSat setX pr1 rx (p1L rx rp) rvx)
                                                        (satAsmPredSat ca pr2 rp (p2L rx rp) sp)
                                             in case hTot pr rSub of
                                                    MkSomeAsmVal gm ->
                                                        let ev = triM pr rSub (MkAsmCompGr gm (asmSetRefl setX)) (asmSetRefl setX)
                                                         in case caApply ca tm pr of
                                                                Reveal tpr Refl -> case caApply ca tpr ki of
                                                                    Reveal tpr2 Refl -> case apply2 ca e rx rp of
                                                                        Reveal cr Refl -> case apply2 ca mp rx rp of
                                                                            Reveal mpv Refl ->
                                                                                let eAll = caTrans ca (lE rx rp) (useP2Of k s ca mpv tpr (lSnd mpv) (lMP rx rp))
                                                                                 in case hTr pr rSub gm of
                                                                                        MkAsmSubReal _ spPsi ->
                                                                                            satAsmPredResp setX ev (satAsmPredSat ca cr tpr2 eAll spPsi)
                        )

-- ---------------------------------------------------------------------------
-- 3. Regular monomorphisms (equalizers) sub-doctrine
-- ---------------------------------------------------------------------------

{- | Regular monomorphism (equalizer) property for a sub-assembly predicate
@phi@ on @X@: realizers of @phi(v)@ are uniformly computable from realizers of
@v@ in @X@, so the inclusion @S_phi -> X@ reflects realizability.
See Note [Subobjects vs. regular monomorphisms in Asm(A)].
-}
type IsRegMonoPred ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    AsmPred a x ->
    Type
data IsRegMonoPred a app eqv x eqX relX phi where
    MkIsRegMonoPred ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
        foreach (u :: a) ->
        ( forall {v :: x}.
          foreach (rx :: a) ->
          relX v rx ->
          SomeAsmVal a (SatAsmPred a eqv x eqX phi v) ->
          SatAsmPred a eqv x eqX phi v (app u rx)
        ) ->
        IsRegMonoPred a app eqv x eqX relX phi

-- | Equalizer predicate of a parallel pair @g1, g2 : X -> Y@ in @Asm(A)@.
type AsmEqualizerPred ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    a ->
    forall (x :: Type) (y :: Type) ->
    (y -> y -> Type) ->
    (x -> y -> Type) ->
    (x -> y -> Type) ->
    AsmPred a x
data AsmEqualizerPred a eqv k x y eqY gr1 gr2 v r where
    MkAsmEqualizerPred ::
        forall (a :: Type) (eqv :: a -> a -> Type) (k :: a) (x :: Type) (y :: Type) (eqY :: y -> y -> Type) (gr1 :: x -> y -> Type) (gr2 :: x -> y -> Type) {v :: x} {r :: a}.
        eqv r k ->
        (forall {w1 :: y} {w2 :: y}. gr1 v w1 -> gr2 v w2 -> eqY w1 w2) ->
        AsmEqualizerPred a eqv k x y eqY gr1 gr2 v r

-- | Every equalizer predicate is a regular monomorphism predicate in @Asm(A)@.
asmEqualizerIsRegMono ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (gr1 :: x -> y -> Type) (gr2 :: x -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsRegMonoPred a app eqv x eqX relX (AsmEqualizerPred a eqv k x y eqY gr1 gr2)
asmEqualizerIsRegMono k _ ca = case mkConstC k ca k of
    MkConstC ck lCK ->
        MkIsRegMonoPred
            ck
            ( \rx _ (MkSomeAsmVal (MkSatAsmPred ev _ _ (MkAsmEqualizerPred _ hEq))) ->
                case caApply ca ck rx of
                    Reveal _ Refl -> MkSatAsmPred ev k (lCK rx) (MkAsmEqualizerPred (caRefl ca k) hEq)
            )

-- ---------------------------------------------------------------------------
-- 4. Heyting prealgebra structure on Sub_(Asm(A))(X)
-- ---------------------------------------------------------------------------

-- | Top predicate @Top@ on @X@.
type SubTop :: forall (a :: Type) (x :: Type) -> AsmPred a x
data SubTop a x v r where
    MkSubTop :: forall (a :: Type) (x :: Type) {v :: x} {r :: a}. SubTop a x v r

-- | Universal property of @Top@: @phi |-_X Top@.
subTopIntro ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX phi (SubTop a x)
subTopIntro k _ ca setX = case mkK2C k ca k of
    MkK2C c _ ->
        MkSubEntails
            c
            ( \rx rp _ _ -> case apply2 ca c rx rp of
                Reveal cr Refl -> satAsmPredIntro ca setX cr MkSubTop
            )

-- | Bottom predicate @Bot@ on @X@ (empty).
type SubBot :: forall (a :: Type) (x :: Type) -> AsmPred a x
data SubBot a x v r

-- | Universal property of @Bot@: @Bot |-_X psi@.
subBotElim ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEntails a app eqv x eqX relX (SubBot a x) psi
subBotElim k _ ca = case mkK2C k ca k of
    MkK2C c _ ->
        MkSubEntails c (\_ _ _ (MkSatAsmPred _ _ _ bot) -> case bot of {})

-- | Conjunction @phi /\ psi@ in @Sub_(Asm(A))(X)@.
type SubAnd ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    AsmPred a x ->
    AsmPred a x ->
    AsmPred a x
data SubAnd a app eqv k s x eqX phi psi v r where
    MkSubAnd ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) {v :: x} {r :: a}.
        SatAsmPred a eqv x eqX phi v (P1 app k r) ->
        SatAsmPred a eqv x eqX psi v (P2 app k s r) ->
        SubAnd a app eqv k s x eqX phi psi v r

-- | First projection: @phi /\ psi |-_X phi@.
subAndProj1 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX phi psi) phi
subAndProj1 k s ca setX = case mkPairOps k s ca of
    MkPairOps _ _ pFst lFst _ _ _ _ _ -> case mkConstC k ca pFst of
        MkConstC c lC ->
            MkSubEntails
                c
                ( \rx rp _ (MkSatAsmPred ev r0 er (MkSubAnd sp1 _)) ->
                    case caApply ca r0 k of
                        Reveal r01 Refl -> case apply2 ca c rx rp of
                            Reveal cr Refl ->
                                let eAll = caTrans ca (caAppL ca rp (lC rx)) (caTrans ca (lFst rp) (p1Eq k ca rp r0 er))
                                 in satAsmPredResp setX (asmSetSym setX ev) (satAsmPredSat ca cr r01 eAll sp1)
                )

-- | Second projection: @phi /\ psi |-_X psi@.
subAndProj2 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX phi psi) psi
subAndProj2 k s ca setX = case mkPairOps k s ca of
    MkPairOps _ _ _ _ pSnd lSnd _ _ _ -> case mkConstC k ca pSnd of
        MkConstC c lC ->
            MkSubEntails
                c
                ( \rx rp _ (MkSatAsmPred ev r0 er (MkSubAnd _ sp2)) ->
                    case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca r0 ki of
                            Reveal r02 Refl -> case apply2 ca c rx rp of
                                Reveal cr Refl ->
                                    let eAll = caTrans ca (caAppL ca rp (lC rx)) (caTrans ca (lSnd rp) (p2Eq k s ca rp r0 er))
                                     in satAsmPredResp setX (asmSetSym setX ev) (satAsmPredSat ca cr r02 eAll sp2)
                )

-- | Conjunction introduction: @chi |-_X phi@ and @chi |-_X psi@ imply @chi |-_X phi /\ psi@.
subAndIntro ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (chi :: AsmPred a x) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX chi phi ->
    SubEntails a app eqv x eqX relX chi psi ->
    SubEntails a app eqv x eqX relX chi (SubAnd a app eqv k s x eqX phi psi)
subAndIntro k s ca setX (MkSubEntails e1 h1) (MkSubEntails e2 h2) =
    case mkPairOps k s ca of
        po -> case mkFork2C k s ca po e1 e2 of
            MkFork2C c lF1 lF2 ->
                MkSubEntails
                    c
                    ( \rx rp rvx sc -> case kiComb k s ca of
                        Reveal ki Refl -> case apply2 ca e1 rx rp of
                            Reveal r1 Refl -> case apply2 ca e2 rx rp of
                                Reveal r2 Refl -> case apply2 ca c rx rp of
                                    Reveal cr Refl -> case caApply ca cr k of
                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                            Reveal cr2 Refl ->
                                                satAsmPredIntro
                                                    ca
                                                    setX
                                                    cr
                                                    ( MkSubAnd
                                                        (satAsmPredSat ca cr1 r1 (lF1 rx rp) (h1 rx rp rvx sc))
                                                        (satAsmPredSat ca cr2 r2 (lF2 rx rp) (h2 rx rp rvx sc))
                                                    )
                    )

{- | Disjunction @phi \/ psi@ in @Sub_(Asm(A))(X)@ using Church-boolean tags
@K@ (left) and @K I@ (right).
-}
type SubOr ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    AsmPred a x ->
    AsmPred a x ->
    AsmPred a x
data SubOr a app eqv k s x eqX phi psi v r where
    MkSubOrL ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) {v :: x} {r :: a}.
        eqv (P1 app k r) k ->
        SatAsmPred a eqv x eqX phi v (P2 app k s r) ->
        SubOr a app eqv k s x eqX phi psi v r
    MkSubOrR ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) {v :: x} {r :: a}.
        eqv (P1 app k r) (app k (app (app s k) k)) ->
        SatAsmPred a eqv x eqX psi v (P2 app k s r) ->
        SubOr a app eqv k s x eqX phi psi v r

-- | Left injection: @phi |-_X phi \/ psi@.
subOrInl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX phi (SubOr a app eqv k s x eqX phi psi)
subOrInl k s ca setX = case mkPairOps k s ca of
    MkPairOps _ _ _ _ _ _ pp p1L p2L -> case caApply ca pp k of
        Reveal ppk Refl -> case mkConstC k ca ppk of
            MkConstC c lC ->
                MkSubEntails
                    c
                    ( \rx rp _ sp -> case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca ppk rp of
                            Reveal pkr Refl -> case apply2 ca c rx rp of
                                Reveal cr Refl -> case caApply ca cr ki of
                                    Reveal cr2 Refl ->
                                        let eCr = caAppL ca rp (lC rx)
                                            e1 = caTrans ca (p1Eq k ca cr pkr eCr) (p1L k rp)
                                            e2 = caTrans ca (p2Eq k s ca cr pkr eCr) (p2L k rp)
                                         in satAsmPredIntro ca setX cr (MkSubOrL e1 (satAsmPredSat ca cr2 rp e2 sp))
                    )

-- | Right injection: @psi |-_X phi \/ psi@.
subOrInr ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX psi (SubOr a app eqv k s x eqX phi psi)
subOrInr k s ca setX = case kiComb k s ca of
    Reveal ki Refl -> case mkPairOps k s ca of
        MkPairOps _ _ _ _ _ _ pp p1L p2L -> case caApply ca pp ki of
            Reveal ppki Refl -> case mkConstC k ca ppki of
                MkConstC c lC ->
                    MkSubEntails
                        c
                        ( \rx rp _ sp -> case caApply ca ppki rp of
                            Reveal pkir Refl -> case apply2 ca c rx rp of
                                Reveal cr Refl -> case caApply ca cr ki of
                                    Reveal cr2 Refl ->
                                        let eCr = caAppL ca rp (lC rx)
                                            e1 = caTrans ca (p1Eq k ca cr pkir eCr) (p1L ki rp)
                                            e2 = caTrans ca (p2Eq k s ca cr pkir eCr) (p2L ki rp)
                                         in satAsmPredIntro ca setX cr (MkSubOrR e1 (satAsmPredSat ca cr2 rp e2 sp))
                        )

-- | Disjunction elimination: @phi |-_X chi@ and @psi |-_X chi@ imply @phi \/ psi |-_X chi@.
subOrElim ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) (chi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX phi chi ->
    SubEntails a app eqv x eqX relX psi chi ->
    SubEntails a app eqv x eqX relX (SubOr a app eqv k s x eqX phi psi) chi
subOrElim k s ca setX (MkSubEntails eL hL) (MkSubEntails eR hR) =
    -- Build c rx rp ~ (P1 rp) (eL rx) (eR rx) (P2 rp)
    case mkPairOps k s ca of
        MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ -> case mkArg21C k ca of
            MkArg21C a1 l1 -> case mkArg22C k s ca of
                MkArg22C a2 l2 -> case mkB2C k s ca pFst a2 of
                    MkB2C tagC lTag -> case mkB2C k s ca pSnd a2 of
                        MkB2C valC lVal -> case mkB2C k s ca eL a1 of
                            MkB2C lBranch lLB -> case mkB2C k s ca eR a1 of
                                MkB2C rBranch lRB -> case mkS2C k s ca tagC lBranch of
                                    MkS2C step1 lS1 -> case mkS2C k s ca step1 rBranch of
                                        MkS2C step2 lS2 -> case mkS2C k s ca step2 valC of
                                            MkS2C c lC ->
                                                MkSubEntails
                                                    c
                                                    ( \rx rp rvx (MkSatAsmPred ev r0 er orW) ->
                                                        case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r0 ki of
                                                                Reveal r02 Refl -> case caApply ca eL rx of
                                                                    Reveal eLx Refl -> case caApply ca eR rx of
                                                                        Reveal eRx Refl -> case apply2 ca a2 rx rp of
                                                                            Reveal a2v Refl -> case apply2 ca c rx rp of
                                                                                Reveal cr Refl ->
                                                                                    let eTag = caTrans ca (lTag rx rp) (caTrans ca (useP1Of k ca a2v rp (lFst a2v) (l2 rx rp)) (p1Eq k ca rp r0 er))
                                                                                        eVal = caTrans ca (lVal rx rp) (caTrans ca (useP2Of k s ca a2v rp (lSnd a2v) (l2 rx rp)) (p2Eq k s ca rp r0 er))
                                                                                        eL' = useB2 ca eL (lLB rx rp) (l1 rx rp)
                                                                                        eR' = useB2 ca eR (lRB rx rp) (l1 rx rp)
                                                                                     in case orW of
                                                                                            MkSubOrL eTagK spL ->
                                                                                                case caApply ca k eLx of
                                                                                                    Reveal kel Refl -> case caApply ca eLx r02 of
                                                                                                        Reveal resL Refl ->
                                                                                                            let eT1 = useS2 ca lBranch rx rp k (lS1 rx rp) (caTrans ca eTag eTagK) eL'
                                                                                                                eT2 = caTrans ca (useS2 ca rBranch rx rp kel (lS2 rx rp) eT1 eR') (caK ca @eRx eLx)
                                                                                                                eAll = useS2 ca valC rx rp eLx (lC rx rp) eT2 eVal
                                                                                                             in satAsmPredSat ca cr resL eAll (hL rx r02 rvx (satAsmPredResp setX (asmSetSym setX ev) spL))
                                                                                            MkSubOrR eTagKI spR ->
                                                                                                case caApply ca s k of
                                                                                                    Reveal sk Refl -> case caApply ca sk k of
                                                                                                        Reveal skk Refl -> case caApply ca k eRx of
                                                                                                            Reveal ker Refl -> case caApply ca ki eLx of
                                                                                                                Reveal kiel Refl -> case caApply ca eRx r02 of
                                                                                                                    Reveal resR Refl ->
                                                                                                                        let eI = caTrans ca (caS ca k k eRx) (caK ca @ker eRx)
                                                                                                                            eT1 = useS2 ca lBranch rx rp ki (lS1 rx rp) (caTrans ca eTag eTagKI) eL'
                                                                                                                            eT2 = caTrans ca (useS2 ca rBranch rx rp kiel (lS2 rx rp) eT1 eR') (caTrans ca (caAppL ca eRx (caK ca @eLx skk)) eI)
                                                                                                                            eAll = useS2 ca valC rx rp eRx (lC rx rp) eT2 eVal
                                                                                                                         in satAsmPredSat ca cr resR eAll (hR rx r02 rvx (satAsmPredResp setX (asmSetSym setX ev) spR))
                                                    )

-- | Heyting implication @phi ==> psi@ in @Sub_(Asm(A))(X)@.
type SubImp ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    AsmPred a x ->
    AsmPred a x ->
    AsmPred a x
data SubImp a app eqv x eqX phi psi v r where
    MkSubImp ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x) {v :: x} {r :: a}.
        (foreach (rp :: a) -> SatAsmPred a eqv x eqX phi v rp -> SatAsmPred a eqv x eqX psi v (app r rp)) ->
        SubImp a app eqv x eqX phi psi v r

-- | Implication elimination (modus ponens): @(phi ==> psi) /\ phi |-_X psi@.
subImpEval ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX (SubImp a app eqv x eqX phi psi) phi) psi
subImpEval k s ca setX = case mkPairOps k s ca of
    MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ -> case mkS1C s ca pFst pSnd of
        MkS1C ev lEv -> case mkConstC k ca ev of
            MkConstC c lC ->
                MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred ev0 r0 er (MkSubAnd (MkSatAsmPred ev1 rImp eImp (MkSubImp hImp)) spPhi)) ->
                        case kiComb k s ca of
                            Reveal ki Refl -> case caApply ca r0 ki of
                                Reveal r02 Refl -> case caApply ca rImp r02 of
                                    Reveal res Refl -> case apply2 ca c rx rp of
                                        Reveal cr Refl ->
                                            let e1 = caTrans ca (lFst rp) (caTrans ca (p1Eq k ca rp r0 er) eImp)
                                                e2 = caTrans ca (lSnd rp) (p2Eq k s ca rp r0 er)
                                                eAll = caTrans ca (caAppL ca rp (lC rx)) (useS1 ca pSnd rp rImp (lEv rp) e1 e2)
                                                spPhi' = satAsmPredResp setX ev1 spPhi
                                             in satAsmPredResp setX (asmSetSym setX (asmSetTrans setX ev0 ev1)) (satAsmPredSat ca cr res eAll (hImp r02 spPhi'))
                    )

-- | Implication introduction (currying): @chi /\ phi |-_X psi@ implies @chi |-_X phi ==> psi@.
subImpIntro ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (chi :: AsmPred a x) (phi :: AsmPred a x) (psi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX chi phi) psi ->
    SubEntails a app eqv x eqX relX chi (SubImp a app eqv x eqX phi psi)
subImpIntro k s ca setX (MkSubEntails e hE) =
    -- Build c rx rc rp ~ e rx (pp rc rp)
    case mkPairOps k s ca of
        MkPairOps _ _ _ _ _ _ pp p1L p2L -> case mkArg31C k s ca of
            MkArg31C a1 l1 -> case mkArg32C k ca of
                MkArg32C a2 l2 -> case mkArg33C k s ca of
                    MkArg33C a3 l3 -> case mkB3C k s ca e a1 of
                        MkB3C e1 lE1 -> case mkB3C k s ca pp a2 of
                            MkB3C pp2 lPP2 -> case mkS3C k s ca pp2 a3 of
                                MkS3C pair23 lP23 -> case mkS3C k s ca e1 pair23 of
                                    MkS3C c lC ->
                                        MkSubEntails
                                            c
                                            ( \rx rc rvx sChi -> case apply2 ca c rx rc of
                                                Reveal crc Refl ->
                                                    satAsmPredIntro
                                                        ca
                                                        setX
                                                        crc
                                                        ( MkSubImp
                                                            ( \rp sPhi -> case kiComb k s ca of
                                                                Reveal ki Refl -> case apply2 ca pp rc rp of
                                                                    Reveal pr Refl -> case caApply ca pr k of
                                                                        Reveal pr1 Refl -> case caApply ca pr ki of
                                                                            Reveal pr2 Refl -> case caApply ca e rx of
                                                                                Reveal erx Refl -> case caApply ca erx pr of
                                                                                    Reveal res Refl -> case caApply ca crc rp of
                                                                                        Reveal out Refl -> case caApply ca pp rc of
                                                                                            Reveal pprc Refl ->
                                                                                                let sAnd =
                                                                                                        satAsmPredIntro
                                                                                                            ca
                                                                                                            setX
                                                                                                            pr
                                                                                                            ( MkSubAnd
                                                                                                                (satAsmPredSat ca pr1 rc (p1L rc rp) sChi)
                                                                                                                (satAsmPredSat ca pr2 rp (p2L rc rp) sPhi)
                                                                                                            )
                                                                                                    ePair = useS3 ca a3 rx rc rp pprc (lP23 rx rc rp) (useB3 ca pp (lPP2 rx rc rp) (l2 rx rc rp)) (l3 rx rc rp)
                                                                                                    eAll = useS3 ca pair23 rx rc rp erx (lC rx rc rp) (useB3 ca e (lE1 rx rc rp) (l1 rx rc rp)) ePair
                                                                                                 in satAsmPredSat ca out res eAll (hE rx pr rvx sAnd)
                                                            )
                                                        )
                                            )

-- | Packaged Heyting prealgebra structure on @Sub_(Asm(A))(X)@.
type AsmHeytingPrealg ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    Type
data AsmHeytingPrealg a app k s eqv x eqX relX where
    MkAsmHeytingPrealg ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
        (forall (phi :: AsmPred a x). SubEntails a app eqv x eqX relX phi phi) ->
        (forall (phi :: AsmPred a x) (psi :: AsmPred a x) (chi :: AsmPred a x). SubEntails a app eqv x eqX relX phi psi -> SubEntails a app eqv x eqX relX psi chi -> SubEntails a app eqv x eqX relX phi chi) ->
        (forall (phi :: AsmPred a x). SubEntails a app eqv x eqX relX phi (SubTop a x)) ->
        (forall (psi :: AsmPred a x). SubEntails a app eqv x eqX relX (SubBot a x) psi) ->
        (forall (phi :: AsmPred a x) (psi :: AsmPred a x). SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX phi psi) phi) ->
        (forall (phi :: AsmPred a x) (psi :: AsmPred a x). SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX phi psi) psi) ->
        (forall (chi :: AsmPred a x) (phi :: AsmPred a x) (psi :: AsmPred a x). SubEntails a app eqv x eqX relX chi phi -> SubEntails a app eqv x eqX relX chi psi -> SubEntails a app eqv x eqX relX chi (SubAnd a app eqv k s x eqX phi psi)) ->
        (forall (phi :: AsmPred a x) (psi :: AsmPred a x). SubEntails a app eqv x eqX relX phi (SubOr a app eqv k s x eqX phi psi)) ->
        (forall (phi :: AsmPred a x) (psi :: AsmPred a x). SubEntails a app eqv x eqX relX psi (SubOr a app eqv k s x eqX phi psi)) ->
        (forall (phi :: AsmPred a x) (psi :: AsmPred a x) (chi :: AsmPred a x). SubEntails a app eqv x eqX relX phi chi -> SubEntails a app eqv x eqX relX psi chi -> SubEntails a app eqv x eqX relX (SubOr a app eqv k s x eqX phi psi) chi) ->
        (forall (phi :: AsmPred a x) (psi :: AsmPred a x). SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX (SubImp a app eqv x eqX phi psi) phi) psi) ->
        (forall (chi :: AsmPred a x) (phi :: AsmPred a x) (psi :: AsmPred a x). SubEntails a app eqv x eqX relX (SubAnd a app eqv k s x eqX chi phi) psi -> SubEntails a app eqv x eqX relX chi (SubImp a app eqv x eqX phi psi)) ->
        AsmHeytingPrealg a app k s eqv x eqX relX

-- | Every assembly @X@ has Heyting prealgebra structure on @Sub_(Asm(A))(X)@.
asmHeytingPrealg ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    AsmHeytingPrealg a app k s eqv x eqX relX
asmHeytingPrealg k s ca setX =
    MkAsmHeytingPrealg
        (subRefl k s ca)
        (subTrans k s ca)
        (subTopIntro k s ca setX)
        (subBotElim k s ca)
        (subAndProj1 k s ca setX)
        (subAndProj2 k s ca setX)
        (subAndIntro k s ca setX)
        (subOrInl k s ca setX)
        (subOrInr k s ca setX)
        (subOrElim k s ca setX)
        (subImpEval k s ca setX)
        (subImpIntro k s ca setX)

-- ---------------------------------------------------------------------------
-- 5. Reindexing f* : Sub(Y) -> Sub(X) and preservation of Heyting connectives
-- ---------------------------------------------------------------------------

-- | Reindexing @f*(psi)@ of a predicate @psi@ on @Y@ along @f : X -> Y@.
type SubReidx ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (y -> y -> Type) ->
    (x -> y -> Type) ->
    AsmPred a y ->
    AsmPred a x
data SubReidx a eqv x y eqY grF psi vx r where
    MkSubReidx ::
        forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (y :: Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y) {vx :: x} {vy :: y} {r :: a}.
        grF vx vy ->
        SatAsmPred a eqv y eqY psi vy r ->
        SubReidx a eqv x y eqY grF psi vx r

-- | Monotonicity of @f*@: @psi1 |-_Y psi2@ implies @f*(psi1) |-_X f*(psi2)@.
subReidxMono ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi1 :: AsmPred a y) (psi2 :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv y eqY relY psi1 psi2 ->
    SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi1) (SubReidx a eqv x y eqY grF psi2)
subReidxMono k s ca (MkAsmSetMor setX setY _ _ hClF tf hTrF) (MkSubEntails e hE) =
    case mkCompC k s ca e tf of
        MkCompC c lC ->
            MkSubEntails
                c
                ( \rx rp rvx (MkSatAsmPred ev r0 er (MkSubReidx fv sp1)) ->
                    let fv' = hClF rx (asmSetResp setX rx ev rvx) (asmSetSym setX ev) (asmSetRefl setY) fv
                     in case caApply ca tf rx of
                            Reveal ry Refl -> case apply2 ca e ry r0 of
                                Reveal res Refl -> case apply2 ca c rx rp of
                                    Reveal cr Refl -> case caApply ca e ry of
                                        Reveal ery Refl ->
                                            let rvy = hTrF rx rvx fv'
                                                eAll' = caTrans ca (caAppL ca rp (lC rx)) (caAppR ca ery er)
                                             in satAsmPredIntro ca setX cr (MkSubReidx fv' (satAsmPredSat ca cr res eAll' (hE ry r0 rvy sp1)))
                )

-- | Functoriality of @f*@ on identities: @id*(phi) -||-_X phi@.
subReidxId ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    SubEquiv a app eqv x eqX relX (SubReidx a eqv x x eqX eqX phi) phi
subReidxId k s ca setX = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkSubEquiv
            ( MkSubEntails
                c
                ( \rx rp _ (MkSatAsmPred ev r0 er (MkSubReidx ex sp)) -> case apply2 ca c rx rp of
                    Reveal cr Refl ->
                        satAsmPredResp setX (asmSetSym setX (asmSetTrans setX ev ex)) (satAsmPredSat ca cr r0 (caTrans ca (lC rx rp) er) sp)
                )
            )
            ( MkSubEntails
                c
                ( \rx rp _ sp -> case apply2 ca c rx rp of
                    Reveal cr Refl ->
                        satAsmPredIntro ca setX cr (MkSubReidx (asmSetRefl setX) (satAsmPredSat ca cr rp (lC rx rp) sp))
                )
            )

-- | Functoriality of @f*@ on composition: @(f ; g)*(chi) -||-_X f*(g*(chi))@.
subReidxComp ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (grF :: x -> y -> Type) (grG :: y -> z -> Type) (chi :: AsmPred a z).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    AsmSetMor a app eqv y eqY relY z eqZ relZ grG ->
    SubEquiv a app eqv x eqX relX (SubReidx a eqv x z eqZ (AsmCompGr x y z grF grG) chi) (SubReidx a eqv x y eqY grF (SubReidx a eqv y z eqZ grG chi))
subReidxComp k s ca (MkAsmSetMor setX setY _ _ hClF _ _) (MkAsmSetMor _ _ _ _ _ _ _) = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkSubEquiv
            ( MkSubEntails
                c
                ( \rx rp rvx (MkSatAsmPred ev r0 er (MkSubReidx (MkAsmCompGr fv gv) sp)) -> case apply2 ca c rx rp of
                    Reveal cr Refl ->
                        let fv' = hClF rx (asmSetResp setX rx ev rvx) (asmSetSym setX ev) (asmSetRefl setY) fv
                         in satAsmPredIntro ca setX cr (MkSubReidx fv' (satAsmPredIntro ca setY cr (MkSubReidx gv (satAsmPredSat ca cr r0 (caTrans ca (lC rx rp) er) sp))))
                )
            )
            ( MkSubEntails
                c
                ( \rx rp rvx (MkSatAsmPred ev _ er (MkSubReidx fv (MkSatAsmPred ey r1 er1 (MkSubReidx gv sp)))) -> case apply2 ca c rx rp of
                    Reveal cr Refl ->
                        let fv' = hClF rx (asmSetResp setX rx ev rvx) (asmSetSym setX ev) ey fv
                         in satAsmPredIntro ca setX cr (MkSubReidx (MkAsmCompGr fv' gv) (satAsmPredSat ca cr r1 (caTrans ca (lC rx rp) (caTrans ca er er1)) sp))
                )
            )

-- | Regular monomorphisms are stable under reindexing @f*@.
asmRegMonoStableReidx ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    IsRegMonoPred a app eqv y eqY relY psi ->
    IsRegMonoPred a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi)
asmRegMonoStableReidx k s ca (MkAsmSetMor setX setY _ _ hClF tf hTrF) (MkIsRegMonoPred u hU) =
    case mkCompC k s ca u tf of
        MkCompC c lC ->
            MkIsRegMonoPred
                c
                ( \rx rvx (MkSomeAsmVal (MkSatAsmPred ev _ _ (MkSubReidx fv sp))) ->
                    let fv' = hClF rx (asmSetResp setX rx ev rvx) (asmSetSym setX ev) (asmSetRefl setY) fv
                     in case caApply ca tf rx of
                            Reveal ry Refl -> case caApply ca u ry of
                                Reveal ury Refl -> case caApply ca c rx of
                                    Reveal cr Refl ->
                                        satAsmPredIntro ca setX cr (MkSubReidx fv' (satAsmPredSat ca cr ury (lC rx) (hU ry (hTrF rx rvx fv') (MkSomeAsmVal sp))))
                )

-- | @f*@ preserves @Top@.
subReidxTop ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEquiv a app eqv x eqX relX (SubReidx a eqv x y eqY grF (SubTop a y)) (SubTop a x)
subReidxTop k s ca (MkAsmSetMor setX setY hTotF _ _ _ _) = case mkK2C k ca k of
    MkK2C c _ ->
        MkSubEquiv
            (subTopIntro k s ca setX)
            ( MkSubEntails
                c
                ( \rx rp rvx _ -> case hTotF rx rvx of
                    MkSomeAsmVal fv -> case apply2 ca c rx rp of
                        Reveal cr Refl -> satAsmPredIntro ca setX cr (MkSubReidx fv (satAsmPredIntro ca setY cr MkSubTop))
                )
            )

-- | @f*@ preserves @Bot@.
subReidxBot ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEquiv a app eqv x eqX relX (SubReidx a eqv x y eqY grF (SubBot a y)) (SubBot a x)
subReidxBot k s ca = case mkK2C k ca k of
    MkK2C c _ ->
        MkSubEquiv
            (MkSubEntails c (\_ _ _ (MkSatAsmPred _ _ _ (MkSubReidx _ (MkSatAsmPred _ _ _ bot))) -> case bot of {}))
            (subBotElim k s ca)

-- | @f*@ preserves binary conjunction @/\@.
subReidxAnd ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi1 :: AsmPred a y) (psi2 :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEquiv a app eqv x eqX relX (SubReidx a eqv x y eqY grF (SubAnd a app eqv k s y eqY psi1 psi2)) (SubAnd a app eqv k s x eqX (SubReidx a eqv x y eqY grF psi1) (SubReidx a eqv x y eqY grF psi2))
subReidxAnd k s ca morF@(MkAsmSetMor setX setY _ hFuncF hClF _ _) =
    let lr =
            subAndIntro
                k
                s
                ca
                setX
                (subReidxMono k s ca morF (subAndProj1 k s ca setY))
                (subReidxMono k s ca morF (subAndProj2 k s ca setY))
        rl = case mkArg22C k s ca of
            MkArg22C c lC ->
                MkSubEntails
                    c
                    ( \rx rp rvx (MkSatAsmPred ev r0 er (MkSubAnd (MkSatAsmPred ev1 r1 e1 (MkSubReidx fv1 sp1)) (MkSatAsmPred ev2 r2 e2 (MkSubReidx fv2 sp2)))) ->
                        case kiComb k s ca of
                            Reveal ki Refl -> case apply2 ca c rx rp of
                                Reveal cr Refl -> case caApply ca cr k of
                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                        Reveal cr2 Refl ->
                                            let ex1 = asmSetTrans setX ev ev1
                                                ex2 = asmSetTrans setX ev ev2
                                                fv1' = hClF rx (asmSetResp setX rx ex1 rvx) (asmSetSym setX ex1) (asmSetRefl setY) fv1
                                                fv2' = hClF rx (asmSetResp setX rx ex2 rvx) (asmSetSym setX ex2) (asmSetRefl setY) fv2
                                                ey = hFuncF rx rx rvx rvx (asmSetRefl setX) fv2' fv1'
                                                eCr = caTrans ca (lC rx rp) er
                                                eLeft = caTrans ca (p1Eq k ca cr r0 eCr) e1
                                                eRight = caTrans ca (p2Eq k s ca cr r0 eCr) e2
                                             in satAsmPredIntro
                                                    ca
                                                    setX
                                                    cr
                                                    ( MkSubReidx
                                                        fv1'
                                                        ( satAsmPredIntro
                                                            ca
                                                            setY
                                                            cr
                                                            ( MkSubAnd
                                                                (satAsmPredSat ca cr1 r1 eLeft sp1)
                                                                (satAsmPredResp setY ey (satAsmPredSat ca cr2 r2 eRight sp2))
                                                            )
                                                        )
                                                    )
                    )
     in MkSubEquiv lr rl

-- | @f*@ preserves binary disjunction @\/@.
subReidxOr ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi1 :: AsmPred a y) (psi2 :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEquiv a app eqv x eqX relX (SubReidx a eqv x y eqY grF (SubOr a app eqv k s y eqY psi1 psi2)) (SubOr a app eqv k s x eqX (SubReidx a eqv x y eqY grF psi1) (SubReidx a eqv x y eqY grF psi2))
subReidxOr k s ca morF@(MkAsmSetMor setX setY _ _ hClF _ _) =
    let rl =
            subOrElim
                k
                s
                ca
                setX
                (subReidxMono k s ca morF (subOrInl k s ca setY))
                (subReidxMono k s ca morF (subOrInr k s ca setY))
        lr = case mkArg22C k s ca of
            MkArg22C c lC ->
                MkSubEntails
                    c
                    ( \rx rp rvx (MkSatAsmPred ev _ er (MkSubReidx fv (MkSatAsmPred ey r1 e1 orW))) ->
                        case kiComb k s ca of
                            Reveal ki Refl -> case apply2 ca c rx rp of
                                Reveal cr Refl -> case caApply ca cr ki of
                                    Reveal cr2 Refl -> case caApply ca r1 ki of
                                        Reveal r12 Refl ->
                                            let fv' = hClF rx (asmSetResp setX rx ev rvx) (asmSetSym setX ev) ey fv
                                                eCr = caTrans ca (lC rx rp) (caTrans ca er e1)
                                             in case orW of
                                                    MkSubOrL eTagK spL ->
                                                        satAsmPredIntro
                                                            ca
                                                            setX
                                                            cr
                                                            ( MkSubOrL
                                                                (caTrans ca (p1Eq k ca cr r1 eCr) eTagK)
                                                                (satAsmPredIntro ca setX cr2 (MkSubReidx fv' (satAsmPredSat ca cr2 r12 (p2Eq k s ca cr r1 eCr) spL)))
                                                            )
                                                    MkSubOrR eTagKI spR ->
                                                        satAsmPredIntro
                                                            ca
                                                            setX
                                                            cr
                                                            ( MkSubOrR
                                                                (caTrans ca (p1Eq k ca cr r1 eCr) eTagKI)
                                                                (satAsmPredIntro ca setX cr2 (MkSubReidx fv' (satAsmPredSat ca cr2 r12 (p2Eq k s ca cr r1 eCr) spR)))
                                                            )
                    )
     in MkSubEquiv lr rl

-- | @f*@ preserves Heyting implication @==>@.
subReidxImp ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi1 :: AsmPred a y) (psi2 :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEquiv a app eqv x eqX relX (SubReidx a eqv x y eqY grF (SubImp a app eqv y eqY psi1 psi2)) (SubImp a app eqv x eqX (SubReidx a eqv x y eqY grF psi1) (SubReidx a eqv x y eqY grF psi2))
subReidxImp k s ca morF@(MkAsmSetMor setX setY hTotF hFuncF hClF _ _) =
    let lr =
            subImpIntro
                k
                s
                ca
                setX
                ( subTrans
                    k
                    s
                    ca
                    (case subReidxAnd k s ca morF of MkSubEquiv _ rlAnd -> rlAnd)
                    (subReidxMono k s ca morF (subImpEval k s ca setY))
                )
        rl = case mkArg22C k s ca of
            MkArg22C c lC ->
                MkSubEntails
                    c
                    ( \rx rp rvx (MkSatAsmPred ev _ er (MkSubImp hImp)) ->
                        case hTotF rx rvx of
                            MkSomeAsmVal fv -> case apply2 ca c rx rp of
                                Reveal cr Refl ->
                                    satAsmPredIntro
                                        ca
                                        setX
                                        cr
                                        ( MkSubReidx
                                            fv
                                            ( satAsmPredIntro
                                                ca
                                                setY
                                                cr
                                                ( MkSubImp
                                                    ( \rq sp1 ->
                                                        let fv0 = hClF rx rvx ev (asmSetRefl setY) fv
                                                            sRe1 = satAsmPredIntro ca setX rq (MkSubReidx fv0 sp1)
                                                         in case caApply ca cr rq of
                                                                Reveal crq Refl -> case hImp rq sRe1 of
                                                                    MkSatAsmPred ev2 r2 e2 (MkSubReidx fv2 sp2) ->
                                                                        let ex2 = asmSetTrans setX ev ev2
                                                                            fv2' = hClF rx (asmSetResp setX rx ex2 rvx) (asmSetSym setX ex2) (asmSetRefl setY) fv2
                                                                            ey = hFuncF rx rx rvx rvx (asmSetRefl setX) fv2' fv
                                                                            eAll = caTrans ca (caAppL ca rq (caTrans ca (lC rx rp) er)) e2
                                                                         in satAsmPredResp setY ey (satAsmPredSat ca crq r2 eAll sp2)
                                                    )
                                                )
                                            )
                                        )
                    )
     in MkSubEquiv lr rl

-- ---------------------------------------------------------------------------
-- 6. Regular image factorization and existential quantification (Exists_f -| f*)
-- ---------------------------------------------------------------------------

-- | Regular image predicate @Im(h)@ on @Y@ for any morphism @h : Z -> Y@.
type AsmImPred ::
    forall (a :: Type) (z :: Type) ->
    (z -> a -> Type) ->
    forall (y :: Type) ->
    (z -> y -> Type) ->
    AsmPred a y
data AsmImPred a z relZ y grH vy r where
    MkAsmImPred ::
        forall (a :: Type) (z :: Type) (relZ :: z -> a -> Type) (y :: Type) (grH :: z -> y -> Type) {vz :: z} {vy :: y} {r :: a}.
        grH vz vy ->
        relZ vz r ->
        AsmImPred a z relZ y grH vy r

-- | Regular image assembly @Im(h)@ of a morphism @h : Z -> Y@.
asmImObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
    AsmSet a eqv y eqY (AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH))
asmImObj k s ca morH = asmSubObj k s ca (asmSetMorCod morH)

-- | Monic half of the regular image factorization: @Im(h) -> Y@.
asmImIncl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
    AsmSetMor a app eqv y eqY (AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH)) y eqY relY eqY
asmImIncl k s ca morH = asmSubIncl k s ca (asmSetMorCod morH)

-- | Regular-epimorphic half of the image factorization: @Z ->> Im(h)@.
asmRegEpiFactor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
    AsmSetMor a app eqv z eqZ relZ y eqY (AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH)) grH
asmRegEpiFactor k s ca morH@(MkAsmSetMor setZ setY hTot hFunc hCl th hTr) =
    let imY = asmImObj k s ca morH
     in case mkPairOps k s ca of
            po@(MkPairOps ic lawI _ _ _ _ _ _ _) -> case mkFork1C k s ca po th ic of
                MkFork1C fc lF1 lF2 ->
                    MkAsmSetMor
                        setZ
                        imY
                        hTot
                        hFunc
                        hCl
                        fc
                        ( \rz rvz gh -> case kiComb k s ca of
                            Reveal ki Refl -> case caApply ca th rz of
                                Reveal rhy Refl -> case caApply ca fc rz of
                                    Reveal cr Refl -> case caApply ca cr k of
                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                            Reveal cr2 Refl ->
                                                MkAsmSubReal
                                                    (asmSetSat setY cr1 rhy (lF1 rz) (hTr rz rvz gh))
                                                    (satAsmPredIntro ca setY cr2 (MkAsmImPred gh (asmSetSat setZ cr2 rz (caTrans ca (lF2 rz) (lawI rz)) rvz)))
                        )

-- | Factorization equation: @asmRegEpiFactor h ; asmImIncl h = h@.
asmImFactorEq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
    AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
    AsmSetMorEq a z relZ y eqY (AsmCompGr z y y grH eqY) grH
asmImFactorEq (MkAsmSetMor setZ setY _ hFunc _ _ _) =
    MkAsmSetMorEq (\rz rvz (MkAsmCompGr h1 ey) h2 -> asmSetTrans setY (asmSetSym setY ey) (hFunc rz rz rvz rvz (asmSetRefl setZ) h1 h2))

-- | Effective surjectivity witness (regular epimorphism characterization in @Asm(A)@).
type AsmRegEpiWitness ::
    forall (a :: Type) (z :: Type) ->
    (z -> a -> Type) ->
    forall (y :: Type) ->
    (z -> y -> Type) ->
    y ->
    a ->
    Type
data AsmRegEpiWitness a z relZ y grH vy rz where
    MkAsmRegEpiWitness ::
        forall (a :: Type) (z :: Type) (relZ :: z -> a -> Type) (y :: Type) (grH :: z -> y -> Type) {vz :: z} {vy :: y} {rz :: a}.
        grH vz vy ->
        relZ vz rz ->
        AsmRegEpiWitness a z relZ y grH vy rz

-- | @asmRegEpiFactor h : Z ->> Im(h)@ is effectively surjective (tracked by @snd@).
asmRegEpiSurj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
    forall {vy :: y}.
    foreach (r :: a) ->
    AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH) vy r ->
    AsmRegEpiWitness a z relZ y grH vy (P2 app k s r)
asmRegEpiSurj k s ca (MkAsmSetMor setZ setY _ _ hCl _ _) r (MkAsmSubReal _ (MkSatAsmPred ey r0 er (MkAsmImPred gh rvz))) =
    case kiComb k s ca of
        Reveal ki Refl -> case caApply ca r ki of
            Reveal r2 Refl ->
                MkAsmRegEpiWitness
                    (hCl r0 rvz (asmSetRefl setZ) (asmSetSym setY ey) gh)
                    (asmSetSat setZ r2 r0 er rvz)

{- | Existential quantification @Exists_f(phi)@ along @f : X -> Y@:
realized by pairs @<rx, rp>@ where @f(v) = w@, @rx@ realizes @v@ in @X@,
and @rp@ realizes @phi(v)@.
-}
type SubExists ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (x -> y -> Type) ->
    AsmPred a x ->
    AsmPred a y
data SubExists a app eqv k s x eqX relX y grF phi vy r where
    MkSubExists ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (grF :: x -> y -> Type)
            (phi :: AsmPred a x)
            {vx :: x}
            {vy :: y}
            {r :: a}.
        grF vx vy ->
        relX vx (P1 app k r) ->
        SatAsmPred a eqv x eqX phi vx (P2 app k s r) ->
        SubExists a app eqv k s x eqX relX y grF phi vy r

-- | Unit of @Exists_f -| f*@: @phi |-_X f*(Exists_f(phi))@.
subExistsUnit ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX phi (SubReidx a eqv x y eqY grF (SubExists a app eqv k s x eqX relX y grF phi))
subExistsUnit k s ca (MkAsmSetMor setX setY hTotF _ _ _ _) =
    case mkPairOps k s ca of
        MkPairOps _ _ _ _ _ _ pp p1L p2L ->
            MkSubEntails
                pp
                ( \rx rp rvx sp -> case kiComb k s ca of
                    Reveal ki Refl -> case hTotF rx rvx of
                        MkSomeAsmVal fv -> case apply2 ca pp rx rp of
                            Reveal pr Refl -> case caApply ca pr k of
                                Reveal pr1 Refl -> case caApply ca pr ki of
                                    Reveal pr2 Refl ->
                                        satAsmPredIntro
                                            ca
                                            setX
                                            pr
                                            ( MkSubReidx
                                                fv
                                                ( satAsmPredIntro
                                                    ca
                                                    setY
                                                    pr
                                                    ( MkSubExists
                                                        fv
                                                        (asmSetSat setX pr1 rx (p1L rx rp) rvx)
                                                        (satAsmPredSat ca pr2 rp (p2L rx rp) sp)
                                                    )
                                                )
                                            )
                )

-- | Elimination rule of @Exists_f -| f*@: @phi |-_X f*(psi)@ implies @Exists_f(phi) |-_Y psi@.
subExistsElim ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x) (psi :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX phi (SubReidx a eqv x y eqY grF psi) ->
    SubEntails a app eqv y eqY relY (SubExists a app eqv k s x eqX relX y grF phi) psi
subExistsElim k s ca (MkAsmSetMor setX setY _ hFuncF hClF _ _) (MkSubEntails e hE) =
    case mkPairOps k s ca of
        MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ -> case mkCompC k s ca e pFst of
            MkCompC e1 lE1 -> case mkS1C s ca e1 pSnd of
                MkS1C ev lEv -> case mkConstC k ca ev of
                    MkConstC c lC ->
                        MkSubEntails
                            c
                            ( \ry rp _ (MkSatAsmPred ey r0 er (MkSubExists fv rvx sp)) ->
                                case kiComb k s ca of
                                    Reveal ki Refl -> case caApply ca r0 k of
                                        Reveal r01 Refl -> case caApply ca r0 ki of
                                            Reveal r02 Refl -> case caApply ca e r01 of
                                                Reveal er1 Refl -> case apply2 ca c ry rp of
                                                    Reveal cr Refl ->
                                                        let e1' = caTrans ca (lFst rp) (p1Eq k ca rp r0 er)
                                                            e2' = caTrans ca (lSnd rp) (p2Eq k s ca rp r0 er)
                                                            eAll = caTrans ca (caAppL ca rp (lC ry)) (useS1 ca pSnd rp er1 (lEv rp) (useComp ca e (lE1 rp) e1') e2')
                                                         in case hE r01 r02 rvx sp of
                                                                MkSatAsmPred ex r1 e1r (MkSubReidx fv2 spPsi) ->
                                                                    let fv2' = hClF r01 (asmSetResp setX r01 ex rvx) (asmSetSym setX ex) (asmSetRefl setY) fv2
                                                                        ey2 = hFuncF r01 r01 rvx rvx (asmSetRefl setX) fv2' fv
                                                                     in satAsmPredResp setY (asmSetTrans setY ey2 (asmSetSym setY ey)) (satAsmPredSat ca cr r1 (caTrans ca eAll e1r) spPsi)
                            )

-- | Left-to-right adjunction direction: @(Exists_f(phi) |-_Y psi) -> (phi |-_X f*(psi))@.
subExistsAdjLR ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x) (psi :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv y eqY relY (SubExists a app eqv k s x eqX relX y grF phi) psi ->
    SubEntails a app eqv x eqX relX phi (SubReidx a eqv x y eqY grF psi)
subExistsAdjLR k s ca morF ent =
    subTrans k s ca (subExistsUnit k s ca morF) (subReidxMono k s ca morF ent)

-- | Right-to-left adjunction direction: @(phi |-_X f*(psi)) -> (Exists_f(phi) |-_Y psi)@.
subExistsAdjRL ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x) (psi :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX phi (SubReidx a eqv x y eqY grF psi) ->
    SubEntails a app eqv y eqY relY (SubExists a app eqv k s x eqX relX y grF phi) psi
subExistsAdjRL = subExistsElim

-- | Monotonicity of @Exists_f@: @phi1 |-_X phi2@ implies @Exists_f(phi1) |-_Y Exists_f(phi2)@.
subExistsMono ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi1 :: AsmPred a x) (phi2 :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX phi1 phi2 ->
    SubEntails a app eqv y eqY relY (SubExists a app eqv k s x eqX relX y grF phi1) (SubExists a app eqv k s x eqX relX y grF phi2)
subExistsMono k s ca morF ent =
    subExistsElim k s ca morF (subTrans k s ca ent (subExistsUnit k s ca morF))

{- | Explicit equivalence showing that @Exists_f(phi)@ coincides with the
regular image @Im(Sigma_f(S_phi)) = Im(asmSubIncl phi ; f)@ in @Sub_(Asm(A))(Y)@.
-}
subExistsViaImEquiv ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEquiv
        a
        app
        eqv
        y
        eqY
        relY
        (SubExists a app eqv k s x eqX relX y grF phi)
        (AsmImPred a x (AsmSubReal a app eqv k s x eqX relX phi) y (AsmCompGr x x y eqX grF))
subExistsViaImEquiv k s ca (MkAsmSetMor setX setY _ _ hClF _ _) = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkSubEquiv
            ( MkSubEntails
                c
                ( \ry rp _ (MkSatAsmPred ey r0 er (MkSubExists fv rvx sp)) -> case apply2 ca c ry rp of
                    Reveal _ Refl ->
                        MkSatAsmPred ey r0 (caTrans ca (lC ry rp) er) (MkAsmImPred (MkAsmCompGr (asmSetRefl setX) fv) (MkAsmSubReal rvx sp))
                )
            )
            ( MkSubEntails
                c
                ( \ry rp _ (MkSatAsmPred ey r0 er (MkAsmImPred (MkAsmCompGr ex fv) (MkAsmSubReal rvx sp))) ->
                    case caApply ca r0 k of
                        Reveal r01 Refl -> case apply2 ca c ry rp of
                            Reveal _ Refl ->
                                let fv' = hClF r01 (asmSetResp setX r01 ex rvx) (asmSetSym setX ex) (asmSetRefl setY) fv
                                 in MkSatAsmPred ey r0 (caTrans ca (lC ry rp) er) (MkSubExists fv' rvx sp)
                )
            )

-- ---------------------------------------------------------------------------
-- 7. Universal quantification (f* -| Forall_f) via LCCC Pi_f
-- ---------------------------------------------------------------------------

{- | Universal quantification @Forall_f(phi)@ along @f : X -> Y@:
realized by combinators @r@ mapping every realizer @rx@ of @v@ in @f^(-1)(w)@
to a realizer @r rx@ of @phi(v)@.
-}
type SubForall ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (x -> y -> Type) ->
    AsmPred a x ->
    AsmPred a y
data SubForall a app eqv x eqX relX y grF phi vy r where
    MkSubForall ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (grF :: x -> y -> Type)
            (phi :: AsmPred a x)
            {vy :: y}
            {r :: a}.
        (forall {vx :: x}. foreach (rx :: a) -> relX vx rx -> grF vx vy -> SatAsmPred a eqv x eqX phi vx (app r rx)) ->
        SubForall a app eqv x eqX relX y grF phi vy r

-- | Counit of @f* -| Forall_f@: @f*(Forall_f(phi)) |-_X phi@.
subForallCounit ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF (SubForall a app eqv x eqX relX y grF phi)) phi
subForallCounit k s ca (MkAsmSetMor setX _ _ _ hClF _ _) = case mkIdC k s ca of
    MkIdC ic lawI -> case mkFlipC k s ca ic of
        MkFlipC c lC ->
            MkSubEntails
                c
                ( \rx rp rvx (MkSatAsmPred ev _ er (MkSubReidx fv (MkSatAsmPred ey r1 e1 (MkSubForall hAll)))) ->
                    let fv' = hClF rx (asmSetResp setX rx ev rvx) (asmSetSym setX ev) ey fv
                     in case caApply ca r1 rx of
                            Reveal r1x Refl -> case apply2 ca c rx rp of
                                Reveal cr Refl ->
                                    let eAll = caTrans ca (lC rx rp) (caTrans ca (caAppL ca rx (lawI rp)) (caAppL ca rx (caTrans ca er e1)))
                                     in satAsmPredSat ca cr r1x eAll (hAll rx rvx fv')
                )

-- | Introduction rule of @f* -| Forall_f@: @f*(psi) |-_X phi@ implies @psi |-_Y Forall_f(phi)@.
subForallIntro ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi) phi ->
    SubEntails a app eqv y eqY relY psi (SubForall a app eqv x eqX relX y grF phi)
subForallIntro k s ca (MkAsmSetMor setX setY _ _ _ _ _) (MkSubEntails e hE) =
    case mkFlipC k s ca e of
        MkFlipC fe lFE -> case mkConstC k ca fe of
            MkConstC c lC ->
                MkSubEntails
                    c
                    ( \ry rp _ sp -> case apply2 ca c ry rp of
                        Reveal cr Refl ->
                            satAsmPredIntro
                                ca
                                setY
                                cr
                                ( MkSubForall
                                    ( \rx rvx fv -> case apply2 ca e rx rp of
                                        Reveal res Refl -> case caApply ca cr rx of
                                            Reveal out Refl ->
                                                let eAll = caTrans ca (caAppL ca rx (caAppL ca rp (lC ry))) (lFE rp rx)
                                                 in satAsmPredSat ca out res eAll (hE rx rp rvx (satAsmPredIntro ca setX rp (MkSubReidx fv sp)))
                                    )
                                )
                    )

-- | Left-to-right adjunction direction: @(f*(psi) |-_X phi) -> (psi |-_Y Forall_f(phi))@.
subForallAdjLR ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi) phi ->
    SubEntails a app eqv y eqY relY psi (SubForall a app eqv x eqX relX y grF phi)
subForallAdjLR = subForallIntro

-- | Right-to-left adjunction direction: @(psi |-_Y Forall_f(phi)) -> (f*(psi) |-_X phi)@.
subForallAdjRL ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv y eqY relY psi (SubForall a app eqv x eqX relX y grF phi) ->
    SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi) phi
subForallAdjRL k s ca morF ent =
    subTrans k s ca (subReidxMono k s ca morF ent) (subForallCounit k s ca morF)

-- | Monotonicity of @Forall_f@: @phi1 |-_X phi2@ implies @Forall_f(phi1) |-_Y Forall_f(phi2)@.
subForallMono ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi1 :: AsmPred a x) (phi2 :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEntails a app eqv x eqX relX phi1 phi2 ->
    SubEntails a app eqv y eqY relY (SubForall a app eqv x eqX relX y grF phi1) (SubForall a app eqv x eqX relX y grF phi2)
subForallMono k s ca morF ent =
    subForallIntro k s ca morF (subTrans k s ca (subForallCounit k s ca morF) ent)

-- | Regular monomorphisms are preserved by @Forall_f@ (and hence by @Pi_f@).
asmRegMonoPreservedForall ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    IsRegMonoPred a app eqv x eqX relX phi ->
    IsRegMonoPred a app eqv y eqY relY (SubForall a app eqv x eqX relX y grF phi)
asmRegMonoPreservedForall k _ ca (MkAsmSetMor setX setY _ _ hClF _ _) (MkIsRegMonoPred u hU) =
    case mkConstC k ca u of
        MkConstC ku lKU ->
            MkIsRegMonoPred
                ku
                ( \ry _ (MkSomeAsmVal (MkSatAsmPred ey _ _ (MkSubForall hAll))) ->
                    case caApply ca ku ry of
                        Reveal cur Refl ->
                            satAsmPredIntro
                                ca
                                setY
                                cur
                                ( MkSubForall
                                    ( \rx rvx fv -> case caApply ca u rx of
                                        Reveal urx Refl -> case caApply ca cur rx of
                                            Reveal out Refl ->
                                                let fv0 = hClF rx rvx (asmSetRefl setX) ey fv
                                                    spEx = MkSomeAsmVal (hAll rx rvx fv0)
                                                 in satAsmPredSat ca out urx (caAppL ca rx (lKU ry)) (hU rx rvx spEx)
                                    )
                                )
                )

-- | Forward graph for @Pi_f(S_phi) -> S_(Forall_f(phi))@ over @Y@.
type PiToForallGr :: forall (y :: Type) (x :: Type) -> (y -> y -> Type) -> RTPair y (AsmSecRel x x) -> y -> Type
data PiToForallGr y x eqY pt vy where
    MkPiToForallGr ::
        forall (y :: Type) (x :: Type) (eqY :: y -> y -> Type) {pt :: RTPair y (AsmSecRel x x)} {vy :: y}.
        eqY (PairFst pt) vy ->
        PiToForallGr y x eqY pt vy

-- | Identity section relation on @X@ used for @S_(Forall_f(phi)) -> Pi_f(S_phi)@.
type SubIdSec :: forall (x :: Type) -> (x -> x -> Type) -> AsmSecRel x x
data SubIdSec x eqX v1 v2 where
    MkSubIdSec ::
        forall (x :: Type) (eqX :: x -> x -> Type) {v1 :: x} {v2 :: x}.
        eqX v1 v2 ->
        SubIdSec x eqX v1 v2

-- | Backward graph for @S_(Forall_f(phi)) -> Pi_f(S_phi)@ over @Y@.
type ForallToPiGr ::
    forall (a :: Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (x -> y -> Type) ->
    y ->
    RTPair y (AsmSecRel x x) ->
    Type
data ForallToPiGr a x eqX relX y eqY grF vy pt where
    MkForallToPiGr ::
        forall (a :: Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) {vy :: y} {pt :: RTPair y (AsmSecRel x x)}.
        AsmPiEq a x relX y eqY x eqX grF (MkRTPair vy (SubIdSec x eqX)) pt ->
        ForallToPiGr a x eqX relX y eqY grF vy pt

{- | Direct LCCC connection: for every sub-assembly @S_phi -> X@ and every
morphism @f : X -> Y@, the LCCC dependent product @Pi_f(S_phi -> X)@ is
canonically isomorphic in @Asm(A) / Y@ to @S_(Forall_f(phi)) -> Y@.
-}
asmPiSubIso ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    AsmSliceIso
        a
        app
        eqv
        y
        eqY
        relY
        (RTPair y (AsmSecRel x x))
        (AsmPiEq a x relX y eqY x eqX grF)
        (AsmPiReal a app k s x eqX relX y relY x eqX (AsmSubReal a app eqv k s x eqX relX phi) grF eqX)
        (AsmPiProjGr y x x eqY)
        y
        eqY
        (AsmSubReal a app eqv k s y eqY relY (SubForall a app eqv x eqX relX y grF phi))
        eqY
        (PiToForallGr y x eqY)
        (ForallToPiGr a x eqX relX y eqY grF)
asmPiSubIso k s ca morF@(MkAsmSetMor setX setY _ _ hClF _ _) =
    let inclX = asmSubIncl @a @app @eqv @x @eqX @relX @phi k s ca setX
        piObj = asmPiObj k s ca morF (MkAsmSliceObj inclX)
        piS = asmPiSet k s ca morF inclX
        subY :: AsmSet a eqv y eqY (AsmSubReal a app eqv k s y eqY relY (SubForall a app eqv x eqX relX y grF phi))
        subY = asmSubObj k s ca setY
        inclY :: AsmSliceObj a app eqv y eqY relY y eqY (AsmSubReal a app eqv k s y eqY relY (SubForall a app eqv x eqX relX y grF phi)) eqY
        inclY = MkAsmSliceObj (asmSubIncl k s ca setY)
     in case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd pp p1L p2L) ->
                -- Forward tracker: r = <ry, u> |-> <ry, \rx -> P2 (u rx)>
                case mkArg21C k ca of
                    MkArg21C a1 l1 -> case mkArg22C k s ca of
                        MkArg22C a2 l2 -> case mkB2C k s ca pSnd a1 of
                            MkB2C uC lUC -> case mkS2C k s ca uC a2 of
                                MkS2C urxC lUrx -> case mkB2C k s ca pSnd urxC of
                                    MkB2C secFwd lSecFwd -> case mkFork1C k s ca po pFst secFwd of
                                        MkFork1C tFwd lFwd1 lFwd2 ->
                                            -- Backward tracker: r = <ry, u> |-> <ry, \rx -> pair rx (u rx)>
                                            case mkB2C k s ca pp a2 of
                                                MkB2C pp2 lPP2 -> case mkS2C k s ca pp2 urxC of
                                                    MkS2C secBwd lSecBwd -> case mkFork1C k s ca po pFst secBwd of
                                                        MkFork1C tBwd lBwd1 lBwd2 ->
                                                            let mkPairVal ::
                                                                    forall (p :: RTPair y (AsmSecRel x x) -> Type) {vy :: y} {sec :: AsmSecRel x x}.
                                                                    p (MkRTPair vy sec) ->
                                                                    SomeAsmVal (RTPair y (AsmSecRel x x)) p
                                                                mkPairVal = MkSomeAsmVal
                                                             in MkAsmSliceIso
                                                                    ( MkAsmSliceMor
                                                                        piObj
                                                                        inclY
                                                                        ( MkAsmSetMor
                                                                            piS
                                                                            subY
                                                                            (\_ _ -> MkSomeAsmVal (MkPiToForallGr (asmSetRefl setY)))
                                                                            (\_ _ _ _ (MkAsmPiEq ey _ _) (MkPiToForallGr e1) (MkPiToForallGr e2) -> asmSetTrans setY (asmSetSym setY e1) (asmSetTrans setY ey e2))
                                                                            (\_ _ (MkAsmPiEq ey _ _) ey' (MkPiToForallGr e1) -> MkPiToForallGr (asmSetTrans setY (asmSetSym setY ey) (asmSetTrans setY e1 ey')))
                                                                            tFwd
                                                                            ( \r (MkAsmPiReal ry hTot hSec _ hTr) (MkPiToForallGr ey) ->
                                                                                case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                            Reveal u Refl -> case caApply ca tFwd r of
                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                        Reveal cr2 Refl ->
                                                                                                            MkAsmSubReal
                                                                                                                (asmSetResp setY cr1 ey (asmSetSat setY cr1 r1 (caTrans ca (lFwd1 r) (lFst r)) ry))
                                                                                                                ( satAsmPredIntro
                                                                                                                    ca
                                                                                                                    setY
                                                                                                                    cr2
                                                                                                                    ( MkSubForall
                                                                                                                        ( \rx rvx fv ->
                                                                                                                            let fv0 = hClF rx rvx (asmSetRefl setX) (asmSetSym setY ey) fv
                                                                                                                             in case hTot rx rvx fv0 of
                                                                                                                                    MkSomeAsmVal sw ->
                                                                                                                                        let ex = hSec rx rvx fv0 sw
                                                                                                                                         in case hTr rx rvx fv0 sw of
                                                                                                                                                MkAsmSubReal _ spPhi ->
                                                                                                                                                    case caApply ca u rx of
                                                                                                                                                        Reveal urx Refl -> case caApply ca urx ki of
                                                                                                                                                            Reveal urx2 Refl -> case caApply ca cr2 rx of
                                                                                                                                                                Reveal out Refl -> case apply2 ca a1 r rx of
                                                                                                                                                                    Reveal a1v Refl -> case apply2 ca urxC r rx of
                                                                                                                                                                        Reveal uv Refl ->
                                                                                                                                                                            let eU = caTrans ca (lUC r rx) (useP2Of k s ca a1v r (lSnd a1v) (l1 r rx))
                                                                                                                                                                                eUrx = useS2 ca a2 r rx u (lUrx r rx) eU (l2 r rx)
                                                                                                                                                                                eSec = caTrans ca (lSecFwd r rx) (useP2Of k s ca uv urx (lSnd uv) eUrx)
                                                                                                                                                                                eAll = caTrans ca (caAppL ca rx (lFwd2 r)) eSec
                                                                                                                                                                             in satAsmPredResp setX ex (satAsmPredSat ca out urx2 eAll spPhi)
                                                                                                                        )
                                                                                                                    )
                                                                                                                )
                                                                            )
                                                                        )
                                                                        (MkAsmSetMorEq (\_ _ (MkAsmCompGr (MkPiToForallGr e1) e2) (MkAsmPiProjGr e3) -> asmSetTrans setY (asmSetSym setY e2) (asmSetTrans setY (asmSetSym setY e1) e3)))
                                                                    )
                                                                    ( MkAsmSliceMor
                                                                        inclY
                                                                        piObj
                                                                        ( MkAsmSetMor
                                                                            subY
                                                                            piS
                                                                            (\_ _ -> mkPairVal (MkForallToPiGr (asmPiEqRefl setY setX)))
                                                                            ( \_ _ _ _ ey (MkForallToPiGr eq1) (MkForallToPiGr eq2) ->
                                                                                let eqMid =
                                                                                        MkAsmPiEq
                                                                                            ey
                                                                                            (\_ _ _ (MkSubIdSec ex) -> MkSomeEq (MkSubIdSec ex) (asmSetRefl setX))
                                                                                            (\_ _ _ (MkSubIdSec ex) -> MkSomeEq (MkSubIdSec ex) (asmSetRefl setX))
                                                                                 in asmPiEqTrans morF setX (asmPiEqSym setY eq1) (asmPiEqTrans morF setX eqMid eq2)
                                                                            )
                                                                            ( \_ _ ey eqPi (MkForallToPiGr eq1) ->
                                                                                let eqSec =
                                                                                        MkAsmPiEq
                                                                                            (asmSetSym setY ey)
                                                                                            (\_ _ _ (MkSubIdSec ex) -> MkSomeEq (MkSubIdSec ex) (asmSetRefl setX))
                                                                                            (\_ _ _ (MkSubIdSec ex) -> MkSomeEq (MkSubIdSec ex) (asmSetRefl setX))
                                                                                 in MkForallToPiGr (asmPiEqTrans morF setX eqSec (asmPiEqTrans morF setX eq1 eqPi))
                                                                            )
                                                                            tBwd
                                                                            ( \r (MkAsmSubReal ry (MkSatAsmPred ey r0 er (MkSubForall hAll))) (MkForallToPiGr eqPi) ->
                                                                                case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                        Reveal r1 Refl -> case caApply ca tBwd r of
                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                    Reveal cr2 Refl ->
                                                                                                        let rSelf =
                                                                                                                MkAsmPiReal
                                                                                                                    (asmSetSat setY cr1 r1 (caTrans ca (lBwd1 r) (lFst r)) ry)
                                                                                                                    (\_ _ _ -> MkSomeAsmVal (MkSubIdSec (asmSetRefl setX)))
                                                                                                                    (\_ _ _ (MkSubIdSec ex) -> asmSetSym setX ex)
                                                                                                                    (\_ _ _ _ _ ex (MkSubIdSec e1) (MkSubIdSec e2) -> asmSetTrans setX (asmSetSym setX e1) (asmSetTrans setX ex e2))
                                                                                                                    ( \rx rvx fv (MkSubIdSec ex) ->
                                                                                                                        let fv0 = hClF rx rvx (asmSetRefl setX) ey fv
                                                                                                                         in case caApply ca r0 rx of
                                                                                                                                Reveal r0x Refl -> case apply2 ca pp rx r0x of
                                                                                                                                    Reveal prx Refl -> case caApply ca cr2 rx of
                                                                                                                                        Reveal out Refl -> case caApply ca out k of
                                                                                                                                            Reveal out1 Refl -> case caApply ca out ki of
                                                                                                                                                Reveal out2 Refl -> case apply2 ca a1 r rx of
                                                                                                                                                    Reveal a1v Refl -> case caApply ca pp rx of
                                                                                                                                                        Reveal pprx Refl ->
                                                                                                                                                            let eU = caTrans ca (lUC r rx) (caTrans ca (useP2Of k s ca a1v r (lSnd a1v) (l1 r rx)) er)
                                                                                                                                                                eUrx = useS2 ca a2 r rx r0 (lUrx r rx) eU (l2 r rx)
                                                                                                                                                                eSec = useS2 ca urxC r rx pprx (lSecBwd r rx) (useB2 ca pp (lPP2 r rx) (l2 r rx)) eUrx
                                                                                                                                                                eOut = caTrans ca (caAppL ca rx (lBwd2 r)) eSec
                                                                                                                                                                e1' = caTrans ca (p1Eq k ca out prx eOut) (p1L rx r0x)
                                                                                                                                                                e2' = caTrans ca (p2Eq k s ca out prx eOut) (p2L rx r0x)
                                                                                                                                                             in MkAsmSubReal
                                                                                                                                                                    (asmSetResp setX out1 ex (asmSetSat setX out1 rx e1' rvx))
                                                                                                                                                                    (satAsmPredResp setX ex (satAsmPredSat ca out2 r0x e2' (hAll rx rvx fv0)))
                                                                                                                    )
                                                                                                         in asmSetResp piS cr eqPi rSelf
                                                                            )
                                                                        )
                                                                        (MkAsmSetMorEq (\_ _ (MkAsmCompGr (MkForallToPiGr (MkAsmPiEq e1 _ _)) (MkAsmPiProjGr e2)) e3 -> asmSetTrans setY (asmSetSym setY e2) (asmSetTrans setY (asmSetSym setY e1) e3)))
                                                                    )
                                                                    ( MkAsmSliceMorEq
                                                                        ( MkAsmSetMorEq
                                                                            ( \_ (MkAsmPiReal _ hTot hSec _ _) (MkAsmCompGr (MkPiToForallGr ey1) (MkForallToPiGr eqPi2)) eqPi3 ->
                                                                                let eqMid =
                                                                                        MkAsmPiEq
                                                                                            ey1
                                                                                            (\rx rvx fv sw -> MkSomeEq (MkSubIdSec (asmSetRefl setX)) (hSec rx rvx fv sw))
                                                                                            ( \rx rvx fv2 (MkSubIdSec ex) ->
                                                                                                let fv1 = hClF rx rvx (asmSetRefl setX) (asmSetSym setY ey1) fv2
                                                                                                 in case hTot rx rvx fv1 of
                                                                                                        MkSomeAsmVal sw -> MkSomeEq sw (asmSetTrans setX (asmSetSym setX ex) (asmSetSym setX (hSec rx rvx fv1 sw)))
                                                                                            )
                                                                                 in asmPiEqTrans morF setX (asmPiEqSym setY eqPi2) (asmPiEqTrans morF setX (asmPiEqSym setY eqMid) eqPi3)
                                                                            )
                                                                        )
                                                                    )
                                                                    ( MkAsmSliceMorEq
                                                                        ( MkAsmSetMorEq
                                                                            ( \_ _ (MkAsmCompGr (MkForallToPiGr (MkAsmPiEq e1 _ _)) (MkPiToForallGr e2)) e3 ->
                                                                                asmSetTrans setY (asmSetSym setY e2) (asmSetTrans setY (asmSetSym setY e1) e3)
                                                                            )
                                                                        )
                                                                    )

-- ---------------------------------------------------------------------------
-- 8. Frobenius reciprocity and Beck-Chevalley
-- ---------------------------------------------------------------------------

-- | Frobenius reciprocity: @Exists_f(phi /\ f*(psi)) -||-_Y Exists_f(phi) /\ psi@.
subFrobenius ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x) (psi :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    SubEquiv
        a
        app
        eqv
        y
        eqY
        relY
        (SubExists a app eqv k s x eqX relX y grF (SubAnd a app eqv k s x eqX phi (SubReidx a eqv x y eqY grF psi)))
        (SubAnd a app eqv k s y eqY (SubExists a app eqv k s x eqX relX y grF phi) psi)
subFrobenius k s ca morF@(MkAsmSetMor setX setY _ _ _ _ _) =
    let lr =
            subAndIntro
                k
                s
                ca
                setY
                (subExistsMono k s ca morF (subAndProj1 k s ca setX))
                (subExistsElim k s ca morF (subAndProj2 k s ca setX))
        rl =
            -- Curried adjunction: psi |-_Y Forall_f (phi ==> f*(Exists_f(phi /\ f*(psi))))
            -- Equivalently build direct pair-reassociation tracker: <<rx, rp>, rq> |-> <rx, <rp, rq>>
            case mkPairOps k s ca of
                po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) -> case mkCompC k s ca pFst pFst of
                    MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                        MkCompC p12 lP12 -> case mkFork1C k s ca po p12 pSnd of
                            MkFork1C rightP lR1 lR2 -> case mkFork1C k s ca po p11 rightP of
                                MkFork1C reas lF1 lF2 -> case mkConstC k ca reas of
                                    MkConstC c lC ->
                                        MkSubEntails
                                            c
                                            ( \ry rp _ (MkSatAsmPred ey r0 er (MkSubAnd (MkSatAsmPred ey1 r1 e1 (MkSubExists fv rvx spPhi)) spPsi)) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                            Reveal r12 Refl -> case caApply ca r0 ki of
                                                                Reveal r02 Refl -> case caApply ca rightP rp of
                                                                    Reveal rpr Refl -> case caApply ca reas rp of
                                                                        Reveal reasp Refl -> case apply2 ca c ry rp of
                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                    Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                            Reveal cr22 Refl ->
                                                                                                let eCr = caAppL ca rp (lC ry)
                                                                                                    eP1 = caTrans ca (lFst rp) (caTrans ca (p1Eq k ca rp r0 er) e1)
                                                                                                    eP2 = caTrans ca (lSnd rp) (p2Eq k s ca rp r0 er)
                                                                                                    eCr1 = caTrans ca (p1Eq k ca cr reasp eCr) (caTrans ca (lF1 rp) (caTrans ca (useComp ca pFst (lP11 rp) eP1) (lFst r1)))
                                                                                                    eCr2 = caTrans ca (p2Eq k s ca cr reasp eCr) (lF2 rp)
                                                                                                    eCr21 = caTrans ca (p1Eq k ca cr2 rpr eCr2) (caTrans ca (lR1 rp) (caTrans ca (useComp ca pSnd (lP12 rp) eP1) (lSnd r1)))
                                                                                                    eCr22 = caTrans ca (p2Eq k s ca cr2 rpr eCr2) (caTrans ca (lR2 rp) eP2)
                                                                                                    spPsi' = satAsmPredResp setY ey1 (satAsmPredSat ca cr22 r02 eCr22 spPsi)
                                                                                                    sAnd = satAsmPredIntro ca setX cr2 (MkSubAnd (satAsmPredSat ca cr21 r12 eCr21 spPhi) (satAsmPredIntro ca setX cr22 (MkSubReidx fv spPsi')))
                                                                                                 in MkSatAsmPred (asmSetTrans setY ey ey1) cr (caRefl ca cr) (MkSubExists fv (asmSetSat setX cr1 r11 eCr1 rvx) sAnd)
                                            )
     in MkSubEquiv lr rl

{- | Existential Beck-Chevalley on the canonical pullback @P = X x_Z Y@ of
@f : X -> Z@ and @g : Y -> Z@ (with @q = p1 : P -> X@, @p = p2 : P -> Y@):
@Exists_p(q*(phi)) -||-_Y g*(Exists_f(phi))@.
-}
subBeckChevalleyExists ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX z eqZ relZ grF ->
    AsmSetMor a app eqv y eqY relY z eqZ relZ grG ->
    SubEquiv
        a
        app
        eqv
        y
        eqY
        relY
        (SubExists a app eqv k s (RTPair x y) (AsmPbEq x y eqX eqY) (AsmPbReal a app k s x relX y relY z grF grG) y (AsmPbSndGr x y eqY) (SubReidx a eqv (RTPair x y) x eqX (AsmPbFstGr x y eqX) phi))
        (SubReidx a eqv y z eqZ grG (SubExists a app eqv k s x eqX relX z grF phi))
subBeckChevalleyExists k s ca morF morG =
    let morQ = asmPbFstMor k s ca morF morG
     in case morF of
            MkAsmSetMor setX setZ _ _ _ _ _ -> case morG of
                MkAsmSetMor setY _ _ _ hClG _ _ -> case mkPairOps k s ca of
                    po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                        -- LR: r = <<rx, ry'>, rp> |-> <rx, rp>
                        let lr = case mkCompC k s ca pFst pFst of
                                MkCompC p11 lP11 -> case mkFork1C k s ca po p11 pSnd of
                                    MkFork1C trL lF1 lF2 -> case mkConstC k ca trL of
                                        MkConstC cL lCL ->
                                            MkSubEntails
                                                cL
                                                ( \ry rp _ (MkSatAsmPred ey r0 er (MkSubExists (MkAsmPbSndGr ey0) (MkAsmPbReal rvx rvy0 fv gv) (MkSatAsmPred (MkAsmPbEq ex0 _) r2 e2 (MkSubReidx (MkAsmPbFstGr ex1) spPhi)))) ->
                                                    case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca r0 k of
                                                            Reveal r01 Refl -> case caApply ca r01 k of
                                                                Reveal r011 Refl -> case caApply ca r01 ki of
                                                                    Reveal r012 Refl -> case caApply ca trL rp of
                                                                        Reveal trp Refl -> case apply2 ca cL ry rp of
                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                    Reveal cr2 Refl ->
                                                                                        let eCr = caAppL ca rp (lCL ry)
                                                                                            eCr1 = caTrans ca (p1Eq k ca cr trp eCr) (caTrans ca (lF1 rp) (caTrans ca (useComp ca pFst (lP11 rp) (caTrans ca (lFst rp) (p1Eq k ca rp r0 er))) (lFst r01)))
                                                                                            eCr2 = caTrans ca (p2Eq k s ca cr trp eCr) (caTrans ca (lF2 rp) (caTrans ca (lSnd rp) (caTrans ca (p2Eq k s ca rp r0 er) e2)))
                                                                                            gv' = hClG r012 rvy0 (asmSetTrans setY ey0 (asmSetSym setY ey)) (asmSetRefl setZ) gv
                                                                                            spPhi' = satAsmPredResp setX (asmSetSym setX (asmSetTrans setX ex0 ex1)) (satAsmPredSat ca cr2 r2 eCr2 spPhi)
                                                                                         in satAsmPredIntro ca setY cr (MkSubReidx gv' (satAsmPredIntro ca setZ cr (MkSubExists fv (asmSetSat setX cr1 r011 eCr1 rvx) spPhi')))
                                                )
                            mkPbEx ::
                                forall {vx :: x} {vy' :: y} {vz :: z} {r :: a}.
                                foreach (cr2 :: a) ->
                                cr2 :~: P2 app k s r ->
                                relX vx (P1 app k (P1 app k r)) ->
                                relY vy' (P2 app k s (P1 app k r)) ->
                                grF vx vz ->
                                grG vy' vz ->
                                SatAsmPred a eqv x eqX phi vx cr2 ->
                                SubExists a app eqv k s (RTPair x y) (AsmPbEq x y eqX eqY) (AsmPbReal a app k s x relX y relY z grF grG) y (AsmPbSndGr x y eqY) (SubReidx a eqv (RTPair x y) x eqX (AsmPbFstGr x y eqX) phi) vy' r
                            mkPbEx cr2 Refl rvx' rvy' fv' gv'' spPhi' =
                                let rPb :: AsmPbReal a app k s x relX y relY z grF grG (MkRTPair vx vy') (P1 app k r)
                                    rPb = MkAsmPbReal rvx' rvy' fv' gv''
                                    sRe :: SatAsmPred a eqv (RTPair x y) (AsmPbEq x y eqX eqY) (SubReidx a eqv (RTPair x y) x eqX (AsmPbFstGr x y eqX) phi) (MkRTPair vx vy') cr2
                                    sRe = satAsmPredIntro ca (asmSetMorDom morQ) cr2 (MkSubReidx (MkAsmPbFstGr (asmSetRefl setX)) spPhi')
                                 in MkSubExists (MkAsmPbSndGr (asmSetRefl setY)) rPb sRe
                            -- RL: ry, rp = <rx, rphi> |-> <<rx, ry>, rphi>
                            rl = case mkArg21C k ca of
                                MkArg21C a1 l1 -> case mkArg22C k s ca of
                                    MkArg22C a2 l2 -> case mkB2C k s ca pFst a2 of
                                        MkB2C rxC lRx -> case mkB2C k s ca pSnd a2 of
                                            MkB2C rpC lRp -> case mkFork2C k s ca po rxC a1 of
                                                MkFork2C pbC lPb1 lPb2 -> case mkFork2C k s ca po pbC rpC of
                                                    MkFork2C cR lR1 lR2 ->
                                                        MkSubEntails
                                                            cR
                                                            ( \ry rp rvy (MkSatAsmPred ey _ er (MkSubReidx gv (MkSatAsmPred ez r1 e1 (MkSubExists fv rvx spPhi)))) ->
                                                                case kiComb k s ca of
                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                                            Reveal r12 Refl -> case apply2 ca cR ry rp of
                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                        Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                            Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                Reveal cr12 Refl -> case apply2 ca pbC ry rp of
                                                                                                    Reveal pbv Refl -> case apply2 ca a2 ry rp of
                                                                                                        Reveal a2v Refl ->
                                                                                                            let eEr1 = caTrans ca er e1
                                                                                                                eRx = caTrans ca (lRx ry rp) (caTrans ca (useP1Of k ca a2v rp (lFst a2v) (l2 ry rp)) (p1Eq k ca rp r1 eEr1))
                                                                                                                eRp = caTrans ca (lRp ry rp) (caTrans ca (useP2Of k s ca a2v rp (lSnd a2v) (l2 ry rp)) (p2Eq k s ca rp r1 eEr1))
                                                                                                                eCr11 = caTrans ca (p1Eq k ca cr1 pbv (lR1 ry rp)) (caTrans ca (lPb1 ry rp) eRx)
                                                                                                                eCr12 = caTrans ca (p2Eq k s ca cr1 pbv (lR1 ry rp)) (caTrans ca (lPb2 ry rp) (l1 ry rp))
                                                                                                                eCr2 = caTrans ca (lR2 ry rp) eRp
                                                                                                                gv' = hClG ry (asmSetResp setY ry ey rvy) (asmSetSym setY ey) ez gv
                                                                                                             in satAsmPredIntro
                                                                                                                    ca
                                                                                                                    setY
                                                                                                                    cr
                                                                                                                    ( mkPbEx
                                                                                                                        cr2
                                                                                                                        Refl
                                                                                                                        (asmSetSat setX cr11 r11 eCr11 rvx)
                                                                                                                        (asmSetSat setY cr12 ry eCr12 rvy)
                                                                                                                        fv
                                                                                                                        gv'
                                                                                                                        (satAsmPredSat ca cr2 r12 eCr2 spPhi)
                                                                                                                    )
                                                            )
                         in MkSubEquiv lr rl

{- | Universal Beck-Chevalley on the canonical pullback @P = X x_Z Y@ of
@f : X -> Z@ and @g : Y -> Z@ (with @q = p1 : P -> X@, @p = p2 : P -> Y@):
@g*(Forall_f(phi)) -||-_Y Forall_p(q*(phi))@.
-}
subBeckChevalleyForall ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) (phi :: AsmPred a x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX z eqZ relZ grF ->
    AsmSetMor a app eqv y eqY relY z eqZ relZ grG ->
    SubEquiv
        a
        app
        eqv
        y
        eqY
        relY
        (SubReidx a eqv y z eqZ grG (SubForall a app eqv x eqX relX z grF phi))
        (SubForall a app eqv (RTPair x y) (AsmPbEq x y eqX eqY) (AsmPbReal a app k s x relX y relY z grF grG) y (AsmPbSndGr x y eqY) (SubReidx a eqv (RTPair x y) x eqX (AsmPbFstGr x y eqX) phi))
subBeckChevalleyForall k s ca morF morG =
    let morQ = asmPbFstMor k s ca morF morG
     in case morF of
            MkAsmSetMor setX setZ _ _ hClF _ _ -> case morG of
                MkAsmSetMor setY _ hTotG hFuncG hClG _ _ -> case mkPairOps k s ca of
                    MkPairOps _ _ pFst lFst _ _ pp p1L p2L ->
                        -- LR: ry, u |-> \rP -> u (P1 rP)
                        let lr = case mkArg32C k ca of
                                MkArg32C a2 l2 -> case mkArg33C k s ca of
                                    MkArg33C a3 l3 -> case mkB3C k s ca pFst a3 of
                                        MkB3C p13 lP13 -> case mkS3C k s ca a2 p13 of
                                            MkS3C cL lCL ->
                                                MkSubEntails
                                                    cL
                                                    ( \ry u rvy (MkSatAsmPred ey _ er (MkSubReidx gv (MkSatAsmPred ez r1 e1 (MkSubForall hAll)))) ->
                                                        case apply2 ca cL ry u of
                                                            Reveal clu Refl ->
                                                                satAsmPredIntro
                                                                    ca
                                                                    setY
                                                                    clu
                                                                    ( MkSubForall
                                                                        ( \rp (MkAsmPbReal rvx rvy0 fv0 gv0) (MkAsmPbSndGr ey0) ->
                                                                            case kiComb k s ca of
                                                                                Reveal ki Refl -> case caApply ca rp k of
                                                                                    Reveal rp1 Refl -> case caApply ca rp ki of
                                                                                        Reveal rp2 Refl -> case caApply ca r1 rp1 of
                                                                                            Reveal r1p Refl -> case caApply ca clu rp of
                                                                                                Reveal out Refl -> case apply2 ca a3 ry u of
                                                                                                    Reveal a32 Refl -> case caApply ca a32 rp of
                                                                                                        Reveal a3v Refl ->
                                                                                                            let gv' = hClG ry (asmSetResp setY ry ey rvy) (asmSetSym setY ey) ez gv
                                                                                                                ez0 = hFuncG rp2 ry rvy0 rvy ey0 gv0 gv'
                                                                                                                fv1 = hClF rp1 rvx (asmSetRefl setX) ez0 fv0
                                                                                                                eP1 = caTrans ca (lP13 ry u rp) (useP1Of k ca a3v rp (lFst a3v) (l3 ry u rp))
                                                                                                                eAll = useS3 ca p13 ry u rp r1 (lCL ry u rp) (caTrans ca (l2 ry u rp) (caTrans ca er e1)) eP1
                                                                                                             in satAsmPredIntro ca (asmSetMorDom morQ) out (MkSubReidx (MkAsmPbFstGr (asmSetRefl setX)) (satAsmPredSat ca out r1p eAll (hAll rp1 rvx fv1)))
                                                                        )
                                                                    )
                                                    )
                            -- RL: ry, v |-> \rx -> v (pp rx ry)
                            rl = case mkArg31C k s ca of
                                MkArg31C a1 l1 -> case mkArg32C k ca of
                                    MkArg32C a2 l2 -> case mkArg33C k s ca of
                                        MkArg33C a3 l3 -> case mkB3C k s ca pp a3 of
                                            MkB3C pp3 lPP3 -> case mkS3C k s ca pp3 a1 of
                                                MkS3C pair31 lP31 -> case mkS3C k s ca a2 pair31 of
                                                    MkS3C cR lCR ->
                                                        MkSubEntails
                                                            cR
                                                            ( \ry v rvy (MkSatAsmPred ey r0 er (MkSubForall hAll)) ->
                                                                case hTotG ry rvy of
                                                                    MkSomeAsmVal gv -> case apply2 ca cR ry v of
                                                                        Reveal crv Refl ->
                                                                            satAsmPredIntro
                                                                                ca
                                                                                setY
                                                                                crv
                                                                                ( MkSubReidx
                                                                                    gv
                                                                                    ( satAsmPredIntro
                                                                                        ca
                                                                                        setZ
                                                                                        crv
                                                                                        ( MkSubForall
                                                                                            ( \rx rvx fv ->
                                                                                                case kiComb k s ca of
                                                                                                    Reveal ki Refl -> case apply2 ca pp rx ry of
                                                                                                        Reveal pxy Refl -> case caApply ca pxy k of
                                                                                                            Reveal p1 Refl -> case caApply ca pxy ki of
                                                                                                                Reveal p2 Refl -> case caApply ca crv rx of
                                                                                                                    Reveal out Refl -> case caApply ca pp rx of
                                                                                                                        Reveal pprx Refl ->
                                                                                                                            let mkPbPair ::
                                                                                                                                    forall {vx' :: x} {vy' :: y} {vz' :: z} {r' :: a}.
                                                                                                                                    relX vx' (P1 app k r') ->
                                                                                                                                    relY vy' (P2 app k s r') ->
                                                                                                                                    grF vx' vz' ->
                                                                                                                                    grG vy' vz' ->
                                                                                                                                    AsmPbReal a app k s x relX y relY z grF grG (MkRTPair vx' vy') r'
                                                                                                                                mkPbPair = MkAsmPbReal
                                                                                                                                gv0 = hClG ry rvy ey (asmSetRefl setZ) gv
                                                                                                                                rvy0 = asmSetResp setY ry ey rvy
                                                                                                                                rPb = mkPbPair (asmSetSat setX p1 rx (p1L rx ry) rvx) (asmSetSat setY p2 ry (p2L rx ry) rvy0) fv gv0
                                                                                                                                ePair = useS3 ca a1 ry v rx pprx (lP31 ry v rx) (useB3 ca pp (lPP3 ry v rx) (l3 ry v rx)) (l1 ry v rx)
                                                                                                                                eAll = useS3 ca pair31 ry v rx r0 (lCR ry v rx) (caTrans ca (l2 ry v rx) er) ePair
                                                                                                                             in case hAll pxy rPb (MkAsmPbSndGr (asmSetRefl setY)) of
                                                                                                                                    MkSatAsmPred (MkAsmPbEq ex0 _) r2 e2 (MkSubReidx (MkAsmPbFstGr ex1) spPhi) ->
                                                                                                                                        satAsmPredResp setX (asmSetSym setX (asmSetTrans setX ex0 ex1)) (satAsmPredSat ca out r2 (caTrans ca eAll e2) spPhi)
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                            )
                         in MkSubEquiv lr rl

-- ---------------------------------------------------------------------------
-- 9. Codiscrete assemblies and equivalence with the realizability tripos P_A
-- ---------------------------------------------------------------------------

-- | Codiscrete realizability relation: every element of @A@ realizes every element of @I@.
type CodiscReal :: forall (a :: Type) (i :: Type) -> i -> a -> Type
data CodiscReal a i v r where
    MkCodiscReal :: forall (a :: Type) (i :: Type) {v :: i} {r :: a}. CodiscReal a i v r

-- | Codiscrete assembly @nabla(I)@ on a discrete carrier @I@.
codiscreteAsmSet ::
    forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type).
    AsmSet a eqv i (:~:) (CodiscReal a i)
codiscreteAsmSet =
    MkAsmSet
        { asmSetRefl = Refl
        , asmSetSym = sym
        , asmSetTrans = trans
        , asmSetSat = \_ _ _ MkCodiscReal -> MkCodiscReal
        , asmSetResp = \_ Refl MkCodiscReal -> MkCodiscReal
        }

-- | Functional graph of an explicit Haskell function @f :: i -> j@ for codiscrete assemblies.
type CodiscFunGr :: forall (i :: Type) (j :: Type) -> forall {mf :: Matchability}. (i %mf -> j) -> i -> j -> Type
data CodiscFunGr i j f vi vj where
    MkCodiscFunGr ::
        forall (i :: Type) (j :: Type) {mf :: Matchability} (f :: i %mf -> j) {vi :: i} {vj :: j}.
        f vi :~: vj ->
        CodiscFunGr i j f vi vj

-- | Lift any total function @f :: i %mf -> j@ to a morphism @nabla(f) : nabla(I) -> nabla(J)@.
codiscreteAsmMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) {mf :: Matchability} (f :: i %mf -> j).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i (:~:) (CodiscReal a i) j (:~:) (CodiscReal a j) (CodiscFunGr i j f)
codiscreteAsmMor k s ca = case mkIdC k s ca of
    MkIdC ic _ ->
        MkAsmSetMor
            codiscreteAsmSet
            codiscreteAsmSet
            (\_ MkCodiscReal -> MkSomeAsmVal (MkCodiscFunGr Refl))
            (\_ _ _ _ Refl (MkCodiscFunGr Refl) (MkCodiscFunGr Refl) -> Refl)
            (\_ _ Refl Refl g -> g)
            ic
            (\_ _ _ -> MkCodiscReal)

-- | Uniform realizability entailment @phi |-_(P_A(I)) psi@ in the realizability tripos @P_A@.
type PAEntails ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    AsmPred a i ->
    AsmPred a i ->
    Type
data PAEntails a app eqv i phi psi where
    MkPAEntails ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
        foreach (e :: a) ->
        (forall {v :: i}. foreach (r :: a) -> SatPred a eqv (phi v) r -> SatPred a eqv (psi v) (app e r)) ->
        PAEntails a app eqv i phi psi

-- | Bi-entailment in the realizability tripos @P_A(I)@.
type PAEquiv ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    AsmPred a i ->
    AsmPred a i ->
    Type
data PAEquiv a app eqv i phi psi where
    MkPAEquiv ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
        PAEntails a app eqv i phi psi ->
        PAEntails a app eqv i psi phi ->
        PAEquiv a app eqv i phi psi

-- | Reflexivity of 'PAEntails'.
paRefl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PAEntails a app eqv i phi phi
paRefl k s ca = case mkIdC k s ca of
    MkIdC ic lawI ->
        MkPAEntails ic (\r sp -> case caApply ca ic r of Reveal ir Refl -> satPredSat ca ir r (lawI r) sp)

-- | Transitivity of 'PAEntails'.
paTrans ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i) (chi :: AsmPred a i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PAEntails a app eqv i phi psi ->
    PAEntails a app eqv i psi chi ->
    PAEntails a app eqv i phi chi
paTrans k s ca (MkPAEntails e1 h1) (MkPAEntails e2 h2) = case mkCompC k s ca e2 e1 of
    MkCompC c lC ->
        MkPAEntails
            c
            ( \r sp -> case caApply ca e1 r of
                Reveal r1 Refl -> case caApply ca e2 r1 of
                    Reveal r2 Refl -> case caApply ca c r of
                        Reveal cr Refl -> satPredSat ca cr r2 (lC r) (h2 r1 (h1 r sp))
            )

-- | Tripos existential quantifier in @P_A@: fiberwise union @bigcup_(f(i)=j) phi(i)@.
type PAExists ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> j -> Type) ->
    AsmPred a i ->
    AsmPred a j
data PAExists a eqv i j grF phi vj r where
    MkPAExists ::
        forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (grF :: i -> j -> Type) (phi :: AsmPred a i) {vi :: i} {vj :: j} {r :: a}.
        grF vi vj ->
        SatPred a eqv (phi vi) r ->
        PAExists a eqv i j grF phi vj r

-- | Tripos universal quantifier in @P_A@: fiberwise intersection @bigcap_(f(i)=j) phi(i)@.
type PAForall ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> j -> Type) ->
    AsmPred a i ->
    AsmPred a j
data PAForall a eqv i j grF phi vj r where
    MkPAForall ::
        forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (grF :: i -> j -> Type) (phi :: AsmPred a i) {vj :: j} {r :: a}.
        (forall {vi :: i}. grF vi vj -> SatPred a eqv (phi vi) r) ->
        PAForall a eqv i j grF phi vj r

-- | Forward direction of @Sub_(Asm(A))(nabla(I)) =~= P_A(I)@: @PAEntails -> SubEntails@.
paToSubEntails ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PAEntails a app eqv i phi psi ->
    SubEntails a app eqv i (:~:) (CodiscReal a i) phi psi
paToSubEntails k _ ca (MkPAEntails e hE) = case mkConstC k ca e of
    MkConstC c lC ->
        MkSubEntails
            c
            ( \rx rp _ (MkSatAsmPred Refl r0 er pv) -> case apply2 ca c rx rp of
                Reveal _ Refl -> case hE rp (MkSatPred r0 er pv) of
                    MkSatPred r1 e1 pv1 ->
                        MkSatAsmPred Refl r1 (caTrans ca (caAppL ca rp (lC rx)) e1) pv1
            )

-- | Backward direction of @Sub_(Asm(A))(nabla(I)) =~= P_A(I)@: @SubEntails -> PAEntails@.
subToPAEntails ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEntails a app eqv i (:~:) (CodiscReal a i) phi psi ->
    PAEntails a app eqv i phi psi
subToPAEntails k _ ca (MkSubEntails e hE) = case caApply ca e k of
    Reveal ek Refl ->
        MkPAEntails
            ek
            ( \rp (MkSatPred r0 er pv) -> case hE k rp MkCodiscReal (MkSatAsmPred Refl r0 er pv) of
                MkSatAsmPred Refl r1 e1 pv1 -> MkSatPred r1 e1 pv1
            )

{- | Over codiscrete assemblies, @Exists_(nabla(f))(phi)@ coincides with the
realizability tripos existential @PAExists@ (fiberwise union).
-}
subCodiscreteExistsEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) {mf :: Matchability} (f :: i %mf -> j) (phi :: AsmPred a i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEquiv
        a
        app
        eqv
        j
        (:~:)
        (CodiscReal a j)
        (SubExists a app eqv k s i (:~:) (CodiscReal a i) j (CodiscFunGr i j f) phi)
        (PAExists a eqv i j (CodiscFunGr i j f) phi)
subCodiscreteExistsEquivPA k s ca = case mkPairOps k s ca of
    MkPairOps _ _ _ _ pSnd lSnd pp _ p2L ->
        let lr = case mkConstC k ca pSnd of
                MkConstC c lC ->
                    MkSubEntails
                        c
                        ( \ry rp _ (MkSatAsmPred Refl r0 er (MkSubExists fv _ (MkSatAsmPred Refl r2 e2 pv))) ->
                            case apply2 ca c ry rp of
                                Reveal cr Refl ->
                                    let eAll = caTrans ca (caAppL ca rp (lC ry)) (caTrans ca (lSnd rp) (caTrans ca (p2Eq k s ca rp r0 er) e2))
                                     in satAsmPredIntro ca codiscreteAsmSet cr (MkPAExists fv (MkSatPred r2 eAll pv))
                        )
            rl = case caApply ca pp k of
                Reveal ppk Refl -> case mkConstC k ca ppk of
                    MkConstC c lC ->
                        MkSubEntails
                            c
                            ( \ry rp _ (MkSatAsmPred Refl _ er (MkPAExists fv (MkSatPred r1 e1 pv))) ->
                                case caApply ca ppk rp of
                                    Reveal pkr Refl -> case apply2 ca c ry rp of
                                        Reveal cr Refl ->
                                            let eCr = caAppL ca rp (lC ry)
                                                e2 = caTrans ca (p2Eq k s ca cr pkr eCr) (caTrans ca (p2L k rp) (caTrans ca er e1))
                                             in satAsmPredIntro ca codiscreteAsmSet cr (MkSubExists fv MkCodiscReal (MkSatAsmPred Refl r1 e2 pv))
                            )
         in MkSubEquiv lr rl

{- | Over codiscrete assemblies, @Forall_(nabla(f))(phi)@ coincides with the
realizability tripos universal @PAForall@ (fiberwise intersection).
-}
subCodiscreteForallEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) {mf :: Matchability} (f :: i %mf -> j) (phi :: AsmPred a i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubEquiv
        a
        app
        eqv
        j
        (:~:)
        (CodiscReal a j)
        (SubForall a app eqv i (:~:) (CodiscReal a i) j (CodiscFunGr i j f) phi)
        (PAForall a eqv i j (CodiscFunGr i j f) phi)
subCodiscreteForallEquivPA k s ca =
    -- LR: ry, u |-> u k
    let lr = case mkIdC k s ca of
            MkIdC ic lawI -> case mkConstC k ca k of
                MkConstC kk lKK -> case mkS1C s ca ic kk of
                    MkS1C apK lApK -> case mkConstC k ca apK of
                        MkConstC c lC ->
                            MkSubEntails
                                c
                                ( \ry rp _ (MkSatAsmPred Refl r0 er (MkSubForall hAll)) ->
                                    case apply2 ca c ry rp of
                                        Reveal cr Refl ->
                                            satAsmPredIntro
                                                ca
                                                codiscreteAsmSet
                                                cr
                                                ( MkPAForall
                                                    ( \fv -> case hAll k MkCodiscReal fv of
                                                        MkSatAsmPred Refl r1 e1 pv ->
                                                            let eU = caTrans ca (caAppL ca rp (lC ry)) (useS1 ca kk rp r0 (lApK rp) (caTrans ca (lawI rp) er) (lKK rp))
                                                             in MkSatPred r1 (caTrans ca eU e1) pv
                                                    )
                                                )
                                )
        -- RL: ry, r |-> K r
        rl = case mkConstC k ca k of
            MkConstC c lC ->
                MkSubEntails
                    c
                    ( \ry rp _ (MkSatAsmPred Refl _ er (MkPAForall hAll)) ->
                        case apply2 ca c ry rp of
                            Reveal cr Refl ->
                                satAsmPredIntro
                                    ca
                                    codiscreteAsmSet
                                    cr
                                    ( MkSubForall
                                        ( \rx _ fv -> case hAll fv of
                                            MkSatPred r1 e1 pv ->
                                                let eAll = caTrans ca (caAppL ca rx (caAppL ca rp (lC ry))) (caTrans ca (caK ca @rx rp) (caTrans ca er e1))
                                                 in MkSatAsmPred Refl r1 eAll pv
                                        )
                                    )
                    )
     in MkSubEquiv lr rl
