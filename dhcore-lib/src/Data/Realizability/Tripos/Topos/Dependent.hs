{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Power-set currying ('realizabilityPowerCarrier'), the tripos-to-topos
instantiation @Set[P_A]@ ('realizabilityTriposTopos'), and the full categorical
equivalence @Set[P_A] ~= RT(A)@ between the general tripos-to-topos
construction on the PCA realizability tripos @P_A@ and the direct realizability
topos @RT(A)@ of "Data.Realizability.Topos.Dependent", for every total
combinatory algebra @(a, app, k, s, eqv)@ ('IsCombinatoryAlgebra').

Includes concrete specializations to the combinator term model ('combTermTriposTopos'),
the @{S, K}@ algebra ('skTriposTopos'), and Barker's Iota calculus ('iotaTriposTopos').

See Note [Equivalence Set[P_A] ~= RT(A)].
-}
module Data.Realizability.Tripos.Topos.Dependent (
    -- * Power-set currying and Set[P_A] topos instances
    RTSlice (..),
    RTCurryRel (..),
    realizabilityPowerCarrier,
    realizabilityTriposTopos,
    combTermTriposTopos,
    skTriposTopos,
    iotaTriposTopos,

    -- * Isomorphisms in Set[P]
    TriIso (..),

    -- * Functor F : RT(A) -> Set[P_A]
    RTToTriEq (..),
    RTToTriRel (..),
    rtSetToTriObj,
    rtMorToTriMor,
    rtToTriPreservesId,
    rtToTriPreservesComp,
    rtToTriPreservesEq,
    rtToTriReflectsEq,

    -- * Functor G : Set[P_A] -> RT(A)
    TriToRTEq (..),
    TriToRTRel (..),
    triObjToRTSet,
    triMorToRTMor,
    triToRTPreservesId,
    triToRTPreservesComp,
    triToRTPreservesEq,
    triToRTReflectsEq,

    -- * Natural isomorphisms G(F(X)) ~= X and F(G(Y)) ~= Y
    RTUnitFwdRel (..),
    RTUnitBwdRel (..),
    rtEquivUnit,
    rtEquivUnitNat,
    RTCounitFwdRel (..),
    RTCounitBwdRel (..),
    rtEquivCounit,
    rtEquivCounitNat,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Iota.Dependent (iotaIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Tripos.Dependent (
    AllOk (..),
    DiagRel (..),
    EvalPredRel (..),
    FstRel (..),
    IdRel (..),
    PairOk (..),
    PreEquiv (..),
    SetFun (..),
    SomeRelOut (..),
    SwapRel (..),
    TPred,
    TriPair (..),
 )
import Data.Category.Tripos.Topos.Dependent (
    DiagFstRel (..),
    DiagSndRel (..),
    HasPowerCarrier (..),
    PairMapRel (..),
    Proj12Rel (..),
    Proj13Rel (..),
    Proj23Rel (..),
    TriCompSpec (..),
    TriMor (..),
    TriMorEq,
    TriObj (..),
    TriTriple,
    TripleOk (..),
    TriposTopos,
    compTriMor,
    idTriMor,
    triMorEqFromLeft,
    triposToTopos,
 )
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp (..))
import Data.Combinator.Iota.Properties.Dependent (IotaStep)
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (apply2, iComb, iCombLaw)
import Data.Realizability.Topos.Limits.Dependent (
    Arg31C (..),
    Arg32C (..),
    Arg33C (..),
    B2C (..),
    B3C (..),
    CompC (..),
    Fork3C (..),
    PairOps (..),
    RTComp (..),
    RTIso (..),
    RTMor (..),
    RTMorEq (..),
    RTPred,
    RTSet (..),
    S1C (..),
    SatPred (..),
    SomeRel (..),
    compRT,
    idRT,
    kiComb,
    mkArg31C,
    mkArg32C,
    mkArg33C,
    mkB2C,
    mkB3C,
    mkCompC,
    mkFork3C,
    mkPairOps,
    mkS1C,
    p1Eq,
    p2Eq,
    rtMorEqFromLeft,
    satPredIntro,
    satPredSat,
    useComp,
    useS1,
 )
import Data.Realizability.Tripos.Dependent (
    PEntails (..),
    PExistsGraph (..),
    PExistsPred (..),
    PForallGraph,
    PImpGraph,
    PMeetGraph (..),
    PMeetPred (..),
    PReidxGraph (..),
    PReidxPred (..),
    PTrPred (..),
    combTermTripos,
    iotaTripos,
    realizabilityTripos,
    skTripos,
 )
import Data.Relation.Rewriting.Dependent (Conv)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Equivalence Set[P_A] ~= RT(A)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The direct realizability topos @RT(A)@ ("Data.Realizability.Topos.Dependent")
and the tripos-to-topos construction @Set[P_A]@ ("Data.Category.Tripos.Topos.Dependent"
instantiated at 'realizabilityTripos') are canonically equivalent categories
(Pitts 2002, section 2.3; van Oosten 2008, section 2.4).

The two presentations differ in two small structural ways:

  1. @Set[P_A]@ carries a domain witness @okX :: x -> Type@ on every carrier
     and packs binary relations over @TriPair x y@ with automatic @SatPred@
     saturation in 'PEntails'.
  2. @RT(A)@ uses plain carriers @x@ without @okX@, uncurried relations
     @x -> y -> a -> Type@, and explicit saturation proofs inside 'RTSet' and
     'RTMor'.

Accordingly:

  * @F : RT(A) -> Set[P_A]@ ('rtSetToTriObj', 'rtMorToTriMor') equips each
    @RTSet@ carrier with @AllOk x@ and packs @eqX@ / @relF@ via 'RTToTriEq' /
    'RTToTriRel'.
  * @G : Set[P_A] -> RT(A)@ ('triObjToRTSet', 'triMorToRTMor') restricts the
    carrier @x@ to elements witnessed by @okX@ and saturates @eqX@ / @relF@
    via 'SatPred' inside 'TriToRTEq' / 'TriToRTRel'.
  * Both functors preserve identity, composition, and morphism equality (full
    and faithful), and the unit @G(F(X)) ~= X@ ('rtEquivUnit') and counit
    @F(G(Y)) ~= Y@ ('rtEquivCounit') are natural isomorphisms tracked by the
    underlying PER relations.
-}

-- ---------------------------------------------------------------------------
-- 1. Power-set currying and Set[P_A] topos instances
-- ---------------------------------------------------------------------------

-- | Zero-existential slice GADT making partial application matchable in @P_A@.
data RTSlice (a :: Type) (x :: Type) (z :: Type) (r :: TPred (RTPred a) (TriPair x z)) (vz :: z) (vx :: x) (u :: a) where
    MkRTSlice ::
        forall (a :: Type) (x :: Type) (z :: Type) (r :: TPred (RTPred a) (TriPair x z)) {vz :: z} {vx :: x} {u :: a}.
        r (MkTriPair vx vz) u ->
        RTSlice a x z r vz vx u

-- | Relational currying graph for the realizability tripos @P_A@.
data RTCurryRel (a :: Type) (x :: Type) (z :: Type) (r :: TPred (RTPred a) (TriPair x z)) (vz :: z) (phi :: TPred (RTPred a) x) where
    MkRTCurryRel ::
        forall (a :: Type) (x :: Type) (z :: Type) (r :: TPred (RTPred a) (TriPair x z)) {vz :: z}.
        RTCurryRel a x z r vz (RTSlice a x z r vz)

-- | Every PCA realizability tripos @P_A@ has a 'HasPowerCarrier' instance.
realizabilityPowerCarrier ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    HasPowerCarrier
        (RTPred a)
        (PEntails a app eqv)
        (PMeetGraph a app k s eqv)
        (PImpGraph a app eqv)
        (PReidxGraph a eqv)
        (PExistsGraph a eqv)
        (PForallGraph a eqv)
        (PTrPred a)
        (RTCurryRel a)
realizabilityPowerCarrier k s ca =
    case iComb k s ca of
        Reveal ic Refl ->
            MkHasPowerCarrier
                { pcCurryFun =
                    MkSetFun
                        (\_ -> MkSomeRelOut MkAllOk MkRTCurryRel)
                        (\_ MkRTCurryRel MkRTCurryRel -> Refl)
                        (\_ MkRTCurryRel -> MkAllOk)
                , pcBeta = \MkPReidxGraph MkPReidxGraph ->
                    MkPreEquiv
                        ( MkPEntails
                            ic
                            ( \(MkPairOk _ _) r (MkSatPred _ er1 (MkPReidxPred (MkPairMapRel MkIdRel MkRTCurryRel) (MkSatPred _ er2 (MkPReidxPred MkEvalPredRel (MkSatPred r3 er3 (MkPTrPred (MkRTSlice h))))))) ->
                                case caApply ca ic r of
                                    Reveal _ Refl ->
                                        MkSatPred r3 (caTrans ca (iCombLaw k ca r) (caTrans ca er1 (caTrans ca er2 er3))) h
                            )
                        )
                        ( MkPEntails
                            ic
                            ( \(MkPairOk _ _) r (MkSatPred r1 er1 h) ->
                                case caApply ca ic r of
                                    Reveal ir Refl ->
                                        satPredSat
                                            ca
                                            ir
                                            r
                                            (iCombLaw k ca r)
                                            (satPredIntro ca r (MkPReidxPred (MkPairMapRel MkIdRel MkRTCurryRel) (satPredIntro ca r (MkPReidxPred MkEvalPredRel (MkSatPred r1 er1 (MkPTrPred (MkRTSlice h)))))))
                            )
                        )
                }

-- | Elementary topos @Set[P_A]@ for any total combinatory algebra @A@.
realizabilityTriposTopos ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriposTopos
        (RTPred a)
        (PEntails a app eqv)
        (PMeetGraph a app k s eqv)
        (PImpGraph a app eqv)
        (PReidxGraph a eqv)
        (PExistsGraph a eqv)
        (PForallGraph a eqv)
        (PTrPred a)
        (RTCurryRel a)
realizabilityTriposTopos k s ca =
    triposToTopos (realizabilityTripos k s ca) (realizabilityPowerCarrier k s ca)

-- | Concrete tripos-to-topos @Set[P_{CombTerm}]@ over combinator terms.
combTermTriposTopos ::
    TriposTopos
        (RTPred CombTerm)
        (PEntails CombTerm CApp CombConv)
        (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) CombConv)
        (PImpGraph CombTerm CApp CombConv)
        (PReidxGraph CombTerm CombConv)
        (PExistsGraph CombTerm CombConv)
        (PForallGraph CombTerm CombConv)
        (PTrPred CombTerm)
        (RTCurryRel CombTerm)
combTermTriposTopos = triposToTopos combTermTripos (realizabilityPowerCarrier (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra)

-- | Concrete tripos-to-topos @Set[P_{SK}]@ over the @{S, K}@ algebra.
skTriposTopos ::
    TriposTopos
        (RTPred CombTerm)
        (PEntails CombTerm CApp SKEq)
        (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) SKEq)
        (PImpGraph CombTerm CApp SKEq)
        (PReidxGraph CombTerm SKEq)
        (PExistsGraph CombTerm SKEq)
        (PForallGraph CombTerm SKEq)
        (PTrPred CombTerm)
        (RTCurryRel CombTerm)
skTriposTopos = triposToTopos skTripos (realizabilityPowerCarrier (CComb CK) (CComb CS) skIsCombinatoryAlgebra)

-- | Concrete tripos-to-topos @Set[P_{Iota}]@ over Barker's Iota calculus.
iotaTriposTopos ::
    TriposTopos
        (RTPred IotaTerm)
        (PEntails IotaTerm IApp (Conv IotaStep))
        (PMeetGraph IotaTerm IApp (iotaOp CK) (iotaOp CS) (Conv IotaStep))
        (PImpGraph IotaTerm IApp (Conv IotaStep))
        (PReidxGraph IotaTerm (Conv IotaStep))
        (PExistsGraph IotaTerm (Conv IotaStep))
        (PForallGraph IotaTerm (Conv IotaStep))
        (PTrPred IotaTerm)
        (RTCurryRel IotaTerm)
iotaTriposTopos = triposToTopos iotaTripos (realizabilityPowerCarrier (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra)

-- ---------------------------------------------------------------------------
-- 2. Isomorphisms in Set[P]
-- ---------------------------------------------------------------------------

-- | Isomorphism between two objects in @Set[P]@ with explicit composition witnesses.
type TriIso ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    forall (y :: Type) ->
    (y -> Type) ->
    TPred prop (TriPair y y) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair y x) ->
    TPred prop (TriTriple x y x) ->
    TPred prop (TriTriple x y x) ->
    TPred prop (TriTriple x y x) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriTriple y x y) ->
    TPred prop (TriTriple y x y) ->
    TPred prop (TriTriple y x y) ->
    TPred prop (TriPair y y) ->
    Type
data TriIso prop ent meetR reidxR exR x okX eqX y okY eqY relF relG gf12 gf23 gfm gf fg12 fg23 fgm fg where
    MkTriIso ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (x :: Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x))
            (y :: Type)
            (okY :: y -> Type)
            (eqY :: TPred prop (TriPair y y))
            (relF :: TPred prop (TriPair x y))
            (relG :: TPred prop (TriPair y x))
            (gf12 :: TPred prop (TriTriple x y x))
            (gf23 :: TPred prop (TriTriple x y x))
            (gfm :: TPred prop (TriTriple x y x))
            (gf :: TPred prop (TriPair x x))
            (fg12 :: TPred prop (TriTriple y x y))
            (fg23 :: TPred prop (TriTriple y x y))
            (fgm :: TPred prop (TriTriple y x y))
            (fg :: TPred prop (TriPair y y)).
        { tiFwd :: TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF
        , tiBwd :: TriMor prop ent meetR reidxR exR y okY eqY x okX eqX relG
        , tiCompGF :: TriCompSpec prop meetR reidxR exR x y x okX okY okX relF relG gf12 gf23 gfm gf
        , tiCompFG :: TriCompSpec prop meetR reidxR exR y x y okY okX okY relG relF fg12 fg23 fgm fg
        , tiLeftInv :: TriMorEq prop ent x okX x okX gf eqX
        , tiRightInv :: TriMorEq prop ent y okY y okY fg eqY
        } ->
        TriIso prop ent meetR reidxR exR x okX eqX y okY eqY relF relG gf12 gf23 gfm gf fg12 fg23 fgm fg

-- ---------------------------------------------------------------------------
-- 3. Functor F : RT(A) -> Set[P_A]
-- ---------------------------------------------------------------------------

-- | Pack an @RT(A)@ partial equivalence relation into a @Set[P_A]@ predicate on @TriPair x x@.
data RTToTriEq (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) (p :: TriPair x x) (r :: a) where
    MkRTToTriEq ::
        forall (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) {u :: x} {v :: x} {r :: a}.
        eqX u v r ->
        RTToTriEq a x eqX (MkTriPair u v) r

-- | Pack an @RT(A)@ functional relation into a @Set[P_A]@ predicate on @TriPair x y@.
data RTToTriRel (a :: Type) (x :: Type) (y :: Type) (relF :: x -> y -> a -> Type) (p :: TriPair x y) (r :: a) where
    MkRTToTriRel ::
        forall (a :: Type) (x :: Type) (y :: Type) (relF :: x -> y -> a -> Type) {u :: x} {v :: y} {r :: a}.
        relF u v r ->
        RTToTriRel a x y relF (MkTriPair u v) r

-- | Map any @RT(A)@ object @RTSet@ to a @Set[P_A]@ object @TriObj@.
rtSetToTriObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    TriObj (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) x (AllOk x) (RTToTriEq a x eqX)
rtSetToTriObj k s ca (MkRTSet _ rsym hsym rtrans htrans) =
    case mkPairOps k s ca of
        MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ ->
            case mkCompC k s ca rtrans pFst of
                MkCompC tr1 lTr1 -> case mkS1C s ca tr1 pSnd of
                    MkS1C cTrans lTrans ->
                        MkTriObj
                            { toSym = \MkPReidxGraph ->
                                MkPEntails
                                    rsym
                                    ( \(MkPairOk _ _) r (MkSatPred r' err' (MkRTToTriEq h)) ->
                                        case caApply ca rsym r of
                                            Reveal _ Refl -> case caApply ca rsym r' of
                                                Reveal rr' Refl ->
                                                    MkSatPred rr' (caAppR ca rsym err') (MkPReidxPred MkSwapRel (satPredIntro ca rr' (MkRTToTriEq (hsym r' h))))
                                    )
                            , toTrans = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                MkPEntails
                                    cTrans
                                    ( \(MkTripleOk _ _ _) r (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTToTriEq h1)))) (MkSatPred _ ea2 (MkPReidxPred MkProj23Rel (MkSatPred a2' ea2' (MkRTToTriEq h2)))))) ->
                                        case caApply ca cTrans r of
                                            Reveal _ Refl -> case caApply ca r' k of
                                                Reveal _ Refl -> case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r' ki of
                                                        Reveal _ Refl -> case caApply ca rtrans a1' of
                                                            Reveal t1 Refl -> case caApply ca t1 a2' of
                                                                Reveal t2 Refl ->
                                                                    let e1 = caTrans ca (useComp ca rtrans (lTr1 r') (caTrans ca (lFst r') (caTrans ca ea1 ea1'))) (caRefl ca t1)
                                                                        e2 = caTrans ca (lSnd r') (caTrans ca ea2 ea2')
                                                                        eAll = caTrans ca (caAppR ca cTrans err') (useS1 ca pSnd r' t1 (lTrans r') e1 e2)
                                                                     in MkSatPred t2 eAll (MkPReidxPred MkProj13Rel (satPredIntro ca t2 (MkRTToTriEq (htrans a1' a2' h1 h2))))
                                    )
                            }

-- | Map any @RT(A)@ morphism @RTMor@ to a @Set[P_A]@ morphism @TriMor@.
rtMorToTriMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    TriMor
        (RTPred a)
        (PEntails a app eqv)
        (PMeetGraph a app k s eqv)
        (PReidxGraph a eqv)
        (PExistsGraph a eqv)
        x
        (AllOk x)
        (RTToTriEq a x eqX)
        y
        (AllOk y)
        (RTToTriEq a y eqY)
        (RTToTriRel a x y relF)
rtMorToTriMor k s ca (MkRTMor setX setY _ rSL hSL rSR hSR rRel hRel rSv hSv rTot hTot) =
    case mkPairOps k s ca of
        MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ ->
            -- extL(r): rRel (P2 r) (P1 r) (rSR (P2 r))
            case mkCompC k s ca rRel pSnd of
                MkCompC relP2 lRelP2 -> case mkS1C s ca relP2 pFst of
                    MkS1C relP21 lRelP21 -> case mkCompC k s ca rSR pSnd of
                        MkCompC srP2 lSrP2 -> case mkS1C s ca relP21 srP2 of
                            MkS1C cExtL lExtL ->
                                -- extR(r): rRel (P1 r) (rSL (P1 r)) (P2 r)
                                case mkCompC k s ca rRel pFst of
                                    MkCompC relP1 lRelP1 -> case mkCompC k s ca rSL pFst of
                                        MkCompC slP1 lSlP1 -> case mkS1C s ca relP1 slP1 of
                                            MkS1C relP1S lRelP1S -> case mkS1C s ca relP1S pSnd of
                                                MkS1C cExtR lExtR ->
                                                    -- sv(r): rSv (P1 r) (P2 r)
                                                    case mkCompC k s ca rSv pFst of
                                                        MkCompC svP1 lSvP1 -> case mkS1C s ca svP1 pSnd of
                                                            MkS1C cSv lSv ->
                                                                MkTriMor
                                                                    { tmDom = rtSetToTriObj k s ca setX
                                                                    , tmCod = rtSetToTriObj k s ca setY
                                                                    , tmStrictL = \MkPReidxGraph ->
                                                                        MkPEntails
                                                                            rSL
                                                                            ( \(MkPairOk _ _) _ (MkSatPred r' err' (MkRTToTriRel hf)) ->
                                                                                case caApply ca rSL r' of
                                                                                    Reveal u Refl ->
                                                                                        MkSatPred u (caAppR ca rSL err') (MkPReidxPred MkDiagFstRel (satPredIntro ca u (MkRTToTriEq (hSL r' hf))))
                                                                            )
                                                                    , tmStrictR = \MkPReidxGraph ->
                                                                        MkPEntails
                                                                            rSR
                                                                            ( \(MkPairOk _ _) _ (MkSatPred r' err' (MkRTToTriRel hf)) ->
                                                                                case caApply ca rSR r' of
                                                                                    Reveal u Refl ->
                                                                                        MkSatPred u (caAppR ca rSR err') (MkPReidxPred MkDiagSndRel (satPredIntro ca u (MkRTToTriEq (hSR r' hf))))
                                                                            )
                                                                    , tmExtL = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                                                        MkPEntails
                                                                            cExtL
                                                                            ( \(MkTripleOk _ _ _) _ (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTToTriEq hx)))) (MkSatPred _ ea2 (MkPReidxPred MkProj13Rel (MkSatPred a2' ea2' (MkRTToTriRel hf)))))) ->
                                                                                case caApply ca rRel a2' of
                                                                                    Reveal t1 Refl -> case caApply ca t1 a1' of
                                                                                        Reveal t2 Refl -> case caApply ca rSR a2' of
                                                                                            Reveal sy Refl -> case caApply ca t2 sy of
                                                                                                Reveal t3 Refl ->
                                                                                                    let eP1 = caTrans ca (lFst r') (caTrans ca ea1 ea1')
                                                                                                        eP2 = caTrans ca (lSnd r') (caTrans ca ea2 ea2')
                                                                                                        e1 = useComp ca rRel (lRelP2 r') eP2
                                                                                                        e2 = useS1 ca pFst r' t1 (lRelP21 r') e1 eP1
                                                                                                        e3 = useComp ca rSR (lSrP2 r') eP2
                                                                                                        eAll = caTrans ca (caAppR ca cExtL err') (useS1 ca srP2 r' t2 (lExtL r') e2 e3)
                                                                                                     in MkSatPred t3 eAll (MkPReidxPred MkProj23Rel (satPredIntro ca t3 (MkRTToTriRel (hRel a2' a1' sy hf hx (hSR a2' hf)))))
                                                                            )
                                                                    , tmExtR = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                                                        MkPEntails
                                                                            cExtR
                                                                            ( \(MkTripleOk _ _ _) _ (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTToTriRel hf)))) (MkSatPred _ ea2 (MkPReidxPred MkProj23Rel (MkSatPred a2' ea2' (MkRTToTriEq hy)))))) ->
                                                                                case caApply ca rRel a1' of
                                                                                    Reveal t1 Refl -> case caApply ca rSL a1' of
                                                                                        Reveal sx Refl -> case caApply ca t1 sx of
                                                                                            Reveal t2 Refl -> case caApply ca t2 a2' of
                                                                                                Reveal t3 Refl ->
                                                                                                    let eP1 = caTrans ca (lFst r') (caTrans ca ea1 ea1')
                                                                                                        eP2 = caTrans ca (lSnd r') (caTrans ca ea2 ea2')
                                                                                                        e1 = useComp ca rRel (lRelP1 r') eP1
                                                                                                        e2 = useComp ca rSL (lSlP1 r') eP1
                                                                                                        e3 = useS1 ca slP1 r' t1 (lRelP1S r') e1 e2
                                                                                                        eAll = caTrans ca (caAppR ca cExtR err') (useS1 ca pSnd r' t2 (lExtR r') e3 eP2)
                                                                                                     in MkSatPred t3 eAll (MkPReidxPred MkProj13Rel (satPredIntro ca t3 (MkRTToTriRel (hRel a1' sx a2' hf (hSL a1' hf) hy))))
                                                                            )
                                                                    , tmSingleVal = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                                                        MkPEntails
                                                                            cSv
                                                                            ( \(MkTripleOk _ _ _) _ (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTToTriRel h1)))) (MkSatPred _ ea2 (MkPReidxPred MkProj13Rel (MkSatPred a2' ea2' (MkRTToTriRel h2)))))) ->
                                                                                case caApply ca rSv a1' of
                                                                                    Reveal t1 Refl -> case caApply ca t1 a2' of
                                                                                        Reveal t2 Refl ->
                                                                                            let eP1 = caTrans ca (lFst r') (caTrans ca ea1 ea1')
                                                                                                eP2 = caTrans ca (lSnd r') (caTrans ca ea2 ea2')
                                                                                                eAll = caTrans ca (caAppR ca cSv err') (useS1 ca pSnd r' t1 (lSv r') (useComp ca rSv (lSvP1 r') eP1) eP2)
                                                                                             in MkSatPred t2 eAll (MkPReidxPred MkProj23Rel (satPredIntro ca t2 (MkRTToTriEq (hSv a1' a2' h1 h2))))
                                                                            )
                                                                    , tmTotal = \MkPReidxGraph MkPExistsGraph ->
                                                                        MkPEntails
                                                                            rTot
                                                                            ( \_ _ (MkSatPred _ err' (MkPReidxPred MkDiagRel (MkSatPred rx erx (MkRTToTriEq hx)))) ->
                                                                                case caApply ca rTot rx of
                                                                                    Reveal res Refl -> case hTot rx hx of
                                                                                        MkSomeRel hf ->
                                                                                            MkSatPred res (caAppR ca rTot (caTrans ca err' erx)) (MkPExistsPred (MkPairOk MkAllOk MkAllOk) MkFstRel (satPredIntro ca res (MkRTToTriRel hf)))
                                                                            )
                                                                    }

-- | Functor @F : RT(A) -> Set[P_A]@ preserves identity morphisms.
rtToTriPreservesId ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMorEq (RTPred a) (PEntails a app eqv) x (AllOk x) x (AllOk x) (RTToTriRel a x x eqX) (RTToTriEq a x eqX)
rtToTriPreservesId k s ca =
    case iComb k s ca of
        Reveal ic Refl ->
            MkPreEquiv
                ( MkPEntails
                    ic
                    ( \(MkPairOk _ _) r (MkSatPred r' err' (MkRTToTriRel h)) ->
                        MkSatPred r' (caTrans ca (iCombLaw k ca r) err') (MkRTToTriEq h)
                    )
                )
                ( MkPEntails
                    ic
                    ( \(MkPairOk _ _) r (MkSatPred r' err' (MkRTToTriEq h)) ->
                        MkSatPred r' (caTrans ca (iCombLaw k ca r) err') (MkRTToTriRel h)
                    )
                )

-- | Functor @F : RT(A) -> Set[P_A]@ preserves composition.
rtToTriPreservesComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: y -> z -> a -> Type)
        (f12 :: TPred (RTPred a) (TriTriple x y z))
        (g23 :: TPred (RTPred a) (TriTriple x y z))
        (fg :: TPred (RTPred a) (TriTriple x y z))
        (relGF :: TPred (RTPred a) (TriPair x z)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x y z (AllOk x) (AllOk y) (AllOk z) (RTToTriRel a x y relF) (RTToTriRel a y z relG) f12 g23 fg relGF ->
    TriMorEq (RTPred a) (PEntails a app eqv) x (AllOk x) z (AllOk z) (RTToTriRel a x z (RTComp a app k s x y z relF relG)) relGF
rtToTriPreservesComp k s ca (MkRTMor _ _ satF _ _ _ _ _ _ _ _ _ _) (MkRTMor _ _ satG _ _ _ _ _ _ _ _ _ _) (MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph) =
    case iComb k s ca of
        Reveal ic Refl ->
            MkPreEquiv
                ( MkPEntails
                    ic
                    ( \(MkPairOk _ _) r (MkSatPred r' err' (MkRTToTriRel (MkRTComp hf hg))) ->
                        case caApply ca r' k of
                            Reveal p1r' Refl -> case kiComb k s ca of
                                Reveal ki Refl -> case caApply ca r' ki of
                                    Reveal p2r' Refl ->
                                        MkSatPred
                                            r'
                                            (caTrans ca (iCombLaw k ca r) err')
                                            (MkPExistsPred (MkTripleOk MkAllOk MkAllOk MkAllOk) MkProj13Rel (satPredIntro ca r' (MkPMeetPred (satPredIntro ca p1r' (MkPReidxPred MkProj12Rel (satPredIntro ca p1r' (MkRTToTriRel hf)))) (satPredIntro ca p2r' (MkPReidxPred MkProj23Rel (satPredIntro ca p2r' (MkRTToTriRel hg)))))))
                    )
                )
                ( MkPEntails
                    ic
                    ( \(MkPairOk _ _) r (MkSatPred _ err' (MkPExistsPred (MkTripleOk _ _ _) MkProj13Rel (MkSatPred r1 er1 (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTToTriRel hf)))) (MkSatPred _ ea2 (MkPReidxPred MkProj23Rel (MkSatPred a2' ea2' (MkRTToTriRel hg)))))))) ->
                        case caApply ca r1 k of
                            Reveal p1r1 Refl -> case kiComb k s ca of
                                Reveal ki Refl -> case caApply ca r1 ki of
                                    Reveal p2r1 Refl ->
                                        MkSatPred
                                            r1
                                            (caTrans ca (iCombLaw k ca r) (caTrans ca err' er1))
                                            (MkRTToTriRel (MkRTComp (satF p1r1 a1' (caTrans ca ea1 ea1') hf) (satG p2r1 a2' (caTrans ca ea2 ea2') hg)))
                    )
                )

-- | Functor @F@ preserves morphism equality.
rtToTriPreservesEq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (x :: Type) (y :: Type) (relF :: x -> y -> a -> Type) (relG :: x -> y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    RTMorEq a app x y relF relG ->
    TriMorEq (RTPred a) (PEntails a app eqv) x (AllOk x) y (AllOk y) (RTToTriRel a x y relF) (RTToTriRel a x y relG)
rtToTriPreservesEq ca (MkRTMorEq eLR hLR eRL hRL) =
    MkPreEquiv
        ( MkPEntails
            eLR
            ( \(MkPairOk _ _) _ (MkSatPred r' err' (MkRTToTriRel hf)) ->
                case caApply ca eLR r' of
                    Reveal u Refl -> MkSatPred u (caAppR ca eLR err') (MkRTToTriRel (hLR r' hf))
            )
        )
        ( MkPEntails
            eRL
            ( \(MkPairOk _ _) _ (MkSatPred r' err' (MkRTToTriRel hg)) ->
                case caApply ca eRL r' of
                    Reveal u Refl -> MkSatPred u (caAppR ca eRL err') (MkRTToTriRel (hRL r' hg))
            )
        )

-- | Functor @F@ reflects morphism equality (faithful on @RTMor@).
rtToTriReflectsEq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type) (relG :: x -> y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    TriMorEq (RTPred a) (PEntails a app eqv) x (AllOk x) y (AllOk y) (RTToTriRel a x y relF) (RTToTriRel a x y relG) ->
    RTMorEq a app x y relF relG
rtToTriReflectsEq ca (MkRTMor _ _ satF _ _ _ _ _ _ _ _ _ _) (MkRTMor _ _ satG _ _ _ _ _ _ _ _ _ _) (MkPreEquiv (MkPEntails eLR hLR) (MkPEntails eRL hRL)) =
    MkRTMorEq
        eLR
        ( \r hf -> case caApply ca eLR r of
            Reveal er Refl -> case hLR (MkPairOk MkAllOk MkAllOk) r (satPredIntro ca r (MkRTToTriRel hf)) of
                MkSatPred r' err' (MkRTToTriRel hg) -> satG er r' err' hg
        )
        eRL
        ( \r hg -> case caApply ca eRL r of
            Reveal er Refl -> case hRL (MkPairOk MkAllOk MkAllOk) r (satPredIntro ca r (MkRTToTriRel hg)) of
                MkSatPred r' err' (MkRTToTriRel hf) -> satF er r' err' hf
        )

-- ---------------------------------------------------------------------------
-- 4. Functor G : Set[P_A] -> RT(A)
-- ---------------------------------------------------------------------------

-- | Saturated partial equivalence relation on @x@ induced by a @Set[P_A]@ object.
data TriToRTEq (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)) (u :: x) (v :: x) (r :: a) where
    MkTriToRTEq ::
        forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)) {u :: x} {v :: x} {r :: a}.
        okX u ->
        okX v ->
        SatPred a eqv (eqX (MkTriPair u v)) r ->
        TriToRTEq a eqv x okX eqX u v r

-- | Saturated functional relation on @x@ and @y@ induced by a @Set[P_A]@ morphism.
data TriToRTRel (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (y :: Type) (okY :: y -> Type) (relF :: TPred (RTPred a) (TriPair x y)) (u :: x) (v :: y) (r :: a) where
    MkTriToRTRel ::
        forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (y :: Type) (okY :: y -> Type) (relF :: TPred (RTPred a) (TriPair x y)) {u :: x} {v :: y} {r :: a}.
        okX u ->
        okY v ->
        SatPred a eqv (relF (MkTriPair u v)) r ->
        TriToRTRel a eqv x okX y okY relF u v r

-- | Map any @Set[P_A]@ object @TriObj@ to an @RT(A)@ object @RTSet@.
triObjToRTSet ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriObj (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) x okX eqX ->
    RTSet a app eqv x (TriToRTEq a eqv x okX eqX)
triObjToRTSet k s ca (MkTriObj symF transF) =
    case (symF MkPReidxGraph, transF MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, mkPairOps k s ca) of
        (MkPEntails eSym hSym, MkPEntails eTrans hTrans, MkPairOps _ _ _ _ _ _ pp p1L p2L) ->
            case mkB2C k s ca eTrans pp of
                MkB2C cTrans lTrans ->
                    MkRTSet
                        (\r1 r2 e12 (MkTriToRTEq ou ov sp) -> MkTriToRTEq ou ov (satPredSat ca r1 r2 e12 sp))
                        eSym
                        ( \r (MkTriToRTEq ou ov sp) ->
                            case caApply ca eSym r of
                                Reveal res Refl -> case hSym (MkPairOk ou ov) r sp of
                                    MkSatPred r' err' (MkPReidxPred MkSwapRel sp2) ->
                                        MkTriToRTEq ov ou (satPredSat ca res r' err' sp2)
                        )
                        cTrans
                        ( \r1 r2 (MkTriToRTEq ou ov sp1) (MkTriToRTEq _ ow sp2) ->
                            case apply2 ca cTrans r1 r2 of
                                Reveal res Refl -> case apply2 ca pp r1 r2 of
                                    Reveal pr Refl -> case caApply ca pr k of
                                        Reveal p1v Refl -> case kiComb k s ca of
                                            Reveal ki Refl -> case caApply ca pr ki of
                                                Reveal p2v Refl ->
                                                    let mWitness =
                                                            satPredIntro
                                                                ca
                                                                pr
                                                                ( MkPMeetPred
                                                                    (satPredSat ca p1v r1 (p1L r1 r2) (satPredIntro ca r1 (MkPReidxPred MkProj12Rel sp1)))
                                                                    (satPredSat ca p2v r2 (p2L r1 r2) (satPredIntro ca r2 (MkPReidxPred MkProj23Rel sp2)))
                                                                )
                                                     in case hTrans (MkTripleOk ou ov ow) pr mWitness of
                                                            MkSatPred r' err' (MkPReidxPred MkProj13Rel spOut) ->
                                                                MkTriToRTEq ou ow (satPredSat ca res r' (caTrans ca (lTrans r1 r2) err') spOut)
                        )

-- | Map any @Set[P_A]@ morphism @TriMor@ to an @RT(A)@ morphism @RTMor@.
triMorToRTMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) (relF :: TPred (RTPred a) (TriPair x y)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMor (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x okX eqX y okY eqY relF ->
    RTMor a app eqv x (TriToRTEq a eqv x okX eqX) y (TriToRTEq a eqv y okY eqY) (TriToRTRel a eqv x okX y okY relF)
triMorToRTMor k s ca (MkTriMor domX codY slF srF extLF extRF svF totF) =
    case (slF MkPReidxGraph, srF MkPReidxGraph, extLF MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, extRF MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, svF MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, totF MkPReidxGraph MkPExistsGraph, mkPairOps k s ca) of
        (MkPEntails eSL hSL, MkPEntails eSR hSR, MkPEntails eEL hEL, MkPEntails eER hER, MkPEntails eSv hSv, MkPEntails eTot hTot, po@(MkPairOps _ _ _ _ _ _ pp p1L p2L)) ->
            case (mkB2C k s ca eSv pp, mkArg31C k s ca, mkArg32C k ca, mkArg33C k s ca) of
                (MkB2C cSv lSv, MkArg31C a1 l1, MkArg32C a2 l2, MkArg33C a3 l3) ->
                    case mkFork3C k s ca po a2 a1 of
                        MkFork3C pXF lXF1 lXF2 -> case mkB3C k s ca eEL pXF of
                            MkB3C step1 lStep1 -> case mkFork3C k s ca po step1 a3 of
                                MkFork3C pFY lFY1 lFY2 -> case mkB3C k s ca eER pFY of
                                    MkB3C cRel lRel ->
                                        MkRTMor
                                            (triObjToRTSet k s ca domX)
                                            (triObjToRTSet k s ca codY)
                                            (\r1 r2 e12 (MkTriToRTRel ou ov sp) -> MkTriToRTRel ou ov (satPredSat ca r1 r2 e12 sp))
                                            eSL
                                            ( \r (MkTriToRTRel ou ov sp) ->
                                                case caApply ca eSL r of
                                                    Reveal res Refl -> case hSL (MkPairOk ou ov) r sp of
                                                        MkSatPred r' err' (MkPReidxPred MkDiagFstRel spX) ->
                                                            MkTriToRTEq ou ou (satPredSat ca res r' err' spX)
                                            )
                                            eSR
                                            ( \r (MkTriToRTRel ou ov sp) ->
                                                case caApply ca eSR r of
                                                    Reveal res Refl -> case hSR (MkPairOk ou ov) r sp of
                                                        MkSatPred r' err' (MkPReidxPred MkDiagSndRel spY) ->
                                                            MkTriToRTEq ov ov (satPredSat ca res r' err' spY)
                                            )
                                            cRel
                                            ( \rf rx ry (MkTriToRTRel ou1 ow1 spF) (MkTriToRTEq _ ou2 spX) (MkTriToRTEq _ ow2 spY) ->
                                                case apply2 ca cRel rf rx of
                                                    Reveal c1 Refl -> case caApply ca c1 ry of
                                                        Reveal res Refl -> case apply2 ca pXF rf rx of
                                                            Reveal pxf1 Refl -> case caApply ca pxf1 ry of
                                                                Reveal pxf Refl -> case caApply ca pxf k of
                                                                    Reveal pxfL Refl -> case kiComb k s ca of
                                                                        Reveal ki Refl -> case caApply ca pxf ki of
                                                                            Reveal pxfR Refl -> case apply2 ca step1 rf rx of
                                                                                Reveal st1 Refl -> case caApply ca st1 ry of
                                                                                    Reveal stv Refl -> case apply2 ca pFY rf rx of
                                                                                        Reveal pfy1 Refl -> case caApply ca pfy1 ry of
                                                                                            Reveal pfy Refl -> case caApply ca pfy k of
                                                                                                Reveal pfyL Refl -> case caApply ca pfy ki of
                                                                                                    Reveal pfyR Refl ->
                                                                                                        let m1 =
                                                                                                                satPredIntro
                                                                                                                    ca
                                                                                                                    pxf
                                                                                                                    ( MkPMeetPred
                                                                                                                        (satPredSat ca pxfL rx (caTrans ca (lXF1 rf rx ry) (l2 rf rx ry)) (satPredIntro ca rx (MkPReidxPred MkProj12Rel spX)))
                                                                                                                        (satPredSat ca pxfR rf (caTrans ca (lXF2 rf rx ry) (l1 rf rx ry)) (satPredIntro ca rf (MkPReidxPred MkProj13Rel spF)))
                                                                                                                    )
                                                                                                         in case hEL (MkTripleOk ou1 ou2 ow1) pxf m1 of
                                                                                                                MkSatPred rMid erMid (MkPReidxPred MkProj23Rel spMid) ->
                                                                                                                    let spSt = satPredSat ca stv rMid (caTrans ca (lStep1 rf rx ry) erMid) spMid
                                                                                                                        m2 =
                                                                                                                            satPredIntro
                                                                                                                                ca
                                                                                                                                pfy
                                                                                                                                ( MkPMeetPred
                                                                                                                                    (satPredSat ca pfyL stv (lFY1 rf rx ry) (satPredIntro ca stv (MkPReidxPred MkProj12Rel spSt)))
                                                                                                                                    (satPredSat ca pfyR ry (caTrans ca (lFY2 rf rx ry) (l3 rf rx ry)) (satPredIntro ca ry (MkPReidxPred MkProj23Rel spY)))
                                                                                                                                )
                                                                                                                     in case hER (MkTripleOk ou2 ow1 ow2) pfy m2 of
                                                                                                                            MkSatPred rOut erOut (MkPReidxPred MkProj13Rel spOut) ->
                                                                                                                                MkTriToRTRel ou2 ow2 (satPredSat ca res rOut (caTrans ca (lRel rf rx ry) erOut) spOut)
                                            )
                                            cSv
                                            ( \r1 r2 (MkTriToRTRel ou ow1 sp1) (MkTriToRTRel _ ow2 sp2) ->
                                                case apply2 ca cSv r1 r2 of
                                                    Reveal res Refl -> case apply2 ca pp r1 r2 of
                                                        Reveal pr Refl -> case caApply ca pr k of
                                                            Reveal p1v Refl -> case kiComb k s ca of
                                                                Reveal ki Refl -> case caApply ca pr ki of
                                                                    Reveal p2v Refl ->
                                                                        let mW =
                                                                                satPredIntro
                                                                                    ca
                                                                                    pr
                                                                                    ( MkPMeetPred
                                                                                        (satPredSat ca p1v r1 (p1L r1 r2) (satPredIntro ca r1 (MkPReidxPred MkProj12Rel sp1)))
                                                                                        (satPredSat ca p2v r2 (p2L r1 r2) (satPredIntro ca r2 (MkPReidxPred MkProj13Rel sp2)))
                                                                                    )
                                                                         in case hSv (MkTripleOk ou ow1 ow2) pr mW of
                                                                                MkSatPred rOut erOut (MkPReidxPred MkProj23Rel spOut) ->
                                                                                    MkTriToRTEq ow1 ow2 (satPredSat ca res rOut (caTrans ca (lSv r1 r2) erOut) spOut)
                                            )
                                            eTot
                                            ( \rx (MkTriToRTEq ou _ spX) ->
                                                case caApply ca eTot rx of
                                                    Reveal res Refl -> case hTot ou rx (satPredIntro ca rx (MkPReidxPred MkDiagRel spX)) of
                                                        MkSatPred rOut erOut (MkPExistsPred (MkPairOk _ ov) MkFstRel spF) ->
                                                            MkSomeRel (MkTriToRTRel ou ov (satPredSat ca res rOut erOut spF))
                                            )

-- | Functor @G : Set[P_A] -> RT(A)@ preserves identity morphisms.
triToRTPreservesId ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMorEq a app x x (TriToRTRel a eqv x okX x okX eqX) (TriToRTEq a eqv x okX eqX)
triToRTPreservesId k s ca =
    case iComb k s ca of
        Reveal ic Refl ->
            MkRTMorEq
                ic
                (\r (MkTriToRTRel ou ov sp) -> case caApply ca ic r of Reveal ir Refl -> MkTriToRTEq ou ov (satPredSat ca ir r (iCombLaw k ca r) sp))
                ic
                (\r (MkTriToRTEq ou ov sp) -> case caApply ca ic r of Reveal ir Refl -> MkTriToRTRel ou ov (satPredSat ca ir r (iCombLaw k ca r) sp))

-- | Functor @G : Set[P_A] -> RT(A)@ preserves composition.
triToRTPreservesComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (okX :: x -> Type)
        (y :: Type)
        (okY :: y -> Type)
        (z :: Type)
        (okZ :: z -> Type)
        (relF :: TPred (RTPred a) (TriPair x y))
        (relG :: TPred (RTPred a) (TriPair y z))
        (f12 :: TPred (RTPred a) (TriTriple x y z))
        (g23 :: TPred (RTPred a) (TriTriple x y z))
        (fg :: TPred (RTPred a) (TriTriple x y z))
        (relGF :: TPred (RTPred a) (TriPair x z)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x y z okX okY okZ relF relG f12 g23 fg relGF ->
    RTMorEq a app x z (TriToRTRel a eqv x okX z okZ relGF) (RTComp a app k s x y z (TriToRTRel a eqv x okX y okY relF) (TriToRTRel a eqv y okY z okZ relG))
triToRTPreservesComp k s ca (MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph) =
    case iComb k s ca of
        Reveal ic Refl ->
            MkRTMorEq
                ic
                ( \r (MkTriToRTRel ou ow (MkSatPred _ err' (MkPExistsPred (MkTripleOk _ oy _) MkProj13Rel (MkSatPred r1 er1 (MkPMeetPred (MkSatPred a1 ea1 (MkPReidxPred MkProj12Rel sp1)) (MkSatPred a2 ea2 (MkPReidxPred MkProj23Rel sp2))))))) ->
                    case caApply ca ic r of
                        Reveal ir Refl -> case caApply ca ir k of
                            Reveal p1ir Refl -> case kiComb k s ca of
                                Reveal ki Refl -> case caApply ca ir ki of
                                    Reveal p2ir Refl ->
                                        let eIrR1 :: eqv ir r1
                                            eIrR1 = caTrans ca (iCombLaw k ca r) (caTrans ca err' er1)
                                            e1 = caTrans ca (p1Eq k ca ir r1 eIrR1) ea1
                                            e2 = caTrans ca (p2Eq k s ca ir r1 eIrR1) ea2
                                         in MkRTComp (MkTriToRTRel ou oy (satPredSat ca p1ir a1 e1 sp1)) (MkTriToRTRel oy ow (satPredSat ca p2ir a2 e2 sp2))
                )
                ic
                ( \r (MkRTComp (MkTriToRTRel ou ov sp1) (MkTriToRTRel _ ow sp2)) ->
                    case caApply ca ic r of
                        Reveal ir Refl -> case caApply ca r k of
                            Reveal p1r Refl -> case kiComb k s ca of
                                Reveal ki Refl -> case caApply ca r ki of
                                    Reveal p2r Refl ->
                                        MkTriToRTRel
                                            ou
                                            ow
                                            ( satPredSat
                                                ca
                                                ir
                                                r
                                                (iCombLaw k ca r)
                                                (satPredIntro ca r (MkPExistsPred (MkTripleOk ou ov ow) MkProj13Rel (satPredIntro ca r (MkPMeetPred (satPredIntro ca p1r (MkPReidxPred MkProj12Rel sp1)) (satPredIntro ca p2r (MkPReidxPred MkProj23Rel sp2))))))
                                            )
                )

-- | Functor @G@ preserves morphism equality.
triToRTPreservesEq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (y :: Type) (okY :: y -> Type) (relF :: TPred (RTPred a) (TriPair x y)) (relG :: TPred (RTPred a) (TriPair x y)).
    IsCombinatoryAlgebra a app k s eqv ->
    TriMorEq (RTPred a) (PEntails a app eqv) x okX y okY relF relG ->
    RTMorEq a app x y (TriToRTRel a eqv x okX y okY relF) (TriToRTRel a eqv x okX y okY relG)
triToRTPreservesEq _ (MkPreEquiv (MkPEntails eLR hLR) (MkPEntails eRL hRL)) =
    MkRTMorEq
        eLR
        (\r (MkTriToRTRel ou ov sp) -> MkTriToRTRel ou ov (hLR (MkPairOk ou ov) r sp))
        eRL
        (\r (MkTriToRTRel ou ov sp) -> MkTriToRTRel ou ov (hRL (MkPairOk ou ov) r sp))

-- | Functor @G@ reflects morphism equality (faithful on @TriMor@).
triToRTReflectsEq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (y :: Type) (okY :: y -> Type) (relF :: TPred (RTPred a) (TriPair x y)) (relG :: TPred (RTPred a) (TriPair x y)).
    RTMorEq a app x y (TriToRTRel a eqv x okX y okY relF) (TriToRTRel a eqv x okX y okY relG) ->
    TriMorEq (RTPred a) (PEntails a app eqv) x okX y okY relF relG
triToRTReflectsEq (MkRTMorEq eLR hLR eRL hRL) =
    MkPreEquiv
        (MkPEntails eLR (\(MkPairOk ou ov) r sp -> case hLR r (MkTriToRTRel ou ov sp) of MkTriToRTRel _ _ sp' -> sp'))
        (MkPEntails eRL (\(MkPairOk ou ov) r sp -> case hRL r (MkTriToRTRel ou ov sp) of MkTriToRTRel _ _ sp' -> sp'))

-- ---------------------------------------------------------------------------
-- 5. Natural isomorphisms G(F(X)) ~= X and F(G(Y)) ~= Y
-- ---------------------------------------------------------------------------

-- | Forward unit relation @eta_X : G(F(X)) -> X@ in @RT(A)@.
data RTUnitFwdRel (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) (u :: x) (v :: x) (r :: a) where
    MkRTUnitFwdRel ::
        forall (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) {u :: x} {v :: x} {r :: a}.
        eqX u v r ->
        RTUnitFwdRel a x eqX u v r

-- | Inverse unit relation @eta_X^{-1} : X -> G(F(X))@ in @RT(A)@.
data RTUnitBwdRel (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) (u :: x) (v :: x) (r :: a) where
    MkRTUnitBwdRel ::
        forall (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) {u :: x} {v :: x} {r :: a}.
        eqX u v r ->
        RTUnitBwdRel a x eqX u v r

-- | Unit isomorphism @G(F(X)) ~= X@ in @RT(A)@.
rtEquivUnit ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTIso
        a
        app
        eqv
        k
        s
        x
        (TriToRTEq a eqv x (AllOk x) (RTToTriEq a x eqX))
        x
        eqX
        (RTUnitFwdRel a x eqX)
        (RTUnitBwdRel a x eqX)
rtEquivUnit k s ca setX@(MkRTSet satX _ _ rtrans htrans) =
    let setGF = triObjToRTSet k s ca (rtSetToTriObj k s ca setX)
     in case (idRT k s ca setX, mkPairOps k s ca) of
            (MkRTMor _ _ _ rSL hSL rSR hSR rRel hRel rSv hSv rTot hTot, MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                case mkCompC k s ca rtrans pFst of
                    MkCompC tr1 lTr1 -> case mkS1C s ca tr1 pSnd of
                        MkS1C cTrans lTrans ->
                            let morFwd =
                                    MkRTMor
                                        setGF
                                        setX
                                        (\r1 r2 e12 (MkRTUnitFwdRel h) -> MkRTUnitFwdRel (satX r1 r2 e12 h))
                                        rSL
                                        (\r (MkRTUnitFwdRel h) -> case caApply ca rSL r of Reveal res Refl -> MkTriToRTEq MkAllOk MkAllOk (satPredIntro ca res (MkRTToTriEq (hSL r h))))
                                        rSR
                                        (\r (MkRTUnitFwdRel h) -> hSR r h)
                                        rRel
                                        (\rf rx ry (MkRTUnitFwdRel hf) (MkTriToRTEq _ _ (MkSatPred rx' erx (MkRTToTriEq hx))) hy -> MkRTUnitFwdRel (hRel rf rx ry hf (satX rx rx' erx hx) hy))
                                        rSv
                                        (\r1 r2 (MkRTUnitFwdRel h1) (MkRTUnitFwdRel h2) -> hSv r1 r2 h1 h2)
                                        rTot
                                        (\rx (MkTriToRTEq _ _ (MkSatPred rx' erx (MkRTToTriEq hx))) -> case hTot rx (satX rx rx' erx hx) of MkSomeRel hf -> MkSomeRel (MkRTUnitFwdRel hf))
                                morBwd =
                                    MkRTMor
                                        setX
                                        setGF
                                        (\r1 r2 e12 (MkRTUnitBwdRel h) -> MkRTUnitBwdRel (satX r1 r2 e12 h))
                                        rSL
                                        (\r (MkRTUnitBwdRel h) -> hSL r h)
                                        rSR
                                        (\r (MkRTUnitBwdRel h) -> case caApply ca rSR r of Reveal res Refl -> MkTriToRTEq MkAllOk MkAllOk (satPredIntro ca res (MkRTToTriEq (hSR r h))))
                                        rRel
                                        (\rf rx ry (MkRTUnitBwdRel hf) hx (MkTriToRTEq _ _ (MkSatPred ry' ery (MkRTToTriEq hy))) -> MkRTUnitBwdRel (hRel rf rx ry hf hx (satX ry ry' ery hy)))
                                        rSv
                                        (\r1 r2 (MkRTUnitBwdRel h1) (MkRTUnitBwdRel h2) -> case apply2 ca rSv r1 r2 of Reveal res Refl -> MkTriToRTEq MkAllOk MkAllOk (satPredIntro ca res (MkRTToTriEq (hSv r1 r2 h1 h2))))
                                        rTot
                                        (\rx hx -> case hTot rx hx of MkSomeRel hf -> MkSomeRel (MkRTUnitBwdRel hf))
                                eqL =
                                    rtMorEqFromLeft
                                        k
                                        s
                                        ca
                                        (compRT k s ca morFwd morBwd)
                                        (idRT k s ca setGF)
                                        cTrans
                                        ( \r (MkRTComp (MkRTUnitFwdRel h1) (MkRTUnitBwdRel h2)) ->
                                            case caApply ca cTrans r of
                                                Reveal _ Refl -> case caApply ca r k of
                                                    Reveal p1r Refl -> case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca r ki of
                                                            Reveal p2r Refl -> case caApply ca rtrans p1r of
                                                                Reveal t1 Refl -> case caApply ca t1 p2r of
                                                                    Reveal t2 Refl ->
                                                                        let eAll = useS1 ca pSnd r t1 (lTrans r) (useComp ca rtrans (lTr1 r) (lFst r)) (lSnd r)
                                                                         in MkTriToRTEq MkAllOk MkAllOk (MkSatPred t2 eAll (MkRTToTriEq (htrans p1r p2r h1 h2)))
                                        )
                                eqR =
                                    rtMorEqFromLeft
                                        k
                                        s
                                        ca
                                        (compRT k s ca morBwd morFwd)
                                        (idRT k s ca setX)
                                        cTrans
                                        ( \r (MkRTComp (MkRTUnitBwdRel h1) (MkRTUnitFwdRel h2)) ->
                                            case caApply ca cTrans r of
                                                Reveal res Refl -> case caApply ca r k of
                                                    Reveal p1r Refl -> case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca r ki of
                                                            Reveal p2r Refl -> case caApply ca rtrans p1r of
                                                                Reveal t1 Refl -> case caApply ca t1 p2r of
                                                                    Reveal t2 Refl ->
                                                                        let eAll = useS1 ca pSnd r t1 (lTrans r) (useComp ca rtrans (lTr1 r) (lFst r)) (lSnd r)
                                                                         in satX res t2 eAll (htrans p1r p2r h1 h2)
                                        )
                             in MkRTIso morFwd morBwd eqL eqR

-- | Naturality of the unit @eta : G . F => Id_{RT(A)}@: @f . eta_X <=> eta_Y . G(F(f))@.
rtEquivUnitNat ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMorEq
        a
        app
        x
        y
        (RTComp a app k s x x y (RTUnitFwdRel a x eqX) relF)
        (RTComp a app k s x y y (TriToRTRel a eqv x (AllOk x) y (AllOk y) (RTToTriRel a x y relF)) (RTUnitFwdRel a y eqY))
rtEquivUnitNat k s ca morF@(MkRTMor setX@(MkRTSet _ rsymX hsymX _ _) setY _ _ _ rSR hSR rRel hRel _ _ _ _) =
    case (rtEquivUnit k s ca setX, rtEquivUnit k s ca setY, mkPairOps k s ca) of
        (MkRTIso etaX _ _ _, MkRTIso etaY _ _ _, MkPairOps _ _ pFst lFst pSnd lSnd pp p1L p2L) ->
            let morGF = triMorToRTMor k s ca (rtMorToTriMor k s ca morF)
             in case (mkCompC k s ca rRel pSnd, mkCompC k s ca rSR pSnd, mkCompC k s ca rsymX pFst) of
                    (MkCompC relP2 lRelP2, MkCompC srP2 lSrP2, MkCompC symP1 lSymP1) ->
                        case mkS1C s ca relP2 symP1 of
                            MkS1C relP21 lRelP21 -> case mkS1C s ca relP21 srP2 of
                                MkS1C cF lCF -> case mkCompC k s ca pp cF of
                                    MkCompC ppF lPpF -> case mkS1C s ca ppF srP2 of
                                        MkS1C cNat lNat ->
                                            rtMorEqFromLeft
                                                k
                                                s
                                                ca
                                                (compRT k s ca etaX morF)
                                                (compRT k s ca morGF etaY)
                                                cNat
                                                ( \r (MkRTComp (MkRTUnitFwdRel hx) hf) ->
                                                    case caApply ca cNat r of
                                                        Reveal res Refl -> case caApply ca res k of
                                                            Reveal _ Refl -> case kiComb k s ca of
                                                                Reveal ki Refl -> case caApply ca res ki of
                                                                    Reveal p2Res Refl -> case caApply ca r k of
                                                                        Reveal rx Refl -> case caApply ca r ki of
                                                                            Reveal rf Refl -> case caApply ca rsymX rx of
                                                                                Reveal srx Refl -> case caApply ca rRel rf of
                                                                                    Reveal t1 Refl -> case caApply ca t1 srx of
                                                                                        Reveal t2 Refl -> case caApply ca rSR rf of
                                                                                            Reveal sy Refl -> case caApply ca t2 sy of
                                                                                                Reveal t3 Refl -> case caApply ca pp t3 of
                                                                                                    Reveal pt3 Refl -> case caApply ca pt3 sy of
                                                                                                        Reveal pr Refl ->
                                                                                                            let eCF = useS1 ca srP2 r t2 (lCF r) (useS1 ca symP1 r t1 (lRelP21 r) (useComp ca rRel (lRelP2 r) (lSnd r)) (useComp ca rsymX (lSymP1 r) (lFst r))) (useComp ca rSR (lSrP2 r) (lSnd r))
                                                                                                                eResPr = useS1 ca srP2 r pt3 (lNat r) (useComp ca pp (lPpF r) eCF) (useComp ca rSR (lSrP2 r) (lSnd r))
                                                                                                                e1 = caTrans ca (p1Eq k ca res pr eResPr) (p1L t3 sy)
                                                                                                                e2 = caTrans ca (p2Eq k s ca res pr eResPr) (p2L t3 sy)
                                                                                                                setY' = setY
                                                                                                             in case setY' of
                                                                                                                    MkRTSet satY _ _ _ _ ->
                                                                                                                        MkRTComp
                                                                                                                            (MkTriToRTRel MkAllOk MkAllOk (MkSatPred t3 e1 (MkRTToTriRel (hRel rf srx sy hf (hsymX rx hx) (hSR rf hf)))))
                                                                                                                            (MkRTUnitFwdRel (satY p2Res sy e2 (hSR rf hf)))
                                                )

-- | Forward counit relation @eps_Y : F(G(Y)) -> Y@ in @Set[P_A]@.
data RTCounitFwdRel (a :: Type) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) (p :: TriPair y y) (r :: a) where
    MkRTCounitFwdRel ::
        forall (a :: Type) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) {p :: TriPair y y} {r :: a}.
        PairOk y y okY (AllOk y) p ->
        eqY p r ->
        RTCounitFwdRel a y okY eqY p r

-- | Inverse counit relation @eps_Y^{-1} : Y -> F(G(Y))@ in @Set[P_A]@.
data RTCounitBwdRel (a :: Type) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) (p :: TriPair y y) (r :: a) where
    MkRTCounitBwdRel ::
        forall (a :: Type) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) {p :: TriPair y y} {r :: a}.
        PairOk y y (AllOk y) okY p ->
        eqY p r ->
        RTCounitBwdRel a y okY eqY p r

-- | Counit isomorphism @F(G(Y)) ~= Y@ in @Set[P_A]@.
rtEquivCounit ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (y :: Type)
        (okY :: y -> Type)
        (eqY :: TPred (RTPred a) (TriPair y y))
        (gf12 :: TPred (RTPred a) (TriTriple y y y))
        (gf23 :: TPred (RTPred a) (TriTriple y y y))
        (gfm :: TPred (RTPred a) (TriTriple y y y))
        (gf :: TPred (RTPred a) (TriPair y y))
        (fg12 :: TPred (RTPred a) (TriTriple y y y))
        (fg23 :: TPred (RTPred a) (TriTriple y y y))
        (fgm :: TPred (RTPred a) (TriTriple y y y))
        (fg :: TPred (RTPred a) (TriPair y y)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriObj (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) y okY eqY ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) y y y (AllOk y) okY (AllOk y) (RTCounitFwdRel a y okY eqY) (RTCounitBwdRel a y okY eqY) gf12 gf23 gfm gf ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) y y y okY (AllOk y) okY (RTCounitBwdRel a y okY eqY) (RTCounitFwdRel a y okY eqY) fg12 fg23 fgm fg ->
    TriIso
        (RTPred a)
        (PEntails a app eqv)
        (PMeetGraph a app k s eqv)
        (PReidxGraph a eqv)
        (PExistsGraph a eqv)
        y
        (AllOk y)
        (RTToTriEq a y (TriToRTEq a eqv y okY eqY))
        y
        okY
        eqY
        (RTCounitFwdRel a y okY eqY)
        (RTCounitBwdRel a y okY eqY)
        gf12
        gf23
        gfm
        gf
        fg12
        fg23
        fgm
        fg
rtEquivCounit k s ca objY spGF@(MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph) spFG@(MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph) =
    let tp = realizabilityTripos k s ca
        objFG = rtSetToTriObj k s ca (triObjToRTSet k s ca objY)
     in case idTriMor tp objY of
            MkTriMor _ _ slY srY extLY extRY svY totY ->
                case (slY MkPReidxGraph, srY MkPReidxGraph, extLY MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, extRY MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, svY MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, totY MkPReidxGraph MkPExistsGraph, toTrans objY MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph) of
                    (MkPEntails eSL hSL, MkPEntails eSR hSR, MkPEntails eEL hEL, MkPEntails eER hER, MkPEntails eSv hSv, MkPEntails eTot hTot, MkPEntails eTr hTr) ->
                        let morFwd =
                                MkTriMor
                                    { tmDom = objFG
                                    , tmCod = objY
                                    , tmStrictL = \MkPReidxGraph ->
                                        MkPEntails
                                            eSL
                                            ( \(MkPairOk _ ov) r (MkSatPred r' err' (MkRTCounitFwdRel (MkPairOk ou _) h)) ->
                                                case caApply ca eSL r of
                                                    Reveal res Refl -> case hSL (MkPairOk ou ov) r (MkSatPred r' err' h) of
                                                        MkSatPred u eu (MkPReidxPred MkDiagFstRel spX) ->
                                                            satPredIntro ca res (MkPReidxPred MkDiagFstRel (satPredIntro ca res (MkRTToTriEq (MkTriToRTEq ou ou (satPredSat ca res u eu spX)))))
                                            )
                                    , tmStrictR = \MkPReidxGraph ->
                                        MkPEntails
                                            eSR
                                            ( \(MkPairOk _ ov) r (MkSatPred r' err' (MkRTCounitFwdRel (MkPairOk ou _) h)) ->
                                                hSR (MkPairOk ou ov) r (MkSatPred r' err' h)
                                            )
                                    , tmExtL = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                        MkPEntails
                                            eEL
                                            ( \(MkTripleOk _ _ ov) r (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTToTriEq (MkTriToRTEq ou1 ou2 sp1))))) (MkSatPred _ ea2 (MkPReidxPred MkProj13Rel (MkSatPred a2' ea2' (MkRTCounitFwdRel _ h2)))))) ->
                                                case caApply ca eEL r of
                                                    Reveal res Refl -> case caApply ca r' k of
                                                        Reveal p1r' Refl -> case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r' ki of
                                                                Reveal p2r' Refl ->
                                                                    let mW =
                                                                            MkSatPred
                                                                                r'
                                                                                err'
                                                                                ( MkPMeetPred
                                                                                    (satPredIntro ca p1r' (MkPReidxPred MkProj12Rel (satPredSat ca p1r' a1' (caTrans ca ea1 ea1') sp1)))
                                                                                    (satPredIntro ca p2r' (MkPReidxPred MkProj13Rel (MkSatPred a2' (caTrans ca ea2 ea2') h2)))
                                                                                )
                                                                     in case hEL (MkTripleOk ou1 ou2 ov) r mW of
                                                                            MkSatPred _ eu (MkPReidxPred MkProj23Rel (MkSatPred z ez hOut)) ->
                                                                                satPredIntro ca res (MkPReidxPred MkProj23Rel (MkSatPred z (caTrans ca eu ez) (MkRTCounitFwdRel (MkPairOk ou2 MkAllOk) hOut)))
                                            )
                                    , tmExtR = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                        MkPEntails
                                            eER
                                            ( \(MkTripleOk _ ov1 ov2) r (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTCounitFwdRel (MkPairOk ou _) h1)))) (MkSatPred a2 ea2 (MkPReidxPred MkProj23Rel sp2)))) ->
                                                case caApply ca eER r of
                                                    Reveal res Refl -> case caApply ca r' k of
                                                        Reveal p1r' Refl -> case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r' ki of
                                                                Reveal p2r' Refl ->
                                                                    let mW =
                                                                            MkSatPred
                                                                                r'
                                                                                err'
                                                                                ( MkPMeetPred
                                                                                    (satPredIntro ca p1r' (MkPReidxPred MkProj12Rel (MkSatPred a1' (caTrans ca ea1 ea1') h1)))
                                                                                    (satPredIntro ca p2r' (MkPReidxPred MkProj23Rel (satPredSat ca p2r' a2 ea2 sp2)))
                                                                                )
                                                                     in case hER (MkTripleOk ou ov1 ov2) r mW of
                                                                            MkSatPred _ eu (MkPReidxPred MkProj13Rel (MkSatPred z ez hOut)) ->
                                                                                satPredIntro ca res (MkPReidxPred MkProj13Rel (MkSatPred z (caTrans ca eu ez) (MkRTCounitFwdRel (MkPairOk ou MkAllOk) hOut)))
                                            )
                                    , tmSingleVal = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                        MkPEntails
                                            eSv
                                            ( \(MkTripleOk _ ov1 ov2) r (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTCounitFwdRel (MkPairOk ou _) h1)))) (MkSatPred _ ea2 (MkPReidxPred MkProj13Rel (MkSatPred a2' ea2' (MkRTCounitFwdRel _ h2)))))) ->
                                                case caApply ca r' k of
                                                    Reveal p1r' Refl -> case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca r' ki of
                                                            Reveal p2r' Refl ->
                                                                let mW =
                                                                        MkSatPred
                                                                            r'
                                                                            err'
                                                                            ( MkPMeetPred
                                                                                (satPredIntro ca p1r' (MkPReidxPred MkProj12Rel (MkSatPred a1' (caTrans ca ea1 ea1') h1)))
                                                                                (satPredIntro ca p2r' (MkPReidxPred MkProj13Rel (MkSatPred a2' (caTrans ca ea2 ea2') h2)))
                                                                            )
                                                                 in hSv (MkTripleOk ou ov1 ov2) r mW
                                            )
                                    , tmTotal = \MkPReidxGraph MkPExistsGraph ->
                                        MkPEntails
                                            eTot
                                            ( \_ r (MkSatPred r' err' (MkPReidxPred MkDiagRel (MkSatPred rx erx (MkRTToTriEq (MkTriToRTEq ou _ sp))))) ->
                                                case caApply ca eTot r of
                                                    Reveal res Refl -> case hTot ou r (MkSatPred r' err' (MkPReidxPred MkDiagRel (satPredSat ca r' rx erx sp))) of
                                                        MkSatPred _ eu (MkPExistsPred (MkPairOk _ ov) MkFstRel (MkSatPred z ez hOut)) ->
                                                            satPredIntro ca res (MkPExistsPred (MkPairOk MkAllOk ov) MkFstRel (MkSatPred z (caTrans ca eu ez) (MkRTCounitFwdRel (MkPairOk ou MkAllOk) hOut)))
                                            )
                                    }
                            morBwd =
                                MkTriMor
                                    { tmDom = objY
                                    , tmCod = objFG
                                    , tmStrictL = \MkPReidxGraph ->
                                        MkPEntails
                                            eSL
                                            ( \(MkPairOk ou _) r (MkSatPred r' err' (MkRTCounitBwdRel (MkPairOk _ ov) h)) ->
                                                hSL (MkPairOk ou ov) r (MkSatPred r' err' h)
                                            )
                                    , tmStrictR = \MkPReidxGraph ->
                                        MkPEntails
                                            eSR
                                            ( \(MkPairOk ou _) r (MkSatPred r' err' (MkRTCounitBwdRel (MkPairOk _ ov) h)) ->
                                                case caApply ca eSR r of
                                                    Reveal res Refl -> case hSR (MkPairOk ou ov) r (MkSatPred r' err' h) of
                                                        MkSatPred u eu (MkPReidxPred MkDiagSndRel spY) ->
                                                            satPredIntro ca res (MkPReidxPred MkDiagSndRel (satPredIntro ca res (MkRTToTriEq (MkTriToRTEq ov ov (satPredSat ca res u eu spY)))))
                                            )
                                    , tmExtL = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                        MkPEntails
                                            eEL
                                            ( \(MkTripleOk ou1 ou2 _) r (MkSatPred r' err' (MkPMeetPred (MkSatPred a1 ea1 (MkPReidxPred MkProj12Rel sp1)) (MkSatPred _ ea2 (MkPReidxPred MkProj13Rel (MkSatPred a2' ea2' (MkRTCounitBwdRel (MkPairOk _ ov) h2)))))) ->
                                                case caApply ca eEL r of
                                                    Reveal res Refl -> case caApply ca r' k of
                                                        Reveal p1r' Refl -> case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r' ki of
                                                                Reveal p2r' Refl ->
                                                                    let mW =
                                                                            MkSatPred
                                                                                r'
                                                                                err'
                                                                                ( MkPMeetPred
                                                                                    (satPredIntro ca p1r' (MkPReidxPred MkProj12Rel (satPredSat ca p1r' a1 ea1 sp1)))
                                                                                    (satPredIntro ca p2r' (MkPReidxPred MkProj13Rel (MkSatPred a2' (caTrans ca ea2 ea2') h2)))
                                                                                )
                                                                     in case hEL (MkTripleOk ou1 ou2 ov) r mW of
                                                                            MkSatPred _ eu (MkPReidxPred MkProj23Rel (MkSatPred z ez hOut)) ->
                                                                                satPredIntro ca res (MkPReidxPred MkProj23Rel (MkSatPred z (caTrans ca eu ez) (MkRTCounitBwdRel (MkPairOk MkAllOk ov) hOut)))
                                            )
                                    , tmExtR = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                        MkPEntails
                                            eER
                                            ( \(MkTripleOk ou _ _) r (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTCounitBwdRel (MkPairOk _ ov1) h1)))) (MkSatPred _ ea2 (MkPReidxPred MkProj23Rel (MkSatPred a2' ea2' (MkRTToTriEq (MkTriToRTEq _ ov2 sp2))))))) ->
                                                case caApply ca eER r of
                                                    Reveal res Refl -> case caApply ca r' k of
                                                        Reveal p1r' Refl -> case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r' ki of
                                                                Reveal p2r' Refl ->
                                                                    let mW =
                                                                            MkSatPred
                                                                                r'
                                                                                err'
                                                                                ( MkPMeetPred
                                                                                    (satPredIntro ca p1r' (MkPReidxPred MkProj12Rel (MkSatPred a1' (caTrans ca ea1 ea1') h1)))
                                                                                    (satPredIntro ca p2r' (MkPReidxPred MkProj23Rel (satPredSat ca p2r' a2' (caTrans ca ea2 ea2') sp2)))
                                                                                )
                                                                     in case hER (MkTripleOk ou ov1 ov2) r mW of
                                                                            MkSatPred _ eu (MkPReidxPred MkProj13Rel (MkSatPred z ez hOut)) ->
                                                                                satPredIntro ca res (MkPReidxPred MkProj13Rel (MkSatPred z (caTrans ca eu ez) (MkRTCounitBwdRel (MkPairOk MkAllOk ov2) hOut)))
                                            )
                                    , tmSingleVal = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                                        MkPEntails
                                            eSv
                                            ( \(MkTripleOk ou _ _) r (MkSatPred r' err' (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTCounitBwdRel (MkPairOk _ ov1) h1)))) (MkSatPred _ ea2 (MkPReidxPred MkProj13Rel (MkSatPred a2' ea2' (MkRTCounitBwdRel (MkPairOk _ ov2) h2)))))) ->
                                                case caApply ca eSv r of
                                                    Reveal res Refl -> case caApply ca r' k of
                                                        Reveal p1r' Refl -> case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r' ki of
                                                                Reveal p2r' Refl ->
                                                                    let mW =
                                                                            MkSatPred
                                                                                r'
                                                                                err'
                                                                                ( MkPMeetPred
                                                                                    (satPredIntro ca p1r' (MkPReidxPred MkProj12Rel (MkSatPred a1' (caTrans ca ea1 ea1') h1)))
                                                                                    (satPredIntro ca p2r' (MkPReidxPred MkProj13Rel (MkSatPred a2' (caTrans ca ea2 ea2') h2)))
                                                                                )
                                                                     in case hSv (MkTripleOk ou ov1 ov2) r mW of
                                                                            MkSatPred u eu (MkPReidxPred MkProj23Rel spOut) ->
                                                                                satPredIntro ca res (MkPReidxPred MkProj23Rel (satPredIntro ca res (MkRTToTriEq (MkTriToRTEq ov1 ov2 (satPredSat ca res u eu spOut)))))
                                            )
                                    , tmTotal = \MkPReidxGraph MkPExistsGraph ->
                                        MkPEntails
                                            eTot
                                            ( \ou r sp ->
                                                case caApply ca eTot r of
                                                    Reveal res Refl -> case hTot ou r sp of
                                                        MkSatPred _ eu (MkPExistsPred (MkPairOk _ ov) MkFstRel (MkSatPred z ez hOut)) ->
                                                            satPredIntro ca res (MkPExistsPred (MkPairOk ou MkAllOk) MkFstRel (MkSatPred z (caTrans ca eu ez) (MkRTCounitBwdRel (MkPairOk MkAllOk ov) hOut)))
                                            )
                                    }
                            eqL =
                                triMorEqFromLeft
                                    tp
                                    (compTriMor tp morBwd morFwd spGF)
                                    (idTriMor tp objFG)
                                    ( MkPEntails
                                        eTr
                                        ( \(MkPairOk _ _) r (MkSatPred _ err' (MkPExistsPred (MkTripleOk _ ov _) MkProj13Rel (MkSatPred r1 er1 (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTCounitFwdRel (MkPairOk ou1 _) h1)))) (MkSatPred _ ea2 (MkPReidxPred MkProj23Rel (MkSatPred a2' ea2' (MkRTCounitBwdRel (MkPairOk _ ou2) h2)))))))) ->
                                            case caApply ca eTr r of
                                                Reveal res Refl -> case caApply ca r1 k of
                                                    Reveal p1r1 Refl -> case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca r1 ki of
                                                            Reveal p2r1 Refl ->
                                                                let mW =
                                                                        MkSatPred
                                                                            r1
                                                                            (caTrans ca err' er1)
                                                                            ( MkPMeetPred
                                                                                (satPredIntro ca p1r1 (MkPReidxPred MkProj12Rel (MkSatPred a1' (caTrans ca ea1 ea1') h1)))
                                                                                (satPredIntro ca p2r1 (MkPReidxPred MkProj23Rel (MkSatPred a2' (caTrans ca ea2 ea2') h2)))
                                                                            )
                                                                 in case hTr (MkTripleOk ou1 ov ou2) r mW of
                                                                        MkSatPred u eu (MkPReidxPred MkProj13Rel spOut) ->
                                                                            satPredIntro ca res (MkRTToTriEq (MkTriToRTEq ou1 ou2 (satPredSat ca res u eu spOut)))
                                        )
                                    )
                            eqR =
                                triMorEqFromLeft
                                    tp
                                    (compTriMor tp morFwd morBwd spFG)
                                    (idTriMor tp objY)
                                    ( MkPEntails
                                        eTr
                                        ( \(MkPairOk ou1 ou2) r (MkSatPred _ err' (MkPExistsPred (MkTripleOk _ _ _) MkProj13Rel (MkSatPred r1 er1 (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTCounitBwdRel (MkPairOk _ ov) h1)))) (MkSatPred _ ea2 (MkPReidxPred MkProj23Rel (MkSatPred a2' ea2' (MkRTCounitFwdRel _ h2)))))))) ->
                                            case caApply ca r1 k of
                                                Reveal p1r1 Refl -> case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r1 ki of
                                                        Reveal p2r1 Refl ->
                                                            let mW =
                                                                    MkSatPred
                                                                        r1
                                                                        (caTrans ca err' er1)
                                                                        ( MkPMeetPred
                                                                            (satPredIntro ca p1r1 (MkPReidxPred MkProj12Rel (MkSatPred a1' (caTrans ca ea1 ea1') h1)))
                                                                            (satPredIntro ca p2r1 (MkPReidxPred MkProj23Rel (MkSatPred a2' (caTrans ca ea2 ea2') h2)))
                                                                        )
                                                             in case hTr (MkTripleOk ou1 ov ou2) r mW of
                                                                    MkSatPred u eu (MkPReidxPred MkProj13Rel spOut) ->
                                                                        case caApply ca eTr r of
                                                                            Reveal res Refl -> satPredSat ca res u eu spOut
                                        )
                                    )
                         in MkTriIso morFwd morBwd spGF spFG eqL eqR

-- | Naturality of the counit @eps : F . G => Id_{Set[P_A]}@: @f . eps_X <=> eps_Y . F(G(f))@.
rtEquivCounitNat ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (okX :: x -> Type)
        (eqX :: TPred (RTPred a) (TriPair x x))
        (y :: Type)
        (okY :: y -> Type)
        (eqY :: TPred (RTPred a) (TriPair y y))
        (relF :: TPred (RTPred a) (TriPair x y))
        (gfX12 :: TPred (RTPred a) (TriTriple x x x))
        (gfX23 :: TPred (RTPred a) (TriTriple x x x))
        (gfXm :: TPred (RTPred a) (TriTriple x x x))
        (gfX :: TPred (RTPred a) (TriPair x x))
        (fgX12 :: TPred (RTPred a) (TriTriple x x x))
        (fgX23 :: TPred (RTPred a) (TriTriple x x x))
        (fgXm :: TPred (RTPred a) (TriTriple x x x))
        (fgX :: TPred (RTPred a) (TriPair x x))
        (gfY12 :: TPred (RTPred a) (TriTriple y y y))
        (gfY23 :: TPred (RTPred a) (TriTriple y y y))
        (gfYm :: TPred (RTPred a) (TriTriple y y y))
        (gfY :: TPred (RTPred a) (TriPair y y))
        (fgY12 :: TPred (RTPred a) (TriTriple y y y))
        (fgY23 :: TPred (RTPred a) (TriTriple y y y))
        (fgYm :: TPred (RTPred a) (TriTriple y y y))
        (fgY :: TPred (RTPred a) (TriPair y y))
        (l12 :: TPred (RTPred a) (TriTriple x x y))
        (l23 :: TPred (RTPred a) (TriTriple x x y))
        (lm :: TPred (RTPred a) (TriTriple x x y))
        (lhs :: TPred (RTPred a) (TriPair x y))
        (r12 :: TPred (RTPred a) (TriTriple x y y))
        (r23 :: TPred (RTPred a) (TriTriple x y y))
        (rm :: TPred (RTPred a) (TriTriple x y y))
        (rhs :: TPred (RTPred a) (TriPair x y)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMor (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x okX eqX y okY eqY relF ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x x x (AllOk x) okX (AllOk x) (RTCounitFwdRel a x okX eqX) (RTCounitBwdRel a x okX eqX) gfX12 gfX23 gfXm gfX ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x x x okX (AllOk x) okX (RTCounitBwdRel a x okX eqX) (RTCounitFwdRel a x okX eqX) fgX12 fgX23 fgXm fgX ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) y y y (AllOk y) okY (AllOk y) (RTCounitFwdRel a y okY eqY) (RTCounitBwdRel a y okY eqY) gfY12 gfY23 gfYm gfY ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) y y y okY (AllOk y) okY (RTCounitBwdRel a y okY eqY) (RTCounitFwdRel a y okY eqY) fgY12 fgY23 fgYm fgY ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x x y (AllOk x) okX okY (RTCounitFwdRel a x okX eqX) relF l12 l23 lm lhs ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x y y (AllOk x) (AllOk y) okY (RTToTriRel a x y (TriToRTRel a eqv x okX y okY relF)) (RTCounitFwdRel a y okY eqY) r12 r23 rm rhs ->
    TriMorEq (RTPred a) (PEntails a app eqv) x (AllOk x) y okY lhs rhs
rtEquivCounitNat k s ca morF spGFX spFGX spGFY spFGY spL@(MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph) spR@(MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph) =
    let tp = realizabilityTripos k s ca
        epsX = tiFwd (rtEquivCounit k s ca (tmDom morF) spGFX spFGX)
        epsY = tiFwd (rtEquivCounit k s ca (tmCod morF) spGFY spFGY)
        fgF = rtMorToTriMor k s ca (triMorToRTMor k s ca morF)
     in case (tmExtL morF MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph, tmStrictR morF MkPReidxGraph, toSym (tmDom morF) MkPReidxGraph, mkPairOps k s ca) of
            (MkPEntails eEL hEL, MkPEntails eSR hSR, MkPEntails eSym hSym, MkPairOps _ _ pFst lFst pSnd lSnd pp p1L p2L) ->
                case (mkCompC k s ca eSym pFst, mkCompC k s ca eSR pSnd) of
                    (MkCompC symP1 lSymP1, MkCompC srP2 lSrP2) ->
                        case mkCompC k s ca pp symP1 of
                            MkCompC pp1 lPp1 -> case mkS1C s ca pp1 pSnd of
                                MkS1C pSym2 lPSym2 -> case mkCompC k s ca eEL pSym2 of
                                    MkCompC step2 lStep2 -> case mkCompC k s ca pp step2 of
                                        MkCompC pp2 lPp2 -> case mkS1C s ca pp2 srP2 of
                                            MkS1C cNat lNat ->
                                                triMorEqFromLeft tp (compTriMor tp morF epsX spL) (compTriMor tp epsY fgF spR) $
                                                    MkPEntails
                                                        cNat
                                                        ( \(MkPairOk _ ow) r (MkSatPred _ err' (MkPExistsPred (MkTripleOk _ ou2 _) MkProj13Rel (MkSatPred r1 er1 (MkPMeetPred (MkSatPred _ ea1 (MkPReidxPred MkProj12Rel (MkSatPred a1' ea1' (MkRTCounitFwdRel (MkPairOk ou1 _) hX)))) (MkSatPred a2 ea2 (MkPReidxPred MkProj23Rel spF)))))) ->
                                                            case caApply ca cNat r of
                                                                Reveal _ Refl -> case caApply ca r1 k of
                                                                    Reveal p1r1 Refl -> case kiComb k s ca of
                                                                        Reveal ki Refl -> case caApply ca r1 ki of
                                                                            Reveal p2r1 Refl -> case caApply ca eSym p1r1 of
                                                                                Reveal sym1 Refl -> case caApply ca pp sym1 of
                                                                                    Reveal ps1 Refl -> case caApply ca ps1 p2r1 of
                                                                                        Reveal ps Refl -> case caApply ca ps k of
                                                                                            Reveal psL Refl -> case caApply ca ps ki of
                                                                                                Reveal psR Refl -> case caApply ca eEL ps of
                                                                                                    Reveal f1v Refl -> case caApply ca eSR p2r1 of
                                                                                                        Reveal yv Refl -> case caApply ca pp f1v of
                                                                                                            Reveal pf1 Refl -> case caApply ca pf1 yv of
                                                                                                                Reveal outP Refl -> case caApply ca outP k of
                                                                                                                    Reveal outL Refl -> case caApply ca outP ki of
                                                                                                                        Reveal outR Refl ->
                                                                                                                            case hSym (MkPairOk ou1 ou2) p1r1 (MkSatPred a1' (caTrans ca ea1 ea1') hX) of
                                                                                                                                MkSatPred uSym euSym (MkPReidxPred MkSwapRel spSym) ->
                                                                                                                                    let mEL =
                                                                                                                                            satPredIntro
                                                                                                                                                ca
                                                                                                                                                ps
                                                                                                                                                ( MkPMeetPred
                                                                                                                                                    (satPredSat ca psL uSym (caTrans ca (p1L sym1 p2r1) euSym) (satPredIntro ca uSym (MkPReidxPred MkProj12Rel spSym)))
                                                                                                                                                    (satPredSat ca psR p2r1 (p2L sym1 p2r1) (satPredIntro ca p2r1 (MkPReidxPred MkProj13Rel (satPredSat ca p2r1 a2 ea2 spF))))
                                                                                                                                                )
                                                                                                                                     in case (hEL (MkTripleOk ou2 ou1 ow) ps mEL, hSR (MkPairOk ou2 ow) p2r1 (satPredSat ca p2r1 a2 ea2 spF)) of
                                                                                                                                            (MkSatPred uF1 euF1 (MkPReidxPred MkProj23Rel spF1), MkSatPred _ euY (MkPReidxPred MkDiagSndRel (MkSatPred zY ezY hY))) ->
                                                                                                                                                let eSymP = useComp ca eSym (lSymP1 r1) (lFst r1)
                                                                                                                                                    ePS = useS1 ca pSnd r1 ps1 (lPSym2 r1) (useComp ca pp (lPp1 r1) eSymP) (lSnd r1)
                                                                                                                                                    eSt2 = useComp ca eEL (lStep2 r1) ePS
                                                                                                                                                    eSr = useComp ca eSR (lSrP2 r1) (lSnd r1)
                                                                                                                                                    eOut = caTrans ca (caAppR ca cNat (caTrans ca err' er1)) (useS1 ca srP2 r1 pf1 (lNat r1) (useComp ca pp (lPp2 r1) eSt2) eSr)
                                                                                                                                                    spF1' = satPredSat ca outL uF1 (caTrans ca (p1L f1v yv) euF1) spF1
                                                                                                                                                 in MkSatPred
                                                                                                                                                        outP
                                                                                                                                                        eOut
                                                                                                                                                        ( MkPExistsPred
                                                                                                                                                            (MkTripleOk MkAllOk MkAllOk ow)
                                                                                                                                                            MkProj13Rel
                                                                                                                                                            ( satPredIntro
                                                                                                                                                                ca
                                                                                                                                                                outP
                                                                                                                                                                ( MkPMeetPred
                                                                                                                                                                    (satPredIntro ca outL (MkPReidxPred MkProj12Rel (satPredIntro ca outL (MkRTToTriRel (MkTriToRTRel ou1 ow spF1')))))
                                                                                                                                                                    (satPredIntro ca outR (MkPReidxPred MkProj23Rel (MkSatPred zY (caTrans ca (p2L f1v yv) (caTrans ca euY ezY)) (MkRTCounitFwdRel (MkPairOk ow MkAllOk) hY))))
                                                                                                                                                                )
                                                                                                                                                            )
                                                                                                                                                        )
                                                        )
