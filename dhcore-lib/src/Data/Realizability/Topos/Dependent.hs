{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | The realizability topos @RT(A)@ over any total combinatory algebra @A@.

Re-exports the category structure, finite limits, and monomorphism theory from
"Data.Realizability.Topos.Limits.Dependent", and constructs:

  * The subobject classifier @Omega@ ('OmegaEq', 'rtOmegaObj', 'TopPred',
    'RTTrueRel', 'rtTrueMor', 'ImgPred', 'RTChiRel', 'rtChiMor',
    'rtChiSquare', 'RTChiLiftRel', 'rtChiPullback', 'rtChiBeta',
    'rtChiLiftUnique', 'RTTestEq', 'rtChiUnique').
  * Exponentials @Y^X@ and power objects @P(X) = Omega^X@ ('RTExpFun',
    'RTExpEq', 'rtExpObj', 'RTEvalRel', 'rtEvalMor', 'SliceRel',
    'RTCurryRel', 'rtCurryMor', 'rtExpBeta', 'rtExpEta', 'rtPowerObj').
  * The local elementary topos record ('IsRealizabilityTopos',
    'realizabilityTopos').

See Note [Tracked partial setoids and RT(A)] in
"Data.Realizability.Topos.Limits.Dependent" and
Note [Local topos record vs dependent-math ElementaryTopos].
-}
module Data.Realizability.Topos.Dependent (
    module Data.Realizability.Topos.Limits.Dependent,

    -- * Subobject classifier
    OmegaEq (..),
    TopPred (..),
    RTTrueRel (..),
    ImgPred (..),
    RTChiRel (..),
    RTChiLiftRel (..),
    RTTestEq (..),
    omegaRefl,
    rtOmegaObj,
    rtTrueMor,
    rtChiMor,
    rtChiSquare,
    rtChiPullback,
    rtChiBeta,
    rtChiLiftUnique,
    rtTestObj,
    rtTestInclMor,
    rtTestSquare,
    rtChiUnique,

    -- * Exponentials and power objects
    RTExpFun (..),
    RTExpEq (..),
    RTEvalRel (..),
    SliceRel (..),
    RTCurryRel (..),
    rtExpFunSat,
    rtExpEqRefl,
    rtExpObj,
    rtEvalMor,
    rtCurryMor,
    rtExpBeta,
    rtExpEta,
    rtPowerObj,

    -- * Elementary topos record
    IsRealizabilityTopos (..),
    realizabilityTopos,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (apply2, bOpComb, bOpCombLaw)
import Data.Realizability.Topos.Limits.Dependent
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Local topos record vs dependent-math ElementaryTopos]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The @ElementaryTopos@ record in @dependent-math@'s
@Data.Category.Topos.Dependent@ is indexed by @GenCat@, which uses open type
families (@IdMor@, @CompMor@, @MorEq@) and class constraints in constructors.
Under the fork's totality checker, datatypes that store an @Inspect@ of an
open type family or wrap @MorEq@ in @EqMor@ are flagged non-positive until
positivity modulo open type-family instances is implemented.

Therefore this module defines a local, strictly positive record
'IsRealizabilityTopos' over the relation-indexed realizability category
('RTSet', 'RTMor', 'RTMorEq'), witnessing all finite limits, the subobject
classifier @Omega@ with pullback and uniqueness laws, and all exponentials
@Y^X@ (and hence power objects @Omega^X@). When @dependent-math@ adopts a
positivity-aware category interface, 'realizabilityTopos' can instantiate it.
-}

-- ---------------------------------------------------------------------------
-- 1. Subobject classifier Omega
-- ---------------------------------------------------------------------------

-- | Partial equivalence relation on the subobject classifier @Omega@ (carrier 'RTPred').
type OmegaEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    RTPred a ->
    RTPred a ->
    a ->
    Type
data OmegaEq a app eqv k s p q r where
    MkOmegaEq ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (p :: RTPred a) (q :: RTPred a) (r :: a).
        (foreach (u :: a) -> SatPred a eqv p u -> SatPred a eqv q (app (P1 app k r) u)) ->
        (foreach (u :: a) -> SatPred a eqv q u -> SatPred a eqv p (app (P2 app k s r) u)) ->
        OmegaEq a app eqv k s p q r

-- | Saturation of 'OmegaEq'.
omegaEqSat ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (p :: RTPred a) (q :: RTPred a).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r1 :: a) (r2 :: a) ->
    eqv r1 r2 ->
    OmegaEq a app eqv k s p q r2 ->
    OmegaEq a app eqv k s p q r1
omegaEqSat k s ca r1 r2 e12 (MkOmegaEq fwd bwd) =
    MkOmegaEq
        ( \u pu -> case caApply ca r1 k of
            Reveal r11 Refl -> case caApply ca r2 k of
                Reveal r21 Refl -> case caApply ca r11 u of
                    Reveal a1 Refl -> case caApply ca r21 u of
                        Reveal a2 Refl ->
                            satPredSat ca a1 a2 (caAppL ca u (p1Eq k ca r1 r2 e12)) (fwd u pu)
        )
        ( \u qu -> case kiComb k s ca of
            Reveal ki Refl -> case caApply ca r1 ki of
                Reveal r12 Refl -> case caApply ca r2 ki of
                    Reveal r22 Refl -> case caApply ca r12 u of
                        Reveal a1 Refl -> case caApply ca r22 u of
                            Reveal a2 Refl ->
                                satPredSat ca a1 a2 (caAppL ca u (p2Eq k s ca r1 r2 e12)) (bwd u qu)
        )

-- | Reflexivity witness for 'OmegaEq' realized by @pair I I@.
omegaRefl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (p :: RTPred a).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (ic :: a) (pp :: a) ->
    (foreach (x :: a) -> eqv (app ic x) x) ->
    (foreach (x :: a) (y :: a) -> eqv (P1 app k (app (app pp x) y)) x) ->
    (foreach (x :: a) (y :: a) -> eqv (P2 app k s (app (app pp x) y)) y) ->
    OmegaEq a app eqv k s p p (app (app pp ic) ic)
omegaRefl k s ca ic pp lawI p1L p2L =
    MkOmegaEq
        ( \u pu -> case apply2 ca pp ic ic of
            Reveal pii Refl -> case caApply ca pii k of
                Reveal p1i Refl -> case caApply ca p1i u of
                    Reveal res Refl ->
                        satPredSat ca res u (caTrans ca (caAppL ca u (p1L ic ic)) (lawI u)) pu
        )
        ( \u pu -> case kiComb k s ca of
            Reveal ki Refl -> case apply2 ca pp ic ic of
                Reveal pii Refl -> case caApply ca pii ki of
                    Reveal p2i Refl -> case caApply ca p2i u of
                        Reveal res Refl ->
                            satPredSat ca res u (caTrans ca (caAppL ca u (p2L ic ic)) (lawI u)) pu
        )

-- | Subobject classifier object @Omega@ in @RT(A)@.
rtOmegaObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv (RTPred a) (OmegaEq a app eqv k s)
rtOmegaObj k s ca =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            case mkFork1C k s ca po pSnd pFst of
                MkFork1C rsym lSym1 lSym2 -> case bOpComb k s ca of
                    Reveal bo Refl -> case mkArg21C k ca of
                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                            MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                    MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                        MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                            MkB2C bs2 lBs2 -> case mkB2C k s ca bo bf2 of
                                                MkB2C boF2 lBoF2 -> case mkS2C k s ca boF2 bf1 of
                                                    MkS2C cFwd lFwd -> case mkB2C k s ca bo bs1 of
                                                        MkB2C boS1 lBoS1 -> case mkS2C k s ca boS1 bs2 of
                                                            MkS2C cBwd lBwd -> case mkFork2C k s ca po cFwd cBwd of
                                                                MkFork2C rtr lTr1 lTr2 ->
                                                                    MkRTSet
                                                                        (\r1 r2 e12 eq -> omegaEqSat k s ca r1 r2 e12 eq)
                                                                        rsym
                                                                        ( \r (MkOmegaEq fwd bwd) ->
                                                                            MkOmegaEq
                                                                                ( \u qu -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r ki of
                                                                                        Reveal r2 Refl -> case caApply ca r2 u of
                                                                                            Reveal a2 Refl -> case caApply ca rsym r of
                                                                                                Reveal sr Refl -> case caApply ca sr k of
                                                                                                    Reveal sr1 Refl -> case caApply ca sr1 u of
                                                                                                        Reveal a1 Refl ->
                                                                                                            satPredSat ca a1 a2 (caAppL ca u (caTrans ca (lSym1 r) (lSnd r))) (bwd u qu)
                                                                                )
                                                                                ( \u pu -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                        Reveal r1 Refl -> case caApply ca r1 u of
                                                                                            Reveal a2 Refl -> case caApply ca rsym r of
                                                                                                Reveal sr Refl -> case caApply ca sr ki of
                                                                                                    Reveal sr2 Refl -> case caApply ca sr2 u of
                                                                                                        Reveal a1 Refl ->
                                                                                                            satPredSat ca a1 a2 (caAppL ca u (caTrans ca (lSym2 r) (lFst r))) (fwd u pu)
                                                                                )
                                                                        )
                                                                        rtr
                                                                        ( \r1 r2 (MkOmegaEq f1 b1h) (MkOmegaEq f2 b2h) ->
                                                                            MkOmegaEq
                                                                                ( \u pu -> case caApply ca r1 k of
                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                        Reveal r21 Refl -> case caApply ca r11 u of
                                                                                            Reveal qv Refl -> case caApply ca r21 qv of
                                                                                                Reveal tv Refl -> case apply2 ca rtr r1 r2 of
                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                        Reveal cr1 Refl -> case caApply ca cr1 u of
                                                                                                            Reveal av Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                    Reveal b2v Refl -> case caApply ca bo r21 of
                                                                                                                        Reveal bor21 Refl ->
                                                                                                                            let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                eFwd = useS2 ca bf1 r1 r2 bor21 (lFwd r1 r2) (useB2 ca bo (lBoF2 r1 r2) eF2) eF1
                                                                                                                                eCr1 = caTrans ca (lTr1 r1 r2) eFwd
                                                                                                                                eAll = caTrans ca (caAppL ca u eCr1) (bOpCombLaw k s ca r21 r11 u)
                                                                                                                             in satPredSat ca av tv eAll (f2 qv (f1 u pu))
                                                                                )
                                                                                ( \u tu -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r1 ki of
                                                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                            Reveal r22 Refl -> case caApply ca r22 u of
                                                                                                Reveal qv Refl -> case caApply ca r12 qv of
                                                                                                    Reveal pv Refl -> case apply2 ca rtr r1 r2 of
                                                                                                        Reveal cr Refl -> case caApply ca cr ki of
                                                                                                            Reveal cr2 Refl -> case caApply ca cr2 u of
                                                                                                                Reveal av Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                    Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                        Reveal b2v Refl -> case caApply ca bo r12 of
                                                                                                                            Reveal bor12 Refl ->
                                                                                                                                let eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                    eS2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                    eBwd = useS2 ca bs2 r1 r2 bor12 (lBwd r1 r2) (useB2 ca bo (lBoS1 r1 r2) eS1) eS2
                                                                                                                                    eCr2 = caTrans ca (lTr2 r1 r2) eBwd
                                                                                                                                    eAll = caTrans ca (caAppL ca u eCr2) (bOpCombLaw k s ca r12 r22 u)
                                                                                                                                 in satPredSat ca av pv eAll (b1h qv (b2h u tu))
                                                                                )
                                                                        )

-- | Truth predicate (inhabited by every realizer).
data TopPred (a :: Type) (r :: a) where
    MkTopPred :: forall (a :: Type) {r :: a}. TopPred a r

-- | Truth morphism relation @true : 1 -> Omega@.
type RTTrueRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    RTUnit ->
    RTPred a ->
    a ->
    Type
data RTTrueRel a app eqv k s u p r where
    MkRTTrueRel ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) {u :: RTUnit} {p :: RTPred a} {r :: a}.
        OmegaEq a app eqv k s (TopPred a) p r ->
        RTTrueRel a app eqv k s u p r

-- | Truth morphism @true : 1 -> Omega@.
rtTrueMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv RTUnit (RTTermEq a) (RTPred a) (OmegaEq a app eqv k s) (RTTrueRel a app eqv k s)
rtTrueMor k s ca =
    case mkPairOps k s ca of
        MkPairOps ic lawI _ _ _ _ pp p1L p2L ->
            case rtOmegaObj k s ca of
                omObj@(MkRTSet satOm rsymOm hsymOm rtrOm htrOm) ->
                    case rtExR k s ca omObj of
                        MkRTExR exROm hExROm -> case apply2 ca pp ic ic of
                            Reveal pii Refl -> case mkConstC k ca pii of
                                MkConstC rTot lTot -> case mkArg31C k s ca of
                                    MkArg31C a1 l1 -> case mkArg33C k s ca of
                                        MkArg33C a3 l3 -> case mkB3C k s ca rtrOm a1 of
                                            MkB3C trA lTrA -> case mkS3C k s ca trA a3 of
                                                MkS3C rRel lRel -> case mkArg21C k ca of
                                                    MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                        MkArg22C b2 lb2 -> case mkB2C k s ca rsymOm b1 of
                                                            MkB2C sy1 lSy1 -> case mkB2C k s ca rtrOm sy1 of
                                                                MkB2C tr1 lTr1 -> case mkS2C k s ca tr1 b2 of
                                                                    MkS2C rSv lSv ->
                                                                        MkRTMor
                                                                            (rtTermObj k s ca)
                                                                            omObj
                                                                            (\r1 r2 e12 (MkRTTrueRel eq) -> MkRTTrueRel (satOm r1 r2 e12 eq))
                                                                            ic
                                                                            (\_ _ -> MkRTTermEq)
                                                                            exROm
                                                                            (\r (MkRTTrueRel eq) -> hExROm r eq)
                                                                            rRel
                                                                            ( \rf rx ry (MkRTTrueRel eq0) _ eq12 ->
                                                                                case caApply ca rtrOm rf of
                                                                                    Reveal trf Refl -> case caApply ca trf ry of
                                                                                        Reveal res Refl -> case apply2 ca rRel rf rx of
                                                                                            Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                Reveal cr Refl ->
                                                                                                    let eAll = useS3 ca a3 rf rx ry trf (lRel rf rx ry) (useB3 ca rtrOm (lTrA rf rx ry) (l1 rf rx ry)) (l3 rf rx ry)
                                                                                                     in MkRTTrueRel (satOm cr res eAll (htrOm rf ry eq0 eq12))
                                                                            )
                                                                            rSv
                                                                            ( \r1 r2 (MkRTTrueRel eq1) (MkRTTrueRel eq2) ->
                                                                                case caApply ca rsymOm r1 of
                                                                                    Reveal sr1 Refl -> case caApply ca rtrOm sr1 of
                                                                                        Reveal tsr1 Refl -> case caApply ca tsr1 r2 of
                                                                                            Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                Reveal cr Refl ->
                                                                                                    let eAll = useS2 ca b2 r1 r2 tsr1 (lSv r1 r2) (useB2 ca rtrOm (lTr1 r1 r2) (useB2 ca rsymOm (lSy1 r1 r2) (lb1 r1 r2))) (lb2 r1 r2)
                                                                                                     in satOm cr res eAll (htrOm sr1 r2 (hsymOm r1 eq1) eq2)
                                                                            )
                                                                            rTot
                                                                            ( \rx _ -> case caApply ca rTot rx of
                                                                                Reveal cr Refl ->
                                                                                    MkSomeRel (MkRTTrueRel (satOm cr pii (lTot rx) (omegaRefl k s ca ic pp lawI p1L p2L)))
                                                                            )

-- | Image predicate of a morphism @m : S -> X@ at @v :: x@.
data ImgPred (a :: Type) (sTy :: Type) (x :: Type) (relM :: sTy -> x -> a -> Type) (v :: x) (r :: a) where
    MkImgPred ::
        forall (a :: Type) (sTy :: Type) (x :: Type) (relM :: sTy -> x -> a -> Type) {v :: x} {u :: sTy} {r :: a}.
        relM u v r ->
        ImgPred a sTy x relM v r

-- | Characteristic morphism relation @chi_m : X -> Omega@.
type RTChiRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (sTy :: Type) ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    (sTy -> x -> a -> Type) ->
    x ->
    RTPred a ->
    a ->
    Type
data RTChiRel a app eqv k s sTy x eqX relM v p r where
    MkRTChiRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (sTy :: Type)
            (x :: Type)
            (eqX :: x -> x -> a -> Type)
            (relM :: sTy -> x -> a -> Type)
            {v :: x}
            {p :: RTPred a}
            {r :: a}.
        eqX v v (P1 app k r) ->
        OmegaEq a app eqv k s (ImgPred a sTy x relM v) p (P2 app k s r) ->
        RTChiRel a app eqv k s sTy x eqX relM v p r

-- | Characteristic morphism @chi_m : X -> Omega@ of any morphism @m : S -> X@.
rtChiMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (relM :: sTy -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTMor a app eqv x eqX (RTPred a) (OmegaEq a app eqv k s) (RTChiRel a app eqv k s sTy x eqX relM)
rtChiMor k s ca (MkRTMor _ setX@(MkRTSet satX rsymX hsymX _ _) _ rSLM hSLM _ _ rRelM hRelM _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI pFst lFst pSnd lSnd pp p1L p2L) ->
            case rtOmegaObj k s ca of
                omObj@(MkRTSet satOm rsymOm hsymOm rtrOm htrOm) ->
                    case rtExR k s ca setX of
                        MkRTExR exRX hExRX -> case rtExR k s ca omObj of
                            MkRTExR exROm hExROm -> case mkCompC k s ca exROm pSnd of
                                MkCompC rStrictR lStrictR ->
                                    -- Build imgEqComb rx : OmegaEq (ImgPred v2) (ImgPred v1) from rx : eqX v1 v2
                                    case mkS1C s ca rRelM rSLM of
                                        MkS1C f0 lF0 -> case mkFlipC k s ca f0 of
                                            MkFlipC cf0 lCf0 -> case mkCompC k s ca cf0 rsymX of
                                                MkCompC cfSym lCfSym -> case mkFork1C k s ca po cfSym cf0 of
                                                    MkFork1C imgEqC lImg1 lImg2 ->
                                                        case mkArg31C k s ca of
                                                            MkArg31C a1 l1 -> case mkArg32C k ca of
                                                                MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                                    MkArg33C a3 l3 -> case mkB3C k s ca pSnd a1 of
                                                                        MkB3C ps1 lPs1 -> case mkB3C k s ca exRX a2 of
                                                                            MkB3C leftC lLeftC -> case mkB3C k s ca imgEqC a2 of
                                                                                MkB3C ieC lIeC -> case mkB3C k s ca rtrOm ieC of
                                                                                    MkB3C trA lTrA -> case mkB3C k s ca rtrOm ps1 of
                                                                                        MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                                            MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                                MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                    MkFork3C rRel lRel1 lRel2 ->
                                                                                                        case mkArg21C k ca of
                                                                                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                                MkArg22C b2 lb2 -> case mkB2C k s ca pSnd b1 of
                                                                                                                    MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                        MkB2C bs2 lBs2 -> case mkB2C k s ca rsymOm bs1 of
                                                                                                                            MkB2C sy1 lSy1 -> case mkB2C k s ca rtrOm sy1 of
                                                                                                                                MkB2C t1 lT1 -> case mkS2C k s ca t1 bs2 of
                                                                                                                                    MkS2C rSv lSv -> case apply2 ca pp ic ic of
                                                                                                                                        Reveal pii Refl -> case mkConstC k ca pii of
                                                                                                                                            MkConstC kPii lKPii -> case mkFork1C k s ca po ic kPii of
                                                                                                                                                MkFork1C rTot lTot1 lTot2 ->
                                                                                                                                                    let mkImgEq ::
                                                                                                                                                            forall {v1 :: x} {v2 :: x}.
                                                                                                                                                            foreach (rx :: a) ->
                                                                                                                                                            eqX v1 v2 rx ->
                                                                                                                                                            OmegaEq a app eqv k s (ImgPred a sTy x relM v2) (ImgPred a sTy x relM v1) (app imgEqC rx)
                                                                                                                                                        mkImgEq rx ex12 =
                                                                                                                                                            MkOmegaEq
                                                                                                                                                                ( \u (MkSatPred u' euu' (MkImgPred rm)) ->
                                                                                                                                                                    case caApply ca rsymX rx of
                                                                                                                                                                        Reveal srx Refl -> case caApply ca rSLM u' of
                                                                                                                                                                            Reveal es Refl -> case caApply ca rRelM u' of
                                                                                                                                                                                Reveal rm1 Refl -> case caApply ca rm1 es of
                                                                                                                                                                                    Reveal rm2 Refl -> case caApply ca rm2 srx of
                                                                                                                                                                                        Reveal res Refl -> case caApply ca imgEqC rx of
                                                                                                                                                                                            Reveal ie Refl -> case caApply ca ie k of
                                                                                                                                                                                                Reveal ie1 Refl -> case caApply ca ie1 u of
                                                                                                                                                                                                    Reveal _ Refl -> case caApply ca cf0 srx of
                                                                                                                                                                                                        Reveal cf0s Refl ->
                                                                                                                                                                                                            let e1 = caTrans ca (lImg1 rx) (lCfSym rx)
                                                                                                                                                                                                                e2 = caTrans ca (caAppL ca u e1) (caAppR ca cf0s euu')
                                                                                                                                                                                                                e3 = caTrans ca e2 (lCf0 srx u')
                                                                                                                                                                                                                e4 = caTrans ca e3 (caAppL ca srx (lF0 u'))
                                                                                                                                                                                                             in MkSatPred res e4 (MkImgPred (hRelM u' es srx rm (hSLM u' rm) (hsymX rx ex12)))
                                                                                                                                                                )
                                                                                                                                                                ( \u (MkSatPred u' euu' (MkImgPred rm)) ->
                                                                                                                                                                    case kiComb k s ca of
                                                                                                                                                                        Reveal ki Refl -> case caApply ca rSLM u' of
                                                                                                                                                                            Reveal es Refl -> case caApply ca rRelM u' of
                                                                                                                                                                                Reveal rm1 Refl -> case caApply ca rm1 es of
                                                                                                                                                                                    Reveal rm2 Refl -> case caApply ca rm2 rx of
                                                                                                                                                                                        Reveal res Refl -> case caApply ca imgEqC rx of
                                                                                                                                                                                            Reveal ie Refl -> case caApply ca ie ki of
                                                                                                                                                                                                Reveal ie2 Refl -> case caApply ca ie2 u of
                                                                                                                                                                                                    Reveal _ Refl -> case caApply ca cf0 rx of
                                                                                                                                                                                                        Reveal cf0r Refl ->
                                                                                                                                                                                                            let e1 = lImg2 rx
                                                                                                                                                                                                                e2 = caTrans ca (caAppL ca u e1) (caAppR ca cf0r euu')
                                                                                                                                                                                                                e3 = caTrans ca e2 (lCf0 rx u')
                                                                                                                                                                                                                e4 = caTrans ca e3 (caAppL ca rx (lF0 u'))
                                                                                                                                                                                                             in MkSatPred res e4 (MkImgPred (hRelM u' es rx rm (hSLM u' rm) ex12))
                                                                                                                                                                )
                                                                                                                                                     in MkRTMor
                                                                                                                                                            setX
                                                                                                                                                            omObj
                                                                                                                                                            ( \r1 r2 e12 (MkRTChiRel ex eqp) -> case kiComb k s ca of
                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                Reveal r22 Refl ->
                                                                                                                                                                                    MkRTChiRel
                                                                                                                                                                                        (satX r11 r21 (p1Eq k ca r1 r2 e12) ex)
                                                                                                                                                                                        (satOm r12 r22 (p2Eq k s ca r1 r2 e12) eqp)
                                                                                                                                                            )
                                                                                                                                                            pFst
                                                                                                                                                            ( \r (MkRTChiRel ex _) -> case caApply ca r k of
                                                                                                                                                                Reveal r1 Refl -> case caApply ca pFst r of
                                                                                                                                                                    Reveal cr Refl -> satX cr r1 (lFst r) ex
                                                                                                                                                            )
                                                                                                                                                            rStrictR
                                                                                                                                                            ( \r (MkRTChiRel _ eqp) -> case kiComb k s ca of
                                                                                                                                                                Reveal ki Refl -> case caApply ca r ki of
                                                                                                                                                                    Reveal r2 Refl -> case caApply ca exROm r2 of
                                                                                                                                                                        Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                            Reveal cr Refl ->
                                                                                                                                                                                satOm cr res (useComp ca exROm (lStrictR r) (lSnd r)) (hExROm r2 eqp)
                                                                                                                                                            )
                                                                                                                                                            rRel
                                                                                                                                                            ( \rf rx ry (MkRTChiRel _ eqp) ex12 eqp12 ->
                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                    Reveal ki Refl -> case caApply ca rf ki of
                                                                                                                                                                        Reveal rf2 Refl -> case caApply ca exRX rx of
                                                                                                                                                                            Reveal resX Refl -> case caApply ca imgEqC rx of
                                                                                                                                                                                Reveal ierx Refl -> case caApply ca rtrOm ierx of
                                                                                                                                                                                    Reveal trA1 Refl -> case caApply ca rtrOm rf2 of
                                                                                                                                                                                        Reveal trB1 Refl -> case caApply ca trB1 ry of
                                                                                                                                                                                            Reveal trCv Refl -> case caApply ca trA1 trCv of
                                                                                                                                                                                                Reveal resOm Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                                    Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                Reveal cr2 Refl -> case apply2 ca a1 rf rx of
                                                                                                                                                                                                                    Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                                                        Reveal a1v Refl ->
                                                                                                                                                                                                                            let ePs1 = caTrans ca (lPs1 rf rx ry) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                eL = useB3 ca exRX (lLeftC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                                                eIe = useB3 ca imgEqC (lIeC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                                                eTrA = useB3 ca rtrOm (lTrA rf rx ry) eIe
                                                                                                                                                                                                                                eTrC = useS3 ca a3 rf rx ry trB1 (lTrC rf rx ry) (useB3 ca rtrOm (lTrB rf rx ry) ePs1) (l3 rf rx ry)
                                                                                                                                                                                                                                eR = useS3 ca trC rf rx ry trA1 (lRightC rf rx ry) eTrA eTrC
                                                                                                                                                                                                                             in MkRTChiRel
                                                                                                                                                                                                                                    (satX cr1 resX (caTrans ca (lRel1 rf rx ry) eL) (hExRX rx ex12))
                                                                                                                                                                                                                                    (satOm cr2 resOm (caTrans ca (lRel2 rf rx ry) eR) (htrOm ierx trCv (mkImgEq rx ex12) (htrOm rf2 ry eqp eqp12)))
                                                                                                                                                            )
                                                                                                                                                            rSv
                                                                                                                                                            ( \r1 r2 (MkRTChiRel _ eq1) (MkRTChiRel _ eq2) ->
                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                    Reveal ki Refl -> case caApply ca r1 ki of
                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                            Reveal r22 Refl -> case caApply ca rsymOm r12 of
                                                                                                                                                                                Reveal s12 Refl -> case caApply ca rtrOm s12 of
                                                                                                                                                                                    Reveal ts1 Refl -> case caApply ca ts1 r22 of
                                                                                                                                                                                        Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                            Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                    Reveal b2v Refl ->
                                                                                                                                                                                                        let e1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                                            e2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                                            eAll = useS2 ca bs2 r1 r2 ts1 (lSv r1 r2) (useB2 ca rtrOm (lT1 r1 r2) (useB2 ca rsymOm (lSy1 r1 r2) e1)) e2
                                                                                                                                                                                                         in satOm cr res eAll (htrOm s12 r22 (hsymOm r12 eq1) eq2)
                                                                                                                                                            )
                                                                                                                                                            rTot
                                                                                                                                                            ( \rx ex -> case kiComb k s ca of
                                                                                                                                                                Reveal ki Refl -> case caApply ca rTot rx of
                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                                                                MkSomeRel
                                                                                                                                                                                    ( MkRTChiRel
                                                                                                                                                                                        (satX cr1 rx (caTrans ca (lTot1 rx) (lawI rx)) ex)
                                                                                                                                                                                        (satOm cr2 pii (caTrans ca (lTot2 rx) (lKPii rx)) (omegaRefl k s ca ic pp lawI p1L p2L))
                                                                                                                                                                                    )
                                                                                                                                                            )

-- | Characteristic square commutes: @chi_m . m = true . bang_S@.
rtChiSquare ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (relM :: sTy -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTMorEq
        a
        app
        sTy
        (RTPred a)
        (RTComp a app k s sTy x (RTPred a) relM (RTChiRel a app eqv k s sTy x eqX relM))
        (RTComp a app k s sTy RTUnit (RTPred a) (RTBangRel a sTy eqS) (RTTrueRel a app eqv k s))
rtChiSquare k s ca morM@(MkRTMor setS@(MkRTSet satS _ _ _ _) _ _ rSLM hSLM _ _ _ _ _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
            case rtOmegaObj k s ca of
                MkRTSet satOm _ _ rtrOm htrOm ->
                    let lhs = compRT k s ca morM (rtChiMor k s ca morM)
                        rhs = compRT k s ca (rtBangMor k s ca setS) (rtTrueMor k s ca)
                     in case mkCompC k s ca rSLM pFst of
                            MkCompC leftC lLeftC -> case mkCompC k s ca k pFst of
                                MkCompC k1C lK1C -> case mkConstC k ca ic of
                                    MkConstC kIc lKIc -> case mkFork1C k s ca po k1C kIc of
                                        MkFork1C topToImg lTI1 lTI2 -> case mkCompC k s ca rtrOm topToImg of
                                            MkCompC trA lTrA -> case mkCompC k s ca pSnd pSnd of
                                                MkCompC p22 lP22 -> case mkS1C s ca trA p22 of
                                                    MkS1C rightC lRightC -> case mkFork1C k s ca po leftC rightC of
                                                        MkFork1C eLR lE1 lE2 ->
                                                            rtMorEqFromLeft
                                                                k
                                                                s
                                                                ca
                                                                lhs
                                                                rhs
                                                                eLR
                                                                ( \r (MkRTComp rm (MkRTChiRel _ eqp)) ->
                                                                    case kiComb k s ca of
                                                                        Reveal ki Refl -> case caApply ca r k of
                                                                            Reveal r1 Refl -> case caApply ca r ki of
                                                                                Reveal r2 Refl -> case caApply ca r2 ki of
                                                                                    Reveal r22 Refl -> case caApply ca rSLM r1 of
                                                                                        Reveal esv Refl -> case caApply ca topToImg r of
                                                                                            Reveal tir Refl -> case caApply ca rtrOm tir of
                                                                                                Reveal trA1 Refl -> case caApply ca trA1 r22 of
                                                                                                    Reveal resOm Refl -> case caApply ca eLR r of
                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                Reveal cr2 Refl ->
                                                                                                                    let eqTopImg =
                                                                                                                            MkOmegaEq
                                                                                                                                ( \u _ -> case caApply ca tir k of
                                                                                                                                    Reveal ti1 Refl -> case caApply ca ti1 u of
                                                                                                                                        Reveal _ Refl ->
                                                                                                                                            let e1 = caTrans ca (lTI1 r) (useComp ca k (lK1C r) (lFst r))
                                                                                                                                                e2 = caTrans ca (caAppL ca u e1) (caK ca @u r1)
                                                                                                                                             in MkSatPred r1 e2 (MkImgPred rm)
                                                                                                                                )
                                                                                                                                ( \u _ -> case caApply ca tir ki of
                                                                                                                                    Reveal ti2 Refl -> case caApply ca ti2 u of
                                                                                                                                        Reveal _ Refl ->
                                                                                                                                            let e1 = caTrans ca (lTI2 r) (lKIc r)
                                                                                                                                                e2 = caTrans ca (caAppL ca u e1) (lawI u)
                                                                                                                                             in MkSatPred u e2 MkTopPred
                                                                                                                                )
                                                                                                                        eL = useComp ca rSLM (lLeftC r) (lFst r)
                                                                                                                        e22 = caTrans ca (useComp ca pSnd (lP22 r) (lSnd r)) (lSnd r2)
                                                                                                                        eR = useS1 ca p22 r trA1 (lRightC r) (lTrA r) e22
                                                                                                                     in MkRTComp
                                                                                                                            (MkRTBangRel (satS cr1 esv (caTrans ca (lE1 r) eL) (hSLM r1 rm)))
                                                                                                                            (MkRTTrueRel (satOm cr2 resOm (caTrans ca (lE2 r) eR) (htrOm tir r22 eqTopImg eqp)))
                                                                )

-- | Pullback lift relation along a characteristic morphism.
type RTChiLiftRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (z :: Type) ->
    forall (sTy :: Type) ->
    forall (x :: Type) ->
    (z -> x -> a -> Type) ->
    (sTy -> x -> a -> Type) ->
    z ->
    sTy ->
    a ->
    Type
data RTChiLiftRel a app k s z sTy x relF relM u w r where
    MkRTChiLiftRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (z :: Type)
            (sTy :: Type)
            (x :: Type)
            (relF :: z -> x -> a -> Type)
            (relM :: sTy -> x -> a -> Type)
            {u :: z}
            {w :: sTy}
            {v :: x}
            {r :: a}.
        relF u v (P1 app k r) ->
        relM w v (P2 app k s r) ->
        RTChiLiftRel a app k s z sTy x relF relM u w r

-- | Pullback factorization into the subobject @S@ along @chi_m@.
rtChiPullback ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relM :: sTy -> x -> a -> Type)
        (relF :: z -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTIsMono a app eqv k s sTy x eqS eqX relM ->
    RTMor a app eqv z eqZ x eqX relF ->
    RTMorEq
        a
        app
        z
        (RTPred a)
        (RTComp a app k s z x (RTPred a) relF (RTChiRel a app eqv k s sTy x eqX relM))
        (RTComp a app k s z RTUnit (RTPred a) (RTBangRel a z eqZ) (RTTrueRel a app eqv k s)) ->
    RTMor a app eqv z eqZ sTy eqS (RTChiLiftRel a app k s z sTy x relF relM)
rtChiPullback
    k
    s
    ca
    morM@(MkRTMor setS@(MkRTSet satS _ _ _ _) (MkRTSet satX _ _ _ _) satM rSLM hSLM _ _ rRelM hRelM _ _ _ _)
    mono
    (MkRTMor setZ@(MkRTSet satZ _ _ _ _) _ satF rSLF hSLF rSRF hSRF rRelF hRelF rSvF hSvF rTotF hTotF)
    (MkRTMorEq eSq hSq _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI pFst lFst pSnd lSnd pp p1L p2L) ->
                case rtMonoToInj k s ca morM mono of
                    MkRTTrackedInj rinj hinj ->
                        case mkCompC k s ca rSLF pFst of
                            MkCompC rStrictL lStrictL -> case mkCompC k s ca rSLM pSnd of
                                MkCompC rStrictR lStrictR ->
                                    -- rRel rf rz rs = pair (rRelF (P1 rf) rz (rSRF (P1 rf))) (rRelM (P2 rf) rs (rSRF (P1 rf)))
                                    case mkArg31C k s ca of
                                        MkArg31C a1 l1 -> case mkArg32C k ca of
                                            MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                MkArg33C a3 l3 -> case mkB3C k s ca pFst a1 of
                                                    MkB3C pf1 lPf1 -> case mkB3C k s ca pSnd a1 of
                                                        MkB3C ps1 lPs1 -> case mkB3C k s ca rSRF pf1 of
                                                            MkB3C ex1 lEx1 -> case mkB3C k s ca rRelF pf1 of
                                                                MkB3C rfA lRfA -> case mkS3C k s ca rfA a2 of
                                                                    MkS3C rfB lRfB -> case mkS3C k s ca rfB ex1 of
                                                                        MkS3C leftC lLeftC -> case mkB3C k s ca rRelM ps1 of
                                                                            MkB3C rmA lRmA -> case mkS3C k s ca rmA a3 of
                                                                                MkS3C rmB lRmB -> case mkS3C k s ca rmB ex1 of
                                                                                    MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                        MkFork3C rRel lRel1 lRel2 ->
                                                                                            -- rSv r1 r2 = rinj (rRelM (P2 r1) (rSLM (P2 r1)) (rSvF (P1 r1) (P1 r2))) (P2 r2)
                                                                                            case mkArg21C k ca of
                                                                                                MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                    MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                                        MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                                            MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                                                                                                MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                    MkB2C bs2 lBs2 -> case mkB2C k s ca rSvF bf1 of
                                                                                                                        MkB2C svFA lSvFA -> case mkS2C k s ca svFA bf2 of
                                                                                                                            MkS2C ex12 lEx12 -> case mkB2C k s ca rSLM bs1 of
                                                                                                                                MkB2C es1 lEs1 -> case mkB2C k s ca rRelM bs1 of
                                                                                                                                    MkB2C rm1 lRm1 -> case mkS2C k s ca rm1 es1 of
                                                                                                                                        MkS2C rm2 lRm2 -> case mkS2C k s ca rm2 ex12 of
                                                                                                                                            MkS2C rm3 lRm3 -> case mkB2C k s ca rinj rm3 of
                                                                                                                                                MkB2C injA lInjA -> case mkS2C k s ca injA bs2 of
                                                                                                                                                    MkS2C rSv lSv ->
                                                                                                                                                        -- rTot rz = pair (rTotF rz) (app (P1 (P2 (eSq (pair (rTotF rz) (pair (rSRF (rTotF rz)) pii))))) rz)
                                                                                                                                                        case apply2 ca pp ic ic of
                                                                                                                                                            Reveal pii Refl -> case mkConstC k ca pii of
                                                                                                                                                                MkConstC kPii lKPii -> case mkCompC k s ca rSRF rTotF of
                                                                                                                                                                    MkCompC exC lExC -> case mkFork1C k s ca po exC kPii of
                                                                                                                                                                        MkFork1C chiC lChi1 lChi2 -> case mkFork1C k s ca po rTotF chiC of
                                                                                                                                                                            MkFork1C compArg lCA1 lCA2 -> case mkCompC k s ca eSq compArg of
                                                                                                                                                                                MkCompC sqC lSqC -> case mkCompC k s ca pSnd sqC of
                                                                                                                                                                                    MkCompC trC lTrC -> case mkCompC k s ca pFst trC of
                                                                                                                                                                                        MkCompC topFwd lTopFwd -> case mkS1C s ca topFwd ic of
                                                                                                                                                                                            MkS1C mTot lMTot -> case mkFork1C k s ca po rTotF mTot of
                                                                                                                                                                                                MkFork1C rTot lTot1 lTot2 ->
                                                                                                                                                                                                    MkRTMor
                                                                                                                                                                                                        setZ
                                                                                                                                                                                                        setS
                                                                                                                                                                                                        ( \r1 r2 e12 (MkRTChiLiftRel rf rm) -> case kiComb k s ca of
                                                                                                                                                                                                            Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                    Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                            Reveal r22 Refl ->
                                                                                                                                                                                                                                MkRTChiLiftRel
                                                                                                                                                                                                                                    (satF r11 r21 (p1Eq k ca r1 r2 e12) rf)
                                                                                                                                                                                                                                    (satM r12 r22 (p2Eq k s ca r1 r2 e12) rm)
                                                                                                                                                                                                        )
                                                                                                                                                                                                        rStrictL
                                                                                                                                                                                                        ( \r (MkRTChiLiftRel rf _) -> case caApply ca r k of
                                                                                                                                                                                                            Reveal r1 Refl -> case caApply ca rSLF r1 of
                                                                                                                                                                                                                Reveal res Refl -> case caApply ca rStrictL r of
                                                                                                                                                                                                                    Reveal cr Refl -> satZ cr res (useComp ca rSLF (lStrictL r) (lFst r)) (hSLF r1 rf)
                                                                                                                                                                                                        )
                                                                                                                                                                                                        rStrictR
                                                                                                                                                                                                        ( \r (MkRTChiLiftRel _ rm) -> case kiComb k s ca of
                                                                                                                                                                                                            Reveal ki Refl -> case caApply ca r ki of
                                                                                                                                                                                                                Reveal r2 Refl -> case caApply ca rSLM r2 of
                                                                                                                                                                                                                    Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                                        Reveal cr Refl -> satS cr res (useComp ca rSLM (lStrictR r) (lSnd r)) (hSLM r2 rm)
                                                                                                                                                                                                        )
                                                                                                                                                                                                        rRel
                                                                                                                                                                                                        ( \rf rz rs (MkRTChiLiftRel f0 m0) ez es ->
                                                                                                                                                                                                            case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                                                                                    Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                                                                                        Reveal rf2 Refl -> case caApply ca rSRF rf1 of
                                                                                                                                                                                                                            Reveal exv Refl -> case caApply ca rRelF rf1 of
                                                                                                                                                                                                                                Reveal rfA1 Refl -> case caApply ca rfA1 rz of
                                                                                                                                                                                                                                    Reveal rfB1 Refl -> case caApply ca rfB1 exv of
                                                                                                                                                                                                                                        Reveal resF Refl -> case caApply ca rRelM rf2 of
                                                                                                                                                                                                                                            Reveal rmA1 Refl -> case caApply ca rmA1 rs of
                                                                                                                                                                                                                                                Reveal rmB1 Refl -> case caApply ca rmB1 exv of
                                                                                                                                                                                                                                                    Reveal resM Refl -> case apply2 ca rRel rf rz of
                                                                                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r12 rs of
                                                                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                    Reveal cr2 Refl -> case apply2 ca a1 rf rz of
                                                                                                                                                                                                                                                                        Reveal a12 Refl -> case caApply ca a12 rs of
                                                                                                                                                                                                                                                                            Reveal a1v Refl ->
                                                                                                                                                                                                                                                                                let ePf1 = caTrans ca (lPf1 rf rz rs) (useP1Of k ca a1v rf (lFst a1v) (l1 rf rz rs))
                                                                                                                                                                                                                                                                                    ePs1 = caTrans ca (lPs1 rf rz rs) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rz rs))
                                                                                                                                                                                                                                                                                    eEx = useB3 ca rSRF (lEx1 rf rz rs) ePf1
                                                                                                                                                                                                                                                                                    eL = useS3 ca ex1 rf rz rs rfB1 (lLeftC rf rz rs) (useS3 ca a2 rf rz rs rfA1 (lRfB rf rz rs) (useB3 ca rRelF (lRfA rf rz rs) ePf1) (l2 rf rz rs)) eEx
                                                                                                                                                                                                                                                                                    eR = useS3 ca ex1 rf rz rs rmB1 (lRightC rf rz rs) (useS3 ca a3 rf rz rs rmA1 (lRmB rf rz rs) (useB3 ca rRelM (lRmA rf rz rs) ePs1) (l3 rf rz rs)) eEx
                                                                                                                                                                                                                                                                                    ex = hSRF rf1 f0
                                                                                                                                                                                                                                                                                 in MkRTChiLiftRel
                                                                                                                                                                                                                                                                                        (satF cr1 resF (caTrans ca (lRel1 rf rz rs) eL) (hRelF rf1 rz exv f0 ez ex))
                                                                                                                                                                                                                                                                                        (satM cr2 resM (caTrans ca (lRel2 rf rz rs) eR) (hRelM rf2 rs exv m0 es ex))
                                                                                                                                                                                                        )
                                                                                                                                                                                                        rSv
                                                                                                                                                                                                        ( \r1 r2 (MkRTChiLiftRel f1 m1) (MkRTChiLiftRel f2 m2) ->
                                                                                                                                                                                                            case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                            Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                Reveal r22 Refl -> case caApply ca rSvF r11 of
                                                                                                                                                                                                                                    Reveal svf1 Refl -> case caApply ca svf1 r21 of
                                                                                                                                                                                                                                        Reveal rex12 Refl -> case caApply ca rSLM r12 of
                                                                                                                                                                                                                                            Reveal res1 Refl -> case caApply ca rRelM r12 of
                                                                                                                                                                                                                                                Reveal rmA1 Refl -> case caApply ca rmA1 res1 of
                                                                                                                                                                                                                                                    Reveal rmB1 Refl -> case caApply ca rmB1 rex12 of
                                                                                                                                                                                                                                                        Reveal rm3v Refl -> case caApply ca rinj rm3v of
                                                                                                                                                                                                                                                            Reveal inja1 Refl -> case caApply ca inja1 r22 of
                                                                                                                                                                                                                                                                Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                                                                                    Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                                                                                        Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                                                                                            Reveal b2v Refl ->
                                                                                                                                                                                                                                                                                let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                                                    eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                                                    eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                                                    eS2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                                                    eEx12 = useS2 ca bf2 r1 r2 svf1 (lEx12 r1 r2) (useB2 ca rSvF (lSvFA r1 r2) eF1) eF2
                                                                                                                                                                                                                                                                                    eEs1 = useB2 ca rSLM (lEs1 r1 r2) eS1
                                                                                                                                                                                                                                                                                    eRm3 = useS2 ca ex12 r1 r2 rmB1 (lRm3 r1 r2) (useS2 ca es1 r1 r2 rmA1 (lRm2 r1 r2) (useB2 ca rRelM (lRm1 r1 r2) eS1) eEs1) eEx12
                                                                                                                                                                                                                                                                                    eAll = useS2 ca bs2 r1 r2 inja1 (lSv r1 r2) (useB2 ca rinj (lInjA r1 r2) eRm3) eS2
                                                                                                                                                                                                                                                                                    m1' = hRelM r12 res1 rex12 m1 (hSLM r12 m1) (hSvF r11 r21 f1 f2)
                                                                                                                                                                                                                                                                                 in satS cr res eAll (hinj rm3v r22 m1' m2)
                                                                                                                                                                                                        )
                                                                                                                                                                                                        rTot
                                                                                                                                                                                                        ( \rz ez -> case hTotF rz ez of
                                                                                                                                                                                                            MkSomeRel rf -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca rTotF rz of
                                                                                                                                                                                                                    Reveal rtf Refl -> case caApply ca rSRF rtf of
                                                                                                                                                                                                                        Reveal exv Refl -> case caApply ca chiC rz of
                                                                                                                                                                                                                            Reveal chir Refl -> case caApply ca compArg rz of
                                                                                                                                                                                                                                Reveal carg Refl -> case caApply ca carg k of
                                                                                                                                                                                                                                    Reveal carg1 Refl -> case caApply ca carg ki of
                                                                                                                                                                                                                                        Reveal carg2 Refl -> case caApply ca carg2 k of
                                                                                                                                                                                                                                            Reveal carg21 Refl -> case caApply ca carg2 ki of
                                                                                                                                                                                                                                                Reveal carg22 Refl ->
                                                                                                                                                                                                                                                    let rf' = satF carg1 rtf (lCA1 rz) rf
                                                                                                                                                                                                                                                        eC2 = lCA2 rz
                                                                                                                                                                                                                                                        ex' = satX carg21 exv (caTrans ca (p1Eq k ca carg2 chir eC2) (caTrans ca (lChi1 rz) (lExC rz))) (hSRF rtf rf)
                                                                                                                                                                                                                                                        omRefl' = omegaEqSat k s ca carg22 pii (caTrans ca (p2Eq k s ca carg2 chir eC2) (caTrans ca (lChi2 rz) (lKPii rz))) (omegaRefl k s ca ic pp lawI p1L p2L)
                                                                                                                                                                                                                                                     in case hSq carg (MkRTComp rf' (MkRTChiRel ex' omRefl')) of
                                                                                                                                                                                                                                                            MkRTComp _ (MkRTTrueRel (MkOmegaEq topToImg _)) ->
                                                                                                                                                                                                                                                                case caApply ca eSq carg of
                                                                                                                                                                                                                                                                    Reveal esq Refl -> case caApply ca esq ki of
                                                                                                                                                                                                                                                                        Reveal esq2 Refl -> case caApply ca esq2 k of
                                                                                                                                                                                                                                                                            Reveal esq21 Refl ->
                                                                                                                                                                                                                                                                                case topToImg rz (satPredIntro ca rz MkTopPred) of
                                                                                                                                                                                                                                                                                    MkSatPred r' er' (MkImgPred rm') ->
                                                                                                                                                                                                                                                                                        case caApply ca esq21 rz of
                                                                                                                                                                                                                                                                                            Reveal _ Refl -> case caApply ca rTot rz of
                                                                                                                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                                                        Reveal cr2 Refl -> case caApply ca sqC rz of
                                                                                                                                                                                                                                                                                                            Reveal sqr Refl -> case caApply ca trC rz of
                                                                                                                                                                                                                                                                                                                Reveal trr Refl ->
                                                                                                                                                                                                                                                                                                                    let eSq1 = lSqC rz
                                                                                                                                                                                                                                                                                                                        eTr = caTrans ca (lTrC rz) (useP2Of k s ca sqr esq (lSnd sqr) eSq1)
                                                                                                                                                                                                                                                                                                                        eTf = caTrans ca (lTopFwd rz) (useP1Of k ca trr esq2 (lFst trr) eTr)
                                                                                                                                                                                                                                                                                                                        eMT = useS1 ca ic rz esq21 (lMTot rz) eTf (lawI rz)
                                                                                                                                                                                                                                                                                                                        eMAll = caTrans ca (caTrans ca (lTot2 rz) eMT) er'
                                                                                                                                                                                                                                                                                                                     in MkSomeRel (MkRTChiLiftRel (satF cr1 rtf (lTot1 rz) rf) (satM cr2 r' eMAll rm'))
                                                                                                                                                                                                        )

-- | Pullback beta law for @chi_m@: @m . lift = F@.
rtChiBeta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relM :: sTy -> x -> a -> Type)
        (relF :: z -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTIsMono a app eqv k s sTy x eqS eqX relM ->
    RTMor a app eqv z eqZ x eqX relF ->
    RTMorEq
        a
        app
        z
        (RTPred a)
        (RTComp a app k s z x (RTPred a) relF (RTChiRel a app eqv k s sTy x eqX relM))
        (RTComp a app k s z RTUnit (RTPred a) (RTBangRel a z eqZ) (RTTrueRel a app eqv k s)) ->
    RTMorEq a app z x (RTComp a app k s z sTy x (RTChiLiftRel a app k s z sTy x relF relM) relM) relF
rtChiBeta k s ca morM@(MkRTMor _ _ _ _ _ _ _ _ _ rSvM hSvM _ _) mono morF@(MkRTMor _ _ satF rSLF hSLF _ _ rRelF hRelF _ _ _ _) eqSq =
    case mkPairOps k s ca of
        MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ ->
            let lhs = compRT k s ca (rtChiPullback k s ca morM mono morF eqSq) morM
             in case mkCompC k s ca pFst pFst of
                    MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                        MkCompC p12 lP12 -> case mkCompC k s ca rSLF p11 of
                            MkCompC ezC lEzC -> case mkCompC k s ca rSvM p12 of
                                MkCompC svA lSvA -> case mkS1C s ca svA pSnd of
                                    MkS1C exC lExC -> case mkCompC k s ca rRelF p11 of
                                        MkCompC rfA lRfA -> case mkS1C s ca rfA ezC of
                                            MkS1C rfB lRfB -> case mkS1C s ca rfB exC of
                                                MkS1C eLR lELR ->
                                                    rtMorEqFromLeft
                                                        k
                                                        s
                                                        ca
                                                        lhs
                                                        morF
                                                        eLR
                                                        ( \r (MkRTComp (MkRTChiLiftRel rf rm1) rm2) ->
                                                            case kiComb k s ca of
                                                                Reveal ki Refl -> case caApply ca r k of
                                                                    Reveal r1 Refl -> case caApply ca r ki of
                                                                        Reveal r2 Refl -> case caApply ca r1 k of
                                                                            Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                Reveal r12 Refl -> case caApply ca rSLF r11 of
                                                                                    Reveal ezv Refl -> case caApply ca rSvM r12 of
                                                                                        Reveal svA1 Refl -> case caApply ca svA1 r2 of
                                                                                            Reveal exv Refl -> case caApply ca rRelF r11 of
                                                                                                Reveal rfA1 Refl -> case caApply ca rfA1 ezv of
                                                                                                    Reveal rfB1 Refl -> case caApply ca rfB1 exv of
                                                                                                        Reveal res Refl -> case caApply ca eLR r of
                                                                                                            Reveal cr Refl ->
                                                                                                                let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                    e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                    eEz = useComp ca rSLF (lEzC r) e11
                                                                                                                    eEx = useS1 ca pSnd r svA1 (lExC r) (useComp ca rSvM (lSvA r) e12) (lSnd r)
                                                                                                                    eAll = useS1 ca exC r rfB1 (lELR r) (useS1 ca ezC r rfA1 (lRfB r) (useComp ca rRelF (lRfA r) e11) eEz) eEx
                                                                                                                 in satF cr res eAll (hRelF r11 ezv exv rf (hSLF r11 rf) (hSvM r12 r2 rm1 rm2))
                                                        )

-- | Uniqueness of the pullback lift into @S@ (follows immediately from @RTIsMono m@).
rtChiLiftUnique ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relM :: sTy -> x -> a -> Type)
        (relF :: z -> x -> a -> Type)
        (relU :: z -> sTy -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTIsMono a app eqv k s sTy x eqS eqX relM ->
    RTMor a app eqv z eqZ x eqX relF ->
    RTMorEq
        a
        app
        z
        (RTPred a)
        (RTComp a app k s z x (RTPred a) relF (RTChiRel a app eqv k s sTy x eqX relM))
        (RTComp a app k s z RTUnit (RTPred a) (RTBangRel a z eqZ) (RTTrueRel a app eqv k s)) ->
    RTMor a app eqv z eqZ sTy eqS relU ->
    RTMorEq a app z x (RTComp a app k s z sTy x relU relM) relF ->
    RTMorEq a app z sTy relU (RTChiLiftRel a app k s z sTy x relF relM)
rtChiLiftUnique k s ca morM mono@(MkRTIsMono cancel) morF eqSq morU eqUF =
    let liftM = rtChiPullback k s ca morM mono morF eqSq
        betaM = rtChiBeta k s ca morM mono morF eqSq
        cU = compRT k s ca morU morM
        cLift = compRT k s ca liftM morM
     in cancel (rtMorDom morU) morU liftM (rtMorEqTrans k s ca cU cLift eqUF (rtMorEqSym betaM))

-- | Test partial equivalence relation for uniqueness of @chi@ (no existential predicate).
type RTTestEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    (x -> RTPred a -> a -> Type) ->
    x ->
    x ->
    a ->
    Type
data RTTestEq a app k s x eqX relChi v1 v2 r where
    MkRTTestEq ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (eqX :: x -> x -> a -> Type)
            (relChi :: x -> RTPred a -> a -> Type)
            {v1 :: x}
            {v2 :: x}
            {r :: a}.
        eqX v1 v2 (P1 app k r) ->
        relChi v1 (TopPred a) (P2 app k s r) ->
        RTTestEq a app k s x eqX relChi v1 v2 r

-- | Test object @T = { x in X | chi'(x) = true }@ used to prove uniqueness of @chi@.
rtTestObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (relChi :: x -> RTPred a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX (RTPred a) (OmegaEq a app eqv k s) relChi ->
    RTSet a app eqv x (RTTestEq a app k s x eqX relChi)
rtTestObj k s ca (MkRTMor (MkRTSet satX rsymX hsymX rtrX htrX) _ satC _ _ rSRC hSRC rRelC hRelC _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            case mkCompC k s ca rsymX pFst of
                MkCompC sx lSx -> case mkCompC k s ca rSRC pSnd of
                    MkCompC topEq lTopEq -> case mkCompC k s ca rRelC pSnd of
                        MkCompC rcA lRcA -> case mkS1C s ca rcA pFst of
                            MkS1C rcB lRcB -> case mkS1C s ca rcB topEq of
                                MkS1C rcNew lRcNew -> case mkFork1C k s ca po sx rcNew of
                                    MkFork1C rsym lSym1 lSym2 ->
                                        case mkArg21C k ca of
                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                    MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                        MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                                            MkB2C bs1 lBs1 -> case mkB2C k s ca rtrX bf1 of
                                                                MkB2C txA lTxA -> case mkS2C k s ca txA bf2 of
                                                                    MkS2C txC lTxC -> case mkFork2C k s ca po txC bs1 of
                                                                        MkFork2C rtr lTr1 lTr2 ->
                                                                            MkRTSet
                                                                                ( \r1 r2 e12 (MkRTTestEq ex rc) -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                        Reveal r11 Refl -> case caApply ca r2 k of
                                                                                            Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                    Reveal r22 Refl ->
                                                                                                        MkRTTestEq
                                                                                                            (satX r11 r21 (p1Eq k ca r1 r2 e12) ex)
                                                                                                            (satC r12 r22 (p2Eq k s ca r1 r2 e12) rc)
                                                                                )
                                                                                rsym
                                                                                ( \r (MkRTTestEq ex rc) -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                            Reveal r2 Refl -> case caApply ca rsymX r1 of
                                                                                                Reveal sx1 Refl -> case caApply ca rSRC r2 of
                                                                                                    Reveal tq Refl -> case caApply ca rRelC r2 of
                                                                                                        Reveal rcA1 Refl -> case caApply ca rcA1 r1 of
                                                                                                            Reveal rcB1 Refl -> case caApply ca rcB1 tq of
                                                                                                                Reveal resC Refl -> case caApply ca rsym r of
                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                let eTop = useComp ca rSRC (lTopEq r) (lSnd r)
                                                                                                                                    eRC = useS1 ca topEq r rcB1 (lRcNew r) (useS1 ca pFst r rcA1 (lRcB r) (useComp ca rRelC (lRcA r) (lSnd r)) (lFst r)) eTop
                                                                                                                                 in MkRTTestEq
                                                                                                                                        (satX cr1 sx1 (caTrans ca (lSym1 r) (useComp ca rsymX (lSx r) (lFst r))) (hsymX r1 ex))
                                                                                                                                        (satC cr2 resC (caTrans ca (lSym2 r) eRC) (hRelC r2 r1 tq rc ex (hSRC r2 rc)))
                                                                                )
                                                                                rtr
                                                                                ( \r1 r2 (MkRTTestEq ex1 rc1) (MkRTTestEq ex2 _) -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                            Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                Reveal r21 Refl -> case caApply ca rtrX r11 of
                                                                                                    Reveal tx1 Refl -> case caApply ca tx1 r21 of
                                                                                                        Reveal resX Refl -> case apply2 ca rtr r1 r2 of
                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                    Reveal cr2 Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                        Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                            Reveal b2v Refl ->
                                                                                                                                let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                    eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                    eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                    eX = useS2 ca bf2 r1 r2 tx1 (lTxC r1 r2) (useB2 ca rtrX (lTxA r1 r2) eF1) eF2
                                                                                                                                 in MkRTTestEq
                                                                                                                                        (satX cr1 resX (caTrans ca (lTr1 r1 r2) eX) (htrX r11 r21 ex1 ex2))
                                                                                                                                        (satC cr2 r12 (caTrans ca (lTr2 r1 r2) eS1) rc1)
                                                                                )

-- | Inclusion morphism @j : T -> X@ of the test object.
rtTestInclMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (relChi :: x -> RTPred a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX (RTPred a) (OmegaEq a app eqv k s) relChi ->
    RTMor a app eqv x (RTTestEq a app k s x eqX relChi) x eqX (RTTestEq a app k s x eqX relChi)
rtTestInclMor k s ca morChi@(MkRTMor setX@(MkRTSet satX rsymX hsymX rtrX htrX) _ satC _ _ rSRC hSRC rRelC hRelC _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
            case rtTestObj k s ca morChi of
                tObj@(MkRTSet satT _ _ _ _) ->
                    case rtExL s ca tObj of
                        MkRTExL exLT hExLT -> case rtExR k s ca setX of
                            MkRTExR exRX hExRX -> case mkCompC k s ca exRX pFst of
                                MkCompC rStrictR lStrictR ->
                                    case mkArg31C k s ca of
                                        MkArg31C a1 l1 -> case mkArg32C k ca of
                                            MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                MkArg33C a3 l3 -> case mkB3C k s ca pFst a1 of
                                                    MkB3C pf1 lPf1 -> case mkB3C k s ca pSnd a1 of
                                                        MkB3C ps1 lPs1 -> case mkB3C k s ca pFst a2 of
                                                            MkB3C pf2 lPf2 -> case mkB3C k s ca rsymX pf2 of
                                                                MkB3C sx2 lSx2 -> case mkB3C k s ca rtrX sx2 of
                                                                    MkB3C trA lTrA -> case mkB3C k s ca rtrX pf1 of
                                                                        MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                            MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                MkS3C leftC lLeftC -> case mkB3C k s ca rSRC ps1 of
                                                                                    MkB3C topC lTopC -> case mkB3C k s ca rRelC ps1 of
                                                                                        MkB3C rcA lRcA -> case mkS3C k s ca rcA pf2 of
                                                                                            MkS3C rcB lRcB -> case mkS3C k s ca rcB topC of
                                                                                                MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                    MkFork3C rRel lRel1 lRel2 ->
                                                                                                        case mkArg21C k ca of
                                                                                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                                MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                                                    MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                                                        MkB2C bf2 lBf2 -> case mkB2C k s ca rsymX bf1 of
                                                                                                                            MkB2C s1 lS1 -> case mkB2C k s ca rtrX s1 of
                                                                                                                                MkB2C t1 lT1 -> case mkS2C k s ca t1 bf2 of
                                                                                                                                    MkS2C rSv lSv ->
                                                                                                                                        MkRTMor
                                                                                                                                            tObj
                                                                                                                                            setX
                                                                                                                                            satT
                                                                                                                                            exLT
                                                                                                                                            hExLT
                                                                                                                                            rStrictR
                                                                                                                                            ( \r (MkRTTestEq ex _) -> case caApply ca r k of
                                                                                                                                                Reveal r1 Refl -> case caApply ca exRX r1 of
                                                                                                                                                    Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                        Reveal cr Refl -> satX cr res (useComp ca exRX (lStrictR r) (lFst r)) (hExRX r1 ex)
                                                                                                                                            )
                                                                                                                                            rRel
                                                                                                                                            ( \rf rx ry (MkRTTestEq ex0 rc0) (MkRTTestEq ex12 _) exW ->
                                                                                                                                                case kiComb k s ca of
                                                                                                                                                    Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                        Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                            Reveal rf2 Refl -> case caApply ca rx k of
                                                                                                                                                                Reveal rx1 Refl -> case caApply ca rsymX rx1 of
                                                                                                                                                                    Reveal srx1 Refl -> case caApply ca rtrX srx1 of
                                                                                                                                                                        Reveal trs Refl -> case caApply ca rtrX rf1 of
                                                                                                                                                                            Reveal trf Refl -> case caApply ca trf ry of
                                                                                                                                                                                Reveal t0w Refl -> case caApply ca trs t0w of
                                                                                                                                                                                    Reveal resX Refl -> case caApply ca rSRC rf2 of
                                                                                                                                                                                        Reveal topv Refl -> case caApply ca rRelC rf2 of
                                                                                                                                                                                            Reveal rcA1 Refl -> case caApply ca rcA1 rx1 of
                                                                                                                                                                                                Reveal rcB1 Refl -> case caApply ca rcB1 topv of
                                                                                                                                                                                                    Reveal resC Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                    Reveal cr2 Refl -> case apply2 ca a1 rf rx of
                                                                                                                                                                                                                        Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                                                            Reveal a1v Refl -> case apply2 ca a2 rf rx of
                                                                                                                                                                                                                                Reveal a22 Refl -> case caApply ca a22 ry of
                                                                                                                                                                                                                                    Reveal a2v Refl ->
                                                                                                                                                                                                                                        let ePf1 = caTrans ca (lPf1 rf rx ry) (useP1Of k ca a1v rf (lFst a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                            ePs1 = caTrans ca (lPs1 rf rx ry) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                            ePf2 = caTrans ca (lPf2 rf rx ry) (useP1Of k ca a2v rx (lFst a2v) (l2 rf rx ry))
                                                                                                                                                                                                                                            eL = useS3 ca trC rf rx ry trs (lLeftC rf rx ry) (useB3 ca rtrX (lTrA rf rx ry) (useB3 ca rsymX (lSx2 rf rx ry) ePf2)) (useS3 ca a3 rf rx ry trf (lTrC rf rx ry) (useB3 ca rtrX (lTrB rf rx ry) ePf1) (l3 rf rx ry))
                                                                                                                                                                                                                                            eTop = useB3 ca rSRC (lTopC rf rx ry) ePs1
                                                                                                                                                                                                                                            eR = useS3 ca topC rf rx ry rcB1 (lRightC rf rx ry) (useS3 ca pf2 rf rx ry rcA1 (lRcB rf rx ry) (useB3 ca rRelC (lRcA rf rx ry) ePs1) ePf2) eTop
                                                                                                                                                                                                                                         in MkRTTestEq
                                                                                                                                                                                                                                                (satX cr1 resX (caTrans ca (lRel1 rf rx ry) eL) (htrX srx1 t0w (hsymX rx1 ex12) (htrX rf1 ry ex0 exW)))
                                                                                                                                                                                                                                                (satC cr2 resC (caTrans ca (lRel2 rf rx ry) eR) (hRelC rf2 rx1 topv rc0 ex12 (hSRC rf2 rc0)))
                                                                                                                                            )
                                                                                                                                            rSv
                                                                                                                                            ( \r1 r2 (MkRTTestEq ex1 _) (MkRTTestEq ex2 _) ->
                                                                                                                                                case caApply ca r1 k of
                                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                        Reveal r21 Refl -> case caApply ca rsymX r11 of
                                                                                                                                                            Reveal s11 Refl -> case caApply ca rtrX s11 of
                                                                                                                                                                Reveal ts1 Refl -> case caApply ca ts1 r21 of
                                                                                                                                                                    Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                        Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                            Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                Reveal b2v Refl ->
                                                                                                                                                                                    let e1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                        e2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                        eAll = useS2 ca bf2 r1 r2 ts1 (lSv r1 r2) (useB2 ca rtrX (lT1 r1 r2) (useB2 ca rsymX (lS1 r1 r2) e1)) e2
                                                                                                                                                                                     in satX cr res eAll (htrX s11 r21 (hsymX r11 ex1) ex2)
                                                                                                                                            )
                                                                                                                                            ic
                                                                                                                                            ( \rx eqv0 -> case caApply ca ic rx of
                                                                                                                                                Reveal cr Refl -> MkSomeRel (satT cr rx (lawI rx) eqv0)
                                                                                                                                            )

-- | The test object commutes with @chi'@ and @true@: @chi' . j = true . bang_T@.
rtTestSquare ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (relChi :: x -> RTPred a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX (RTPred a) (OmegaEq a app eqv k s) relChi ->
    RTMorEq
        a
        app
        x
        (RTPred a)
        (RTComp a app k s x x (RTPred a) (RTTestEq a app k s x eqX relChi) relChi)
        (RTComp a app k s x RTUnit (RTPred a) (RTBangRel a x (RTTestEq a app k s x eqX relChi)) (RTTrueRel a app eqv k s))
rtTestSquare k s ca morChi@(MkRTMor _ (MkRTSet satOm _ _ _ _) _ _ _ rSRC hSRC rRelC hRelC rSvC hSvC _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            case rtTestObj k s ca morChi of
                tObj@(MkRTSet satT _ _ _ _) ->
                    let jMor = rtTestInclMor k s ca morChi
                        lhs = compRT k s ca jMor morChi
                        rhs = compRT k s ca (rtBangMor k s ca tObj) (rtTrueMor k s ca)
                     in case rtExL s ca tObj of
                            MkRTExL exLT hExLT -> case mkCompC k s ca exLT pFst of
                                MkCompC leftC lLeftC -> case mkCompC k s ca pFst pFst of
                                    MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                                        MkCompC p12 lP12 -> case mkCompC k s ca rSRC p12 of
                                            MkCompC topC lTopC -> case mkCompC k s ca rRelC p12 of
                                                MkCompC rcA lRcA -> case mkS1C s ca rcA p11 of
                                                    MkS1C rcB lRcB -> case mkS1C s ca rcB topC of
                                                        MkS1C rc2 lRc2 -> case mkCompC k s ca rSvC rc2 of
                                                            MkCompC svA lSvA -> case mkS1C s ca svA pSnd of
                                                                MkS1C rightC lRightC -> case mkFork1C k s ca po leftC rightC of
                                                                    MkFork1C eLR lE1 lE2 ->
                                                                        rtMorEqFromLeft
                                                                            k
                                                                            s
                                                                            ca
                                                                            lhs
                                                                            rhs
                                                                            eLR
                                                                            ( \r (MkRTComp tEq@(MkRTTestEq ex rc1) rc2v) ->
                                                                                case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                            Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                    Reveal r12 Refl -> case caApply ca exLT r1 of
                                                                                                        Reveal exltv Refl -> case caApply ca rSRC r12 of
                                                                                                            Reveal topv Refl -> case caApply ca rRelC r12 of
                                                                                                                Reveal rcA1 Refl -> case caApply ca rcA1 r11 of
                                                                                                                    Reveal rcB1 Refl -> case caApply ca rcB1 topv of
                                                                                                                        Reveal rc2x Refl -> case caApply ca rSvC rc2x of
                                                                                                                            Reveal svA1 Refl -> case caApply ca svA1 r2 of
                                                                                                                                Reveal resOm Refl -> case caApply ca eLR r of
                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                                let eL = useComp ca exLT (lLeftC r) (lFst r)
                                                                                                                                                    e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                    e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                                                    eTop = useComp ca rSRC (lTopC r) e12
                                                                                                                                                    eRc2 = useS1 ca topC r rcB1 (lRc2 r) (useS1 ca p11 r rcA1 (lRcB r) (useComp ca rRelC (lRcA r) e12) e11) eTop
                                                                                                                                                    eR = useS1 ca pSnd r svA1 (lRightC r) (useComp ca rSvC (lSvA r) eRc2) (lSnd r)
                                                                                                                                                    rc1' = hRelC r12 r11 topv rc1 ex (hSRC r12 rc1)
                                                                                                                                                 in MkRTComp
                                                                                                                                                        (MkRTBangRel (satT cr1 exltv (caTrans ca (lE1 r) eL) (hExLT r1 tEq)))
                                                                                                                                                        (MkRTTrueRel (satOm cr2 resOm (caTrans ca (lE2 r) eR) (hSvC rc2x r2 rc1' rc2v)))
                                                                            )

{- | Uniqueness of the characteristic morphism: any morphism @chi' : X -> Omega@
for which @(m, bang_S)@ is a pullback of @true : 1 -> Omega@ (witnessed on the
test object @T@ by a lift @u : T -> S@ with @m . u = j@) satisfies @chi' = chi_m@.
-}
rtChiUnique ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (relM :: sTy -> x -> a -> Type)
        (relChi' :: x -> RTPred a -> a -> Type)
        (relU :: x -> sTy -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTMor a app eqv x eqX (RTPred a) (OmegaEq a app eqv k s) relChi' ->
    RTMorEq
        a
        app
        sTy
        (RTPred a)
        (RTComp a app k s sTy x (RTPred a) relM relChi')
        (RTComp a app k s sTy RTUnit (RTPred a) (RTBangRel a sTy eqS) (RTTrueRel a app eqv k s)) ->
    RTMor a app eqv x (RTTestEq a app k s x eqX relChi') sTy eqS relU ->
    RTMorEq a app x x (RTComp a app k s x sTy x relU relM) (RTTestEq a app k s x eqX relChi') ->
    RTMorEq a app x (RTPred a) relChi' (RTChiRel a app eqv k s sTy x eqX relM)
rtChiUnique
    k
    s
    ca
    morM@(MkRTMor _ (MkRTSet satX rsymX hsymX _ _) satM rSLM hSLM _ _ rRelM hRelM _ _ rTotM hTotM)
    morChi'@(MkRTMor _ _ satC rSLC hSLC _ _ rRelC hRelC _ _ _ _)
    (MkRTMorEq eSq' hSq' _ _)
    (MkRTMor _ _ satU _ _ rSRU hSRU _ _ _ _ rTotU hTotU)
    (MkRTMorEq eMU hMU _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
                let chiM = rtChiMor k s ca morM
                 in -- Forward (2-arg of (r, u)): app (P1 (P2 (eSq' (pair u r)))) u
                    case mkArg21C k ca of
                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                            MkArg22C b2 lb2 -> case mkFork2C k s ca po b2 b1 of
                                MkFork2C pairUR lUR1 lUR2 -> case mkB2C k s ca eSq' pairUR of
                                    MkB2C sq2 lSq2 -> case mkB2C k s ca pSnd sq2 of
                                        MkB2C tr2 lTr2 -> case mkB2C k s ca pFst tr2 of
                                            MkB2C fwdFn lFwdFn -> case mkS2C k s ca fwdFn b2 of
                                                MkS2C fFwd lFFwd ->
                                                    -- Backward (2-arg of (r, u)):
                                                    --   omegaPToTop u = pair ic (k u)
                                                    --   rcTop = rRelC r (rSLC r) (pair ic (k u))
                                                    --   tEq = pair (rSLC r) rcTop
                                                    --   ru = rTotU tEq
                                                    --   rm = rTotM (rSRU ru)
                                                    --   ex' = P1 (eMU (pair ru rm))
                                                    --   out = rRelM rm (rSLM rm) (rsymX ex')
                                                    case mkK2C k ca ic of
                                                        MkK2C kIc2 lKIc2 -> case mkB2C k s ca k b2 of
                                                            MkB2C kU2 lKU2 -> case mkFork2C k s ca po kIc2 kU2 of
                                                                MkFork2C pToTop lPT1 lPT2 -> case mkB2C k s ca rSLC b1 of
                                                                    MkB2C ex2 lEx2 -> case mkB2C k s ca rRelC b1 of
                                                                        MkB2C rcA lRcA -> case mkS2C k s ca rcA ex2 of
                                                                            MkS2C rcB lRcB -> case mkS2C k s ca rcB pToTop of
                                                                                MkS2C rcTop lRcTop -> case mkFork2C k s ca po ex2 rcTop of
                                                                                    MkFork2C tEq2 lTE1 lTE2 ->
                                                                                        -- 1-arg lift on tEq:
                                                                                        case mkCompC k s ca rSRU rTotU of
                                                                                            MkCompC esC lEsC -> case mkCompC k s ca rTotM esC of
                                                                                                MkCompC rmC lRmC -> case mkFork1C k s ca po rTotU rmC of
                                                                                                    MkFork1C muArg lMU1 lMU2 -> case mkCompC k s ca eMU muArg of
                                                                                                        MkCompC jRes lJRes -> case mkCompC k s ca pFst jRes of
                                                                                                            MkCompC ex'C lEx'C -> case mkCompC k s ca rsymX ex'C of
                                                                                                                MkCompC sex'C lSex'C -> case mkCompC k s ca rSLM rmC of
                                                                                                                    MkCompC esmC lEsmC -> case mkCompC k s ca rRelM rmC of
                                                                                                                        MkCompC rmA lRmA -> case mkS1C s ca rmA esmC of
                                                                                                                            MkS1C rmB lRmB -> case mkS1C s ca rmB sex'C of
                                                                                                                                MkS1C cLift lCLift -> case mkB2C k s ca cLift tEq2 of
                                                                                                                                    MkB2C fBwd lFBwd -> case mkFork1C k s ca po fFwd fBwd of
                                                                                                                                        MkFork1C omC lOm1 lOm2 -> case mkFork1C k s ca po rSLC omC of
                                                                                                                                            MkFork1C eLR lE1 lE2 ->
                                                                                                                                                rtMorEqFromLeft
                                                                                                                                                    k
                                                                                                                                                    s
                                                                                                                                                    ca
                                                                                                                                                    morChi'
                                                                                                                                                    chiM
                                                                                                                                                    eLR
                                                                                                                                                    ( \r rc ->
                                                                                                                                                        case kiComb k s ca of
                                                                                                                                                            Reveal ki Refl -> case caApply ca rSLC r of
                                                                                                                                                                Reveal exv Refl -> case caApply ca eLR r of
                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                            Reveal cr2 Refl -> case caApply ca omC r of
                                                                                                                                                                                Reveal omr Refl ->
                                                                                                                                                                                    let eCr2 = lE2 r
                                                                                                                                                                                        omWit =
                                                                                                                                                                                            MkOmegaEq
                                                                                                                                                                                                ( \u (MkSatPred u' euu' (MkImgPred rm)) ->
                                                                                                                                                                                                    case apply2 ca pairUR r u' of
                                                                                                                                                                                                        Reveal pur Refl -> case caApply ca pur k of
                                                                                                                                                                                                            Reveal pur1 Refl -> case caApply ca pur ki of
                                                                                                                                                                                                                Reveal pur2 Refl ->
                                                                                                                                                                                                                    let rm' = satM pur1 u' (caTrans ca (lUR1 r u') (lb2 r u')) rm
                                                                                                                                                                                                                        rc' = satC pur2 r (caTrans ca (lUR2 r u') (lb1 r u')) rc
                                                                                                                                                                                                                     in case hSq' pur (MkRTComp rm' rc') of
                                                                                                                                                                                                                            MkRTComp _ (MkRTTrueRel (MkOmegaEq topToP _)) ->
                                                                                                                                                                                                                                case caApply ca eSq' pur of
                                                                                                                                                                                                                                    Reveal esq Refl -> case caApply ca esq ki of
                                                                                                                                                                                                                                        Reveal esq2 Refl -> case caApply ca esq2 k of
                                                                                                                                                                                                                                            Reveal esq21 Refl -> case caApply ca esq21 u' of
                                                                                                                                                                                                                                                Reveal res Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr21 u of
                                                                                                                                                                                                                                                        Reveal av Refl -> case caApply ca fFwd r of
                                                                                                                                                                                                                                                            Reveal ffr Refl -> case apply2 ca sq2 r u' of
                                                                                                                                                                                                                                                                Reveal sq2v Refl -> case apply2 ca tr2 r u' of
                                                                                                                                                                                                                                                                    Reveal tr2v Refl ->
                                                                                                                                                                                                                                                                        let e1 = caTrans ca (p1Eq k ca cr2 omr eCr2) (lOm1 r)
                                                                                                                                                                                                                                                                            e2 = caTrans ca (caAppL ca u e1) (caAppR ca ffr euu')
                                                                                                                                                                                                                                                                            eTr = caTrans ca (lTr2 r u') (useP2Of k s ca sq2v esq (lSnd sq2v) (lSq2 r u'))
                                                                                                                                                                                                                                                                            eFn = caTrans ca (lFwdFn r u') (useP1Of k ca tr2v esq2 (lFst tr2v) eTr)
                                                                                                                                                                                                                                                                            e3 = useS2 ca b2 r u' esq21 (lFFwd r u') eFn (lb2 r u')
                                                                                                                                                                                                                                                                         in satPredSat ca av res (caTrans ca e2 e3) (topToP u' (satPredIntro ca u' MkTopPred))
                                                                                                                                                                                                )
                                                                                                                                                                                                ( \u pu ->
                                                                                                                                                                                                    case apply2 ca pToTop r u of
                                                                                                                                                                                                        Reveal pt Refl ->
                                                                                                                                                                                                            case caApply ca rRelC r of
                                                                                                                                                                                                                Reveal rcA1 Refl -> case caApply ca rcA1 exv of
                                                                                                                                                                                                                    Reveal rcB1 Refl -> case caApply ca rcB1 pt of
                                                                                                                                                                                                                        Reveal rctv Refl -> case apply2 ca tEq2 r u of
                                                                                                                                                                                                                            Reveal teq Refl -> case caApply ca teq k of
                                                                                                                                                                                                                                Reveal teq1 Refl -> case caApply ca teq ki of
                                                                                                                                                                                                                                    Reveal teq2 Refl ->
                                                                                                                                                                                                                                        let eEx2 = useB2 ca rSLC (lEx2 r u) (lb1 r u)
                                                                                                                                                                                                                                            eRcT = useS2 ca pToTop r u rcB1 (lRcTop r u) (useS2 ca ex2 r u rcA1 (lRcB r u) (useB2 ca rRelC (lRcA r u) (lb1 r u)) eEx2) (caRefl ca pt)
                                                                                                                                                                                                                                            ex0 = hSLC r rc
                                                                                                                                                                                                                                            tWit =
                                                                                                                                                                                                                                                MkRTTestEq
                                                                                                                                                                                                                                                    (satX teq1 exv (caTrans ca (lTE1 r u) eEx2) ex0)
                                                                                                                                                                                                                                                    ( satC
                                                                                                                                                                                                                                                        teq2
                                                                                                                                                                                                                                                        rctv
                                                                                                                                                                                                                                                        (caTrans ca (lTE2 r u) eRcT)
                                                                                                                                                                                                                                                        ( hRelC
                                                                                                                                                                                                                                                            r
                                                                                                                                                                                                                                                            exv
                                                                                                                                                                                                                                                            pt
                                                                                                                                                                                                                                                            rc
                                                                                                                                                                                                                                                            ex0
                                                                                                                                                                                                                                                            ( MkOmegaEq
                                                                                                                                                                                                                                                                ( \w _ -> case caApply ca pt k of
                                                                                                                                                                                                                                                                    Reveal pt1 Refl -> case caApply ca pt1 w of
                                                                                                                                                                                                                                                                        Reveal _ Refl ->
                                                                                                                                                                                                                                                                            let e1 = caTrans ca (lPT1 r u) (lKIc2 r u)
                                                                                                                                                                                                                                                                             in MkSatPred w (caTrans ca (caAppL ca w e1) (lawI w)) MkTopPred
                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                                ( \w _ -> case caApply ca pt ki of
                                                                                                                                                                                                                                                                    Reveal pt2 Refl -> case caApply ca pt2 w of
                                                                                                                                                                                                                                                                        Reveal av Refl ->
                                                                                                                                                                                                                                                                            let e1 = caTrans ca (lPT2 r u) (useB2 ca k (lKU2 r u) (lb2 r u))
                                                                                                                                                                                                                                                                             in satPredSat ca av u (caTrans ca (caAppL ca w e1) (caK ca @w u)) pu
                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                            )
                                                                                                                                                                                                                                                        )
                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                                         in case hTotU teq tWit of
                                                                                                                                                                                                                                                MkSomeRel ru -> case caApply ca rTotU teq of
                                                                                                                                                                                                                                                    Reveal rtu Refl -> case caApply ca rSRU rtu of
                                                                                                                                                                                                                                                        Reveal esv Refl -> case hTotM esv (hSRU rtu ru) of
                                                                                                                                                                                                                                                            MkSomeRel rm -> case caApply ca rTotM esv of
                                                                                                                                                                                                                                                                Reveal rtm Refl -> case caApply ca muArg teq of
                                                                                                                                                                                                                                                                    Reveal mua Refl -> case caApply ca mua k of
                                                                                                                                                                                                                                                                        Reveal mua1 Refl -> case caApply ca mua ki of
                                                                                                                                                                                                                                                                            Reveal mua2 Refl ->
                                                                                                                                                                                                                                                                                let ru' = satU mua1 rtu (lMU1 teq) ru
                                                                                                                                                                                                                                                                                    rm' = satM mua2 rtm (caTrans ca (lMU2 teq) (useComp ca rTotM (lRmC teq) (lEsC teq))) rm
                                                                                                                                                                                                                                                                                 in case hMU mua (MkRTComp ru' rm') of
                                                                                                                                                                                                                                                                                        MkRTTestEq ex' _ -> case caApply ca eMU mua of
                                                                                                                                                                                                                                                                                            Reveal emu Refl -> case caApply ca emu k of
                                                                                                                                                                                                                                                                                                Reveal emu1 Refl -> case caApply ca rsymX emu1 of
                                                                                                                                                                                                                                                                                                    Reveal semu Refl -> case caApply ca rSLM rtm of
                                                                                                                                                                                                                                                                                                        Reveal esm Refl -> case caApply ca rRelM rtm of
                                                                                                                                                                                                                                                                                                            Reveal rmA1 Refl -> case caApply ca rmA1 esm of
                                                                                                                                                                                                                                                                                                                Reveal rmB1 Refl -> case caApply ca rmB1 semu of
                                                                                                                                                                                                                                                                                                                    Reveal resM Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                                                                        Reveal cr22 Refl -> case caApply ca cr22 u of
                                                                                                                                                                                                                                                                                                                            Reveal _ Refl -> case caApply ca jRes teq of
                                                                                                                                                                                                                                                                                                                                Reveal jrv Refl ->
                                                                                                                                                                                                                                                                                                                                    let eRm = useComp ca rTotM (lRmC teq) (lEsC teq)
                                                                                                                                                                                                                                                                                                                                        eEx' = caTrans ca (lEx'C teq) (useP1Of k ca jrv emu (lFst jrv) (lJRes teq))
                                                                                                                                                                                                                                                                                                                                        eSex' = useComp ca rsymX (lSex'C teq) eEx'
                                                                                                                                                                                                                                                                                                                                        eEsm = useComp ca rSLM (lEsmC teq) eRm
                                                                                                                                                                                                                                                                                                                                        eLift = useS1 ca sex'C teq rmB1 (lCLift teq) (useS1 ca esmC teq rmA1 (lRmB teq) (useComp ca rRelM (lRmA teq) eRm) eEsm) eSex'
                                                                                                                                                                                                                                                                                                                                        e1 = caTrans ca (p2Eq k s ca cr2 omr eCr2) (lOm2 r)
                                                                                                                                                                                                                                                                                                                                        eAll = caTrans ca (caAppL ca u e1) (useB2 ca cLift (lFBwd r u) (caRefl ca teq))
                                                                                                                                                                                                                                                                                                                                     in MkSatPred resM (caTrans ca eAll eLift) (MkImgPred (hRelM rtm esm semu rm (hSLM rtm rm) (hsymX emu1 ex')))
                                                                                                                                                                                                )
                                                                                                                                                                                     in MkRTChiRel (satX cr1 exv (lE1 r) (hSLC r rc)) omWit
                                                                                                                                                    )

-- ---------------------------------------------------------------------------
-- 2. Exponentials Y^X and power objects P(X) = Omega^X
-- ---------------------------------------------------------------------------

-- | Realizer witness that @f :: RTRel a x y@ is a functional relation @X -> Y@.
type RTExpFun ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    RTRel a x y ->
    a ->
    Type
data RTExpFun a app eqv k s x y eqX eqY f r where
    MkRTExpFun ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (f :: RTRel a x y)
            (r :: a).
        (forall {v :: x} {w :: y}. foreach (rf :: a) -> SatPred a eqv (f v w) rf -> eqX v v (app (P1 app k r) rf)) ->
        (forall {v :: x} {w :: y}. foreach (rf :: a) -> SatPred a eqv (f v w) rf -> eqY w w (app (P1 app k (P2 app k s r)) rf)) ->
        ( forall {v1 :: x} {v2 :: x} {w1 :: y} {w2 :: y}.
          foreach (rf :: a) (rx :: a) (ry :: a) ->
          SatPred a eqv (f v1 w1) rf ->
          eqX v1 v2 rx ->
          eqY w1 w2 ry ->
          SatPred a eqv (f v2 w2) (app (app (app (P1 app k (P2 app k s (P2 app k s r))) rf) rx) ry)
        ) ->
        ( forall {v :: x} {w1 :: y} {w2 :: y}.
          foreach (r1 :: a) (r2 :: a) ->
          SatPred a eqv (f v w1) r1 ->
          SatPred a eqv (f v w2) r2 ->
          eqY w1 w2 (app (app (P1 app k (P2 app k s (P2 app k s (P2 app k s r)))) r1) r2)
        ) ->
        ( forall {v :: x}.
          foreach (rx :: a) ->
          eqX v v rx ->
          SomeSatRel a eqv x y f v (app (P2 app k s (P2 app k s (P2 app k s (P2 app k s r)))) rx)
        ) ->
        RTExpFun a app eqv k s x y eqX eqY f r

-- | Saturation of 'RTExpFun'.
rtExpFunSat ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (f :: RTRel a x y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    foreach (r1 :: a) (r2 :: a) ->
    eqv r1 r2 ->
    RTExpFun a app eqv k s x y eqX eqY f r2 ->
    RTExpFun a app eqv k s x y eqX eqY f r1
rtExpFunSat k s ca (MkRTSet satX _ _ _ _) (MkRTSet satY _ _ _ _) r1 r2 e12 (MkRTExpFun hSL hSR hRel hSv hTot) =
    case kiComb k s ca of
        Reveal ki Refl -> case caApply ca r1 k of
            Reveal r11 Refl -> case caApply ca r2 k of
                Reveal r21 Refl -> case caApply ca r1 ki of
                    Reveal r12 Refl -> case caApply ca r2 ki of
                        Reveal r22 Refl -> case caApply ca r12 k of
                            Reveal r121 Refl -> case caApply ca r22 k of
                                Reveal r221 Refl -> case caApply ca r12 ki of
                                    Reveal r122 Refl -> case caApply ca r22 ki of
                                        Reveal r222 Refl -> case caApply ca r122 k of
                                            Reveal r1221 Refl -> case caApply ca r222 k of
                                                Reveal r2221 Refl -> case caApply ca r122 ki of
                                                    Reveal r1222 Refl -> case caApply ca r222 ki of
                                                        Reveal r2222 Refl -> case caApply ca r1222 k of
                                                            Reveal r12221 Refl -> case caApply ca r2222 k of
                                                                Reveal r22221 Refl -> case caApply ca r1222 ki of
                                                                    Reveal r12222 Refl -> case caApply ca r2222 ki of
                                                                        Reveal r22222 Refl ->
                                                                            let e1 = p1Eq k ca r1 r2 e12
                                                                                e2 = p2Eq k s ca r1 r2 e12
                                                                                e21 = p1Eq k ca r12 r22 e2
                                                                                e22 = p2Eq k s ca r12 r22 e2
                                                                                e221 = p1Eq k ca r122 r222 e22
                                                                                e222 = p2Eq k s ca r122 r222 e22
                                                                                e2221 = p1Eq k ca r1222 r2222 e222
                                                                                e2222 = p2Eq k s ca r1222 r2222 e222
                                                                             in MkRTExpFun
                                                                                    ( \rf sp -> case caApply ca r11 rf of
                                                                                        Reveal a1 Refl -> case caApply ca r21 rf of
                                                                                            Reveal a2 Refl -> satX a1 a2 (caAppL ca rf e1) (hSL rf sp)
                                                                                    )
                                                                                    ( \rf sp -> case caApply ca r121 rf of
                                                                                        Reveal a1 Refl -> case caApply ca r221 rf of
                                                                                            Reveal a2 Refl -> satY a1 a2 (caAppL ca rf e21) (hSR rf sp)
                                                                                    )
                                                                                    ( \rf rx ry sp ex ey -> case apply2 ca r1221 rf rx of
                                                                                        Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                            Reveal a1 Refl -> case apply2 ca r2221 rf rx of
                                                                                                Reveal a22 Refl -> case caApply ca a22 ry of
                                                                                                    Reveal a2 Refl ->
                                                                                                        satPredSat ca a1 a2 (caAppL ca ry (caAppL ca rx (caAppL ca rf e221))) (hRel rf rx ry sp ex ey)
                                                                                    )
                                                                                    ( \u1 u2 sp1 sp2 -> case apply2 ca r12221 u1 u2 of
                                                                                        Reveal a1 Refl -> case apply2 ca r22221 u1 u2 of
                                                                                            Reveal a2 Refl -> satY a1 a2 (caAppL ca u2 (caAppL ca u1 e2221)) (hSv u1 u2 sp1 sp2)
                                                                                    )
                                                                                    ( \rx ex -> case hTot rx ex of
                                                                                        MkSomeSatRel sp -> case caApply ca r12222 rx of
                                                                                            Reveal a1 Refl -> case caApply ca r22222 rx of
                                                                                                Reveal a2 Refl -> MkSomeSatRel (satPredSat ca a1 a2 (caAppL ca rx e2222) sp)
                                                                                    )

-- | Partial equivalence relation on the exponential object @Y^X@.
type RTExpEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    RTRel a x y ->
    RTRel a x y ->
    a ->
    Type
data RTExpEq a app eqv k s x y eqX eqY f g r where
    MkRTExpEq ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (f :: RTRel a x y)
            (g :: RTRel a x y)
            (r :: a).
        RTExpFun a app eqv k s x y eqX eqY f (P1 app k r) ->
        RTExpFun a app eqv k s x y eqX eqY g (P1 app k (P2 app k s r)) ->
        (forall {v :: x} {w :: y}. foreach (u :: a) -> SatPred a eqv (f v w) u -> SatPred a eqv (g v w) (app (P1 app k (P2 app k s (P2 app k s r))) u)) ->
        (forall {v :: x} {w :: y}. foreach (u :: a) -> SatPred a eqv (g v w) u -> SatPred a eqv (f v w) (app (P2 app k s (P2 app k s (P2 app k s r))) u)) ->
        RTExpEq a app eqv k s x y eqX eqY f g r

-- | Saturation of 'RTExpEq'.
rtExpEqSat ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (f :: RTRel a x y) (g :: RTRel a x y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    foreach (r1 :: a) (r2 :: a) ->
    eqv r1 r2 ->
    RTExpEq a app eqv k s x y eqX eqY f g r2 ->
    RTExpEq a app eqv k s x y eqX eqY f g r1
rtExpEqSat k s ca setX setY r1 r2 e12 (MkRTExpEq funF funG hLR hRL) =
    case kiComb k s ca of
        Reveal ki Refl -> case caApply ca r1 k of
            Reveal r11 Refl -> case caApply ca r2 k of
                Reveal r21 Refl -> case caApply ca r1 ki of
                    Reveal r12 Refl -> case caApply ca r2 ki of
                        Reveal r22 Refl -> case caApply ca r12 k of
                            Reveal r121 Refl -> case caApply ca r22 k of
                                Reveal r221 Refl -> case caApply ca r12 ki of
                                    Reveal r122 Refl -> case caApply ca r22 ki of
                                        Reveal r222 Refl -> case caApply ca r122 k of
                                            Reveal r1221 Refl -> case caApply ca r222 k of
                                                Reveal r2221 Refl -> case caApply ca r122 ki of
                                                    Reveal r1222 Refl -> case caApply ca r222 ki of
                                                        Reveal r2222 Refl ->
                                                            let e1 = p1Eq k ca r1 r2 e12
                                                                e2 = p2Eq k s ca r1 r2 e12
                                                                e21 = p1Eq k ca r12 r22 e2
                                                                e22 = p2Eq k s ca r12 r22 e2
                                                                e221 = p1Eq k ca r122 r222 e22
                                                                e222 = p2Eq k s ca r122 r222 e22
                                                             in MkRTExpEq
                                                                    (rtExpFunSat k s ca setX setY r11 r21 e1 funF)
                                                                    (rtExpFunSat k s ca setX setY r121 r221 e21 funG)
                                                                    ( \u sp -> case caApply ca r1221 u of
                                                                        Reveal a1 Refl -> case caApply ca r2221 u of
                                                                            Reveal a2 Refl -> satPredSat ca a1 a2 (caAppL ca u e221) (hLR u sp)
                                                                    )
                                                                    ( \u sp -> case caApply ca r1222 u of
                                                                        Reveal a1 Refl -> case caApply ca r2222 u of
                                                                            Reveal a2 Refl -> satPredSat ca a1 a2 (caAppL ca u e222) (hRL u sp)
                                                                    )

-- | Build reflexive 'RTExpEq' witness from 'RTExpFun'.
rtExpEqRefl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (f :: RTRel a x y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    foreach (ic :: a) (pp :: a) (rf :: a) ->
    (foreach (u :: a) -> eqv (app ic u) u) ->
    (foreach (u :: a) (v :: a) -> eqv (P1 app k (app (app pp u) v)) u) ->
    (foreach (u :: a) (v :: a) -> eqv (P2 app k s (app (app pp u) v)) v) ->
    RTExpFun a app eqv k s x y eqX eqY f rf ->
    RTExpEq a app eqv k s x y eqX eqY f f (app (app pp rf) (app (app pp rf) (app (app pp ic) ic)))
rtExpEqRefl k s ca setX setY ic pp rf lawI p1L p2L funF =
    case kiComb k s ca of
        Reveal ki Refl -> case apply2 ca pp ic ic of
            Reveal pii Refl -> case apply2 ca pp rf pii of
                Reveal p2v Refl -> case apply2 ca pp rf p2v of
                    Reveal pv Refl -> case caApply ca pv k of
                        Reveal pv1 Refl -> case caApply ca pv ki of
                            Reveal pv2 Refl -> case caApply ca pv2 k of
                                Reveal pv21 Refl -> case caApply ca pv2 ki of
                                    Reveal pv22 Refl -> case caApply ca pv22 k of
                                        Reveal pv221 Refl -> case caApply ca pv22 ki of
                                            Reveal pv222 Refl ->
                                                let e2 = p2L rf p2v
                                                    e21 = caTrans ca (p1Eq k ca pv2 p2v e2) (p1L rf pii)
                                                    e22 = caTrans ca (p2Eq k s ca pv2 p2v e2) (p2L rf pii)
                                                 in MkRTExpEq
                                                        (rtExpFunSat k s ca setX setY pv1 rf (p1L rf p2v) funF)
                                                        (rtExpFunSat k s ca setX setY pv21 rf e21 funF)
                                                        ( \u sp -> case caApply ca pv221 u of
                                                            Reveal av Refl -> satPredSat ca av u (caTrans ca (caAppL ca u (caTrans ca (p1Eq k ca pv22 pii e22) (p1L ic ic))) (lawI u)) sp
                                                        )
                                                        ( \u sp -> case caApply ca pv222 u of
                                                            Reveal av Refl -> satPredSat ca av u (caTrans ca (caAppL ca u (caTrans ca (p2Eq k s ca pv22 pii e22) (p2L ic ic))) (lawI u)) sp
                                                        )

-- | Exponential object @Y^X@ in @RT(A)@.
rtExpObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTSet a app eqv (RTRel a x y) (RTExpEq a app eqv k s x y eqX eqY)
rtExpObj k s ca setX setY =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            case bOpComb k s ca of
                Reveal bo Refl ->
                    -- sym: (P1 (P2 r), (P1 r, (P2 (P2 (P2 r)), P1 (P2 (P2 r)))))
                    case mkCompC k s ca pFst pSnd of
                        MkCompC p21 lP21 -> case mkCompC k s ca pSnd pSnd of
                            MkCompC p22 lP22 -> case mkCompC k s ca pFst p22 of
                                MkCompC p221 lP221 -> case mkCompC k s ca pSnd p22 of
                                    MkCompC p222 lP222 -> case mkFork1C k s ca po p222 p221 of
                                        MkFork1C swEq lSw1 lSw2 -> case mkFork1C k s ca po pFst swEq of
                                            MkFork1C symR lSR1 lSR2 -> case mkFork1C k s ca po p21 symR of
                                                MkFork1C rsym lSym1 lSym2 ->
                                                    -- trans: (P1 r1, (P1 (P2 r2), (bo (p221 r2) (p221 r1), bo (p222 r1) (p222 r2))))
                                                    case mkArg21C k ca of
                                                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                            MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                MkB2C bf1 lBf1 -> case mkB2C k s ca p21 b2 of
                                                                    MkB2C b221 lB221 -> case mkB2C k s ca p221 b1 of
                                                                        MkB2C e1LR lE1LR -> case mkB2C k s ca p221 b2 of
                                                                            MkB2C e2LR lE2LR -> case mkB2C k s ca p222 b1 of
                                                                                MkB2C e1RL lE1RL -> case mkB2C k s ca p222 b2 of
                                                                                    MkB2C e2RL lE2RL -> case mkB2C k s ca bo e2LR of
                                                                                        MkB2C boF lBoF -> case mkS2C k s ca boF e1LR of
                                                                                            MkS2C cLR lCLR -> case mkB2C k s ca bo e1RL of
                                                                                                MkB2C boB lBoB -> case mkS2C k s ca boB e2RL of
                                                                                                    MkS2C cRL lCRL -> case mkFork2C k s ca po cLR cRL of
                                                                                                        MkFork2C cEq lCE1 lCE2 -> case mkFork2C k s ca po b221 cEq of
                                                                                                            MkFork2C trR lTR1 lTR2 -> case mkFork2C k s ca po bf1 trR of
                                                                                                                MkFork2C rtr lTr1 lTr2 ->
                                                                                                                    MkRTSet
                                                                                                                        (\r1 r2 e12 eq -> rtExpEqSat k s ca setX setY r1 r2 e12 eq)
                                                                                                                        rsym
                                                                                                                        ( \r (MkRTExpEq funF funG hLR hRL) -> case kiComb k s ca of
                                                                                                                            Reveal ki Refl -> case caApply ca r k of
                                                                                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                    Reveal r2 Refl -> case caApply ca r2 k of
                                                                                                                                        Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                            Reveal r22 Refl -> case caApply ca r22 k of
                                                                                                                                                Reveal r221 Refl -> case caApply ca r22 ki of
                                                                                                                                                    Reveal r222 Refl -> case caApply ca rsym r of
                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                        Reveal cr22 Refl -> case caApply ca cr22 k of
                                                                                                                                                                            Reveal cr221 Refl -> case caApply ca cr22 ki of
                                                                                                                                                                                Reveal cr222 Refl -> case caApply ca symR r of
                                                                                                                                                                                    Reveal srr Refl -> case caApply ca swEq r of
                                                                                                                                                                                        Reveal swr Refl -> case caApply ca p22 r of
                                                                                                                                                                                            Reveal p22r Refl ->
                                                                                                                                                                                                let e21 = caTrans ca (useComp ca pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                                                                                                                                    e22 = caTrans ca (useComp ca pSnd (lP22 r) (lSnd r)) (lSnd r2)
                                                                                                                                                                                                    e221 = caTrans ca (lP221 r) (useP1Of k ca p22r r22 (lFst p22r) e22)
                                                                                                                                                                                                    e222 = caTrans ca (lP222 r) (useP2Of k s ca p22r r22 (lSnd p22r) e22)
                                                                                                                                                                                                    eCr2 = lSym2 r
                                                                                                                                                                                                    eCr22 = caTrans ca (p2Eq k s ca cr2 srr eCr2) (lSR2 r)
                                                                                                                                                                                                 in MkRTExpEq
                                                                                                                                                                                                        (rtExpFunSat k s ca setX setY cr1 r21 (caTrans ca (lSym1 r) e21) funG)
                                                                                                                                                                                                        (rtExpFunSat k s ca setX setY cr21 r1 (caTrans ca (p1Eq k ca cr2 srr eCr2) (caTrans ca (lSR1 r) (lFst r))) funF)
                                                                                                                                                                                                        ( \u sp -> case caApply ca cr221 u of
                                                                                                                                                                                                            Reveal av Refl -> case caApply ca r222 u of
                                                                                                                                                                                                                Reveal bv Refl ->
                                                                                                                                                                                                                    satPredSat ca av bv (caAppL ca u (caTrans ca (p1Eq k ca cr22 swr eCr22) (caTrans ca (lSw1 r) e222))) (hRL u sp)
                                                                                                                                                                                                        )
                                                                                                                                                                                                        ( \u sp -> case caApply ca cr222 u of
                                                                                                                                                                                                            Reveal av Refl -> case caApply ca r221 u of
                                                                                                                                                                                                                Reveal bv Refl ->
                                                                                                                                                                                                                    satPredSat ca av bv (caAppL ca u (caTrans ca (p2Eq k s ca cr22 swr eCr22) (caTrans ca (lSw2 r) e221))) (hLR u sp)
                                                                                                                                                                                                        )
                                                                                                                        )
                                                                                                                        rtr
                                                                                                                        ( \r1 r2 (MkRTExpEq funF _ hLR1 hRL1) (MkRTExpEq _ funH hLR2 hRL2) -> case kiComb k s ca of
                                                                                                                            Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                    Reveal r12 Refl -> case caApply ca r12 ki of
                                                                                                                                        Reveal r122 Refl -> case caApply ca r122 k of
                                                                                                                                            Reveal r1221 Refl -> case caApply ca r122 ki of
                                                                                                                                                Reveal r1222 Refl -> case caApply ca r2 ki of
                                                                                                                                                    Reveal r22 Refl -> case caApply ca r22 k of
                                                                                                                                                        Reveal r221 Refl -> case caApply ca r22 ki of
                                                                                                                                                            Reveal r222 Refl -> case caApply ca r222 k of
                                                                                                                                                                Reveal r2221 Refl -> case caApply ca r222 ki of
                                                                                                                                                                    Reveal r2222 Refl -> case apply2 ca rtr r1 r2 of
                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                        Reveal cr22 Refl -> case caApply ca cr22 k of
                                                                                                                                                                                            Reveal cr221 Refl -> case caApply ca cr22 ki of
                                                                                                                                                                                                Reveal cr222 Refl -> case apply2 ca trR r1 r2 of
                                                                                                                                                                                                    Reveal trv Refl -> case apply2 ca cEq r1 r2 of
                                                                                                                                                                                                        Reveal ceqv Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                            Reveal b1v Refl -> case caApply ca p22 r1 of
                                                                                                                                                                                                                Reveal p22r1 Refl -> case caApply ca p22 r2 of
                                                                                                                                                                                                                    Reveal p22r2 Refl -> case caApply ca bo r2221 of
                                                                                                                                                                                                                        Reveal bor2 Refl -> case caApply ca bo r1222 of
                                                                                                                                                                                                                            Reveal bor1 Refl ->
                                                                                                                                                                                                                                let e122 = caTrans ca (useComp ca pSnd (lP22 r1) (lSnd r1)) (lSnd r12)
                                                                                                                                                                                                                                    e222 = caTrans ca (useComp ca pSnd (lP22 r2) (lSnd r2)) (lSnd r22)
                                                                                                                                                                                                                                    e221' = caTrans ca (useComp ca pFst (lP21 r2) (lSnd r2)) (lFst r22)
                                                                                                                                                                                                                                    e1221 = caTrans ca (lP221 r1) (useP1Of k ca p22r1 r122 (lFst p22r1) e122)
                                                                                                                                                                                                                                    e1222 = caTrans ca (lP222 r1) (useP2Of k s ca p22r1 r122 (lSnd p22r1) e122)
                                                                                                                                                                                                                                    e2221 = caTrans ca (lP221 r2) (useP1Of k ca p22r2 r222 (lFst p22r2) e222)
                                                                                                                                                                                                                                    e2222 = caTrans ca (lP222 r2) (useP2Of k s ca p22r2 r222 (lSnd p22r2) e222)
                                                                                                                                                                                                                                    eBf1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                    eB221 = caTrans ca (useB2 ca p21 (lB221 r1 r2) (lb2 r1 r2)) e221'
                                                                                                                                                                                                                                    e1LR' = caTrans ca (useB2 ca p221 (lE1LR r1 r2) (lb1 r1 r2)) e1221
                                                                                                                                                                                                                                    e2LR' = caTrans ca (useB2 ca p221 (lE2LR r1 r2) (lb2 r1 r2)) e2221
                                                                                                                                                                                                                                    e1RL' = caTrans ca (useB2 ca p222 (lE1RL r1 r2) (lb1 r1 r2)) e1222
                                                                                                                                                                                                                                    e2RL' = caTrans ca (useB2 ca p222 (lE2RL r1 r2) (lb2 r1 r2)) e2222
                                                                                                                                                                                                                                    eCr2 = lTr2 r1 r2
                                                                                                                                                                                                                                    eCr22 = caTrans ca (p2Eq k s ca cr2 trv eCr2) (lTR2 r1 r2)
                                                                                                                                                                                                                                 in MkRTExpEq
                                                                                                                                                                                                                                        (rtExpFunSat k s ca setX setY cr1 r11 (caTrans ca (lTr1 r1 r2) eBf1) funF)
                                                                                                                                                                                                                                        (rtExpFunSat k s ca setX setY cr21 r221 (caTrans ca (p1Eq k ca cr2 trv eCr2) (caTrans ca (lTR1 r1 r2) eB221)) funH)
                                                                                                                                                                                                                                        ( \u sp -> case caApply ca cr221 u of
                                                                                                                                                                                                                                            Reveal av Refl -> case caApply ca r1221 u of
                                                                                                                                                                                                                                                Reveal mid Refl -> case caApply ca r2221 mid of
                                                                                                                                                                                                                                                    Reveal bv Refl ->
                                                                                                                                                                                                                                                        let eCLR = useS2 ca e1LR r1 r2 bor2 (lCLR r1 r2) (useB2 ca bo (lBoF r1 r2) e2LR') e1LR'
                                                                                                                                                                                                                                                            eAll = caTrans ca (caAppL ca u (caTrans ca (p1Eq k ca cr22 ceqv eCr22) (caTrans ca (lCE1 r1 r2) eCLR))) (bOpCombLaw k s ca r2221 r1221 u)
                                                                                                                                                                                                                                                         in satPredSat ca av bv eAll (hLR2 mid (hLR1 u sp))
                                                                                                                                                                                                                                        )
                                                                                                                                                                                                                                        ( \u sp -> case caApply ca cr222 u of
                                                                                                                                                                                                                                            Reveal av Refl -> case caApply ca r2222 u of
                                                                                                                                                                                                                                                Reveal mid Refl -> case caApply ca r1222 mid of
                                                                                                                                                                                                                                                    Reveal bv Refl ->
                                                                                                                                                                                                                                                        let eCRL = useS2 ca e2RL r1 r2 bor1 (lCRL r1 r2) (useB2 ca bo (lBoB r1 r2) e1RL') e2RL'
                                                                                                                                                                                                                                                            eAll = caTrans ca (caAppL ca u (caTrans ca (p2Eq k s ca cr22 ceqv eCr22) (caTrans ca (lCE2 r1 r2) eCRL))) (bOpCombLaw k s ca r1222 r2222 u)
                                                                                                                                                                                                                                                         in satPredSat ca av bv eAll (hRL1 mid (hRL2 u sp))
                                                                                                                                                                                                                                        )
                                                                                                                        )

-- | Evaluation morphism relation @eval : Y^X x X -> Y@ (uniform in @p@ so strictly positive).
type RTEvalRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    RTPair (RTRel a x y) x ->
    y ->
    a ->
    Type
data RTEvalRel a app eqv k s x y eqX eqY p w r where
    MkRTEvalRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (p :: RTPair (RTRel a x y) x)
            (w :: y)
            (r :: a).
        RTProdEq a app k s (RTRel a x y) x (RTExpEq a app eqv k s x y eqX eqY) eqX p p (P1 app k r) ->
        SatPred a eqv (PairFst p (PairSnd p) w) (P2 app k s r) ->
        RTEvalRel a app eqv k s x y eqX eqY p w r

-- | Evaluation morphism @eval : Y^X x X -> Y@.
rtEvalMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTMor
        a
        app
        eqv
        (RTPair (RTRel a x y) x)
        (RTProdEq a app k s (RTRel a x y) x (RTExpEq a app eqv k s x y eqX eqY) eqX)
        y
        eqY
        (RTEvalRel a app eqv k s x y eqX eqY)
rtEvalMor k s ca setX@(MkRTSet _ _ _ _ _) setY@(MkRTSet satY _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let expObj = rtExpObj k s ca setX setY
             in case rtProdObj k s ca expObj setX of
                    prodObj@(MkRTSet satProd _ _ _ _) ->
                        case rtExR k s ca prodObj of
                            MkRTExR exRProd hExRProd ->
                                -- Projections into RTExpFun inside P1 (P1 r):
                                --   fFun r = P1 (P1 (P1 r))
                                --   fSR r  = P1 (P2 (fFun r))
                                --   fRel r = P1 (P2 (P2 (fFun r)))
                                --   fSv r  = P1 (P2 (P2 (P2 (fFun r))))
                                --   fTot r = P2 (P2 (P2 (P2 (fFun r))))
                                case mkCompC k s ca pFst pFst of
                                    MkCompC p11 lP11 -> case mkCompC k s ca pFst p11 of
                                        MkCompC fFunC lFFun -> case mkCompC k s ca pSnd fFunC of
                                            MkCompC f2 lF2 -> case mkCompC k s ca pFst f2 of
                                                MkCompC fSR lFSR -> case mkCompC k s ca pSnd f2 of
                                                    MkCompC f22 lF22 -> case mkCompC k s ca pFst f22 of
                                                        MkCompC fRel lFRel -> case mkCompC k s ca pSnd f22 of
                                                            MkCompC f222 lF222 -> case mkCompC k s ca pFst f222 of
                                                                MkCompC fSv lFSv -> case mkS1C s ca fSR pSnd of
                                                                    MkS1C rStrictR lStrictR ->
                                                                        -- Projections into RTExpFun inside P1 rx (for rTot):
                                                                        case mkCompC k s ca pSnd p11 of
                                                                            MkCompC t2 lT2 -> case mkCompC k s ca pSnd t2 of
                                                                                MkCompC t22 lT22 -> case mkCompC k s ca pSnd t22 of
                                                                                    MkCompC t222 lT222 -> case mkCompC k s ca pSnd t222 of
                                                                                        MkCompC tTot lTTot -> case mkS1C s ca tTot pSnd of
                                                                                            MkS1C spTot lSpTot ->
                                                                                                case mkPairOps k s ca of
                                                                                                    po2@(MkPairOps ic2 lawI2 _ _ _ _ _ _ _) ->
                                                                                                        case mkFork1C k s ca po2 ic2 spTot of
                                                                                                            MkFork1C rTot lTot1 lTot2 ->
                                                                                                                -- rRel rf rx ry:
                                                                                                                --   left = exRProd rx
                                                                                                                --   sp1 = fRel rf (P2 rf) (P2 rx) ry
                                                                                                                --   eLR = P1 (P2 (P2 (P1 rx)))
                                                                                                                --   right = eLR sp1
                                                                                                                case mkCompC k s ca pSnd pFst of
                                                                                                                    MkCompC p12 lP12 -> case mkCompC k s ca pSnd p12 of
                                                                                                                        MkCompC p122 lP122 -> case mkCompC k s ca pFst p122 of
                                                                                                                            MkCompC eLRofX lELRofX ->
                                                                                                                                case mkArg31C k s ca of
                                                                                                                                    MkArg31C a1 l1 -> case mkArg32C k ca of
                                                                                                                                        MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                                                                                                            MkArg33C a3 l3 -> case mkB3C k s ca exRProd a2 of
                                                                                                                                                MkB3C leftC lLeftC -> case mkB3C k s ca fRel a1 of
                                                                                                                                                    MkB3C frA lFrA -> case mkB3C k s ca pSnd a1 of
                                                                                                                                                        MkB3C ps1 lPs1 -> case mkB3C k s ca pSnd a2 of
                                                                                                                                                            MkB3C ps2 lPs2 -> case mkS3C k s ca frA ps1 of
                                                                                                                                                                MkS3C frB lFrB -> case mkS3C k s ca frB ps2 of
                                                                                                                                                                    MkS3C frC lFrC -> case mkS3C k s ca frC a3 of
                                                                                                                                                                        MkS3C sp1C lSp1C -> case mkB3C k s ca eLRofX a2 of
                                                                                                                                                                            MkB3C elrC lElrC -> case mkS3C k s ca elrC sp1C of
                                                                                                                                                                                MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                                                                                                    MkFork3C rRel lRel1 lRel2 ->
                                                                                                                                                                                        -- rSv r1 r2 = fSv r1 (P2 r1) (P2 r2)
                                                                                                                                                                                        case mkArg21C k ca of
                                                                                                                                                                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                                                                                                                MkArg22C b2 lb2 -> case mkB2C k s ca fSv b1 of
                                                                                                                                                                                                    MkB2C svA lSvA -> case mkB2C k s ca pSnd b1 of
                                                                                                                                                                                                        MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                                                                                                            MkB2C bs2 lBs2 -> case mkS2C k s ca svA bs1 of
                                                                                                                                                                                                                MkS2C svB lSvB -> case mkS2C k s ca svB bs2 of
                                                                                                                                                                                                                    MkS2C rSv lSv ->
                                                                                                                                                                                                                        MkRTMor
                                                                                                                                                                                                                            prodObj
                                                                                                                                                                                                                            setY
                                                                                                                                                                                                                            ( \r1 r2 e12 (MkRTEvalRel eqP sp) -> case kiComb k s ca of
                                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                                Reveal r22 Refl ->
                                                                                                                                                                                                                                                    MkRTEvalRel
                                                                                                                                                                                                                                                        (satProd r11 r21 (p1Eq k ca r1 r2 e12) eqP)
                                                                                                                                                                                                                                                        (satPredSat ca r12 r22 (p2Eq k s ca r1 r2 e12) sp)
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            pFst
                                                                                                                                                                                                                            ( \r (MkRTEvalRel eqP _) -> case caApply ca r k of
                                                                                                                                                                                                                                Reveal r1 Refl -> case caApply ca pFst r of
                                                                                                                                                                                                                                    Reveal cr Refl -> satProd cr r1 (lFst r) eqP
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rStrictR
                                                                                                                                                                                                                            ( \r (MkRTEvalRel (MkRTProdEq (MkRTExpEq (MkRTExpFun _ hSR _ _ _) _ _ _) _) sp) ->
                                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                                                                                            Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                                                Reveal r11 Refl -> case caApply ca r11 k of
                                                                                                                                                                                                                                                    Reveal r111 Refl -> case caApply ca r111 ki of
                                                                                                                                                                                                                                                        Reveal f2v Refl -> case caApply ca f2v k of
                                                                                                                                                                                                                                                            Reveal fsrv Refl -> case caApply ca fsrv r2 of
                                                                                                                                                                                                                                                                Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca p11 r of
                                                                                                                                                                                                                                                                        Reveal p11r Refl -> case caApply ca fFunC r of
                                                                                                                                                                                                                                                                            Reveal ffr Refl -> case caApply ca f2 r of
                                                                                                                                                                                                                                                                                Reveal f2r Refl ->
                                                                                                                                                                                                                                                                                    let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                                                                                                                        eFF = caTrans ca (lFFun r) (useP1Of k ca p11r r11 (lFst p11r) e11)
                                                                                                                                                                                                                                                                                        eF2 = caTrans ca (lF2 r) (useP2Of k s ca ffr r111 (lSnd ffr) eFF)
                                                                                                                                                                                                                                                                                        eFSR = caTrans ca (lFSR r) (useP1Of k ca f2r f2v (lFst f2r) eF2)
                                                                                                                                                                                                                                                                                        eAll = useS1 ca pSnd r fsrv (lStrictR r) eFSR (lSnd r)
                                                                                                                                                                                                                                                                                     in satY cr res eAll (hSR r2 sp)
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rRel
                                                                                                                                                                                                                            ( \rf rx ry (MkRTEvalRel (MkRTProdEq (MkRTExpEq (MkRTExpFun _ _ hRelF _ _) _ _ _) _) sp) eqP12@(MkRTProdEq (MkRTExpEq _ _ hLR12 _) ex12) ey12 ->
                                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                                                                                                        Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                                                                                                            Reveal rf2 Refl -> case caApply ca rf1 k of
                                                                                                                                                                                                                                                Reveal rf11 Refl -> case caApply ca rf11 k of
                                                                                                                                                                                                                                                    Reveal ffv Refl -> case caApply ca ffv ki of
                                                                                                                                                                                                                                                        Reveal ff2 Refl -> case caApply ca ff2 ki of
                                                                                                                                                                                                                                                            Reveal ff22 Refl -> case caApply ca ff22 k of
                                                                                                                                                                                                                                                                Reveal frelv Refl -> case caApply ca rx k of
                                                                                                                                                                                                                                                                    Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                                                                                                                                        Reveal rx2 Refl -> case caApply ca rx1 ki of
                                                                                                                                                                                                                                                                            Reveal rx12 Refl -> case caApply ca rx12 ki of
                                                                                                                                                                                                                                                                                Reveal rx122 Refl -> case caApply ca rx122 k of
                                                                                                                                                                                                                                                                                    Reveal elrv Refl -> case caApply ca frelv rf2 of
                                                                                                                                                                                                                                                                                        Reveal fr1 Refl -> case caApply ca fr1 rx2 of
                                                                                                                                                                                                                                                                                            Reveal fr2 Refl -> case caApply ca fr2 ry of
                                                                                                                                                                                                                                                                                                Reveal sp1v Refl -> case caApply ca elrv sp1v of
                                                                                                                                                                                                                                                                                                    Reveal resSp Refl -> case caApply ca exRProd rx of
                                                                                                                                                                                                                                                                                                        Reveal resP Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                                                                        Reveal cr2 Refl -> case caApply ca p11 rf of
                                                                                                                                                                                                                                                                                                                            Reveal p11f Refl -> case caApply ca fFunC rf of
                                                                                                                                                                                                                                                                                                                                Reveal ffr Refl -> case caApply ca f2 rf of
                                                                                                                                                                                                                                                                                                                                    Reveal f2r Refl -> case caApply ca f22 rf of
                                                                                                                                                                                                                                                                                                                                        Reveal f22r Refl -> case caApply ca p12 rx of
                                                                                                                                                                                                                                                                                                                                            Reveal p12x Refl -> case caApply ca p122 rx of
                                                                                                                                                                                                                                                                                                                                                Reveal p122x Refl -> case apply2 ca a1 rf rx of
                                                                                                                                                                                                                                                                                                                                                    Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                                                                                                                                                                                        Reveal a1v Refl -> case apply2 ca a2 rf rx of
                                                                                                                                                                                                                                                                                                                                                            Reveal a22 Refl -> case caApply ca a22 ry of
                                                                                                                                                                                                                                                                                                                                                                Reveal a2v Refl ->
                                                                                                                                                                                                                                                                                                                                                                    let e11 = caTrans ca (useComp ca pFst (lP11 rf) (lFst rf)) (lFst rf1)
                                                                                                                                                                                                                                                                                                                                                                        eFF = caTrans ca (lFFun rf) (useP1Of k ca p11f rf11 (lFst p11f) e11)
                                                                                                                                                                                                                                                                                                                                                                        eF2 = caTrans ca (lF2 rf) (useP2Of k s ca ffr ffv (lSnd ffr) eFF)
                                                                                                                                                                                                                                                                                                                                                                        eF22 = caTrans ca (lF22 rf) (useP2Of k s ca f2r ff2 (lSnd f2r) eF2)
                                                                                                                                                                                                                                                                                                                                                                        eFRel = caTrans ca (lFRel rf) (useP1Of k ca f22r ff22 (lFst f22r) eF22)
                                                                                                                                                                                                                                                                                                                                                                        eFrA = caTrans ca (useB3 ca fRel (lFrA rf rx ry) (l1 rf rx ry)) eFRel
                                                                                                                                                                                                                                                                                                                                                                        ePs1 = caTrans ca (lPs1 rf rx ry) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                                                                                                                                                        ePs2 = caTrans ca (lPs2 rf rx ry) (useP2Of k s ca a2v rx (lSnd a2v) (l2 rf rx ry))
                                                                                                                                                                                                                                                                                                                                                                        eSp1 = useS3 ca a3 rf rx ry fr2 (lSp1C rf rx ry) (useS3 ca ps2 rf rx ry fr1 (lFrC rf rx ry) (useS3 ca ps1 rf rx ry frelv (lFrB rf rx ry) eFrA ePs1) ePs2) (l3 rf rx ry)
                                                                                                                                                                                                                                                                                                                                                                        eP12x = caTrans ca (useComp ca pSnd (lP12 rx) (lFst rx)) (lSnd rx1)
                                                                                                                                                                                                                                                                                                                                                                        eP122x = caTrans ca (lP122 rx) (useP2Of k s ca p12x rx12 (lSnd p12x) eP12x)
                                                                                                                                                                                                                                                                                                                                                                        eElrX = caTrans ca (lELRofX rx) (useP1Of k ca p122x rx122 (lFst p122x) eP122x)
                                                                                                                                                                                                                                                                                                                                                                        eElr = caTrans ca (useB3 ca eLRofX (lElrC rf rx ry) (l2 rf rx ry)) eElrX
                                                                                                                                                                                                                                                                                                                                                                        eR = useS3 ca sp1C rf rx ry elrv (lRightC rf rx ry) eElr eSp1
                                                                                                                                                                                                                                                                                                                                                                        eL = useB3 ca exRProd (lLeftC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                                                                                                                                                                                     in MkRTEvalRel
                                                                                                                                                                                                                                                                                                                                                                            (satProd cr1 resP (caTrans ca (lRel1 rf rx ry) eL) (hExRProd rx eqP12))
                                                                                                                                                                                                                                                                                                                                                                            (satPredSat ca cr2 resSp (caTrans ca (lRel2 rf rx ry) eR) (hLR12 sp1v (hRelF rf2 rx2 ry sp ex12 ey12)))
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rSv
                                                                                                                                                                                                                            ( \r1 r2 (MkRTEvalRel (MkRTProdEq (MkRTExpEq (MkRTExpFun _ _ _ hSvF _) _ _ _) _) sp1) (MkRTEvalRel (MkRTProdEq _ _) sp2) ->
                                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                                Reveal r22 Refl -> case caApply ca r11 k of
                                                                                                                                                                                                                                                    Reveal r111 Refl -> case caApply ca r111 k of
                                                                                                                                                                                                                                                        Reveal ffv Refl -> case caApply ca ffv ki of
                                                                                                                                                                                                                                                            Reveal ff2 Refl -> case caApply ca ff2 ki of
                                                                                                                                                                                                                                                                Reveal ff22 Refl -> case caApply ca ff22 ki of
                                                                                                                                                                                                                                                                    Reveal ff222 Refl -> case caApply ca ff222 k of
                                                                                                                                                                                                                                                                        Reveal fsvv Refl -> case caApply ca fsvv r12 of
                                                                                                                                                                                                                                                                            Reveal sv1 Refl -> case caApply ca sv1 r22 of
                                                                                                                                                                                                                                                                                Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca p11 r1 of
                                                                                                                                                                                                                                                                                        Reveal p11r Refl -> case caApply ca fFunC r1 of
                                                                                                                                                                                                                                                                                            Reveal ffr Refl -> case caApply ca f2 r1 of
                                                                                                                                                                                                                                                                                                Reveal f2r Refl -> case caApply ca f22 r1 of
                                                                                                                                                                                                                                                                                                    Reveal f22r Refl -> case caApply ca f222 r1 of
                                                                                                                                                                                                                                                                                                        Reveal f222r Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                                                                                                                            Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                                                                                                                                Reveal b2v Refl ->
                                                                                                                                                                                                                                                                                                                    let e11 = caTrans ca (useComp ca pFst (lP11 r1) (lFst r1)) (lFst r11)
                                                                                                                                                                                                                                                                                                                        eFF = caTrans ca (lFFun r1) (useP1Of k ca p11r r111 (lFst p11r) e11)
                                                                                                                                                                                                                                                                                                                        eF2 = caTrans ca (lF2 r1) (useP2Of k s ca ffr ffv (lSnd ffr) eFF)
                                                                                                                                                                                                                                                                                                                        eF22 = caTrans ca (lF22 r1) (useP2Of k s ca f2r ff2 (lSnd f2r) eF2)
                                                                                                                                                                                                                                                                                                                        eF222 = caTrans ca (lF222 r1) (useP2Of k s ca f22r ff22 (lSnd f22r) eF22)
                                                                                                                                                                                                                                                                                                                        eFSv = caTrans ca (lFSv r1) (useP1Of k ca f222r ff222 (lFst f222r) eF222)
                                                                                                                                                                                                                                                                                                                        eSvA = caTrans ca (useB2 ca fSv (lSvA r1 r2) (lb1 r1 r2)) eFSv
                                                                                                                                                                                                                                                                                                                        eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                                                                                        eS2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                                                                                        eAll = useS2 ca bs2 r1 r2 sv1 (lSv r1 r2) (useS2 ca bs1 r1 r2 fsvv (lSvB r1 r2) eSvA eS1) eS2
                                                                                                                                                                                                                                                                                                                     in satY cr res eAll (hSvF r12 r22 sp1 sp2)
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rTot
                                                                                                                                                                                                                            ( \rx eqP@(MkRTProdEq (MkRTExpEq (MkRTExpFun _ _ _ _ hTotF) _ _ _) ex) ->
                                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca rx k of
                                                                                                                                                                                                                                        Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                                                                                                            Reveal rx2 Refl -> case hTotF rx2 ex of
                                                                                                                                                                                                                                                MkSomeSatRel sp -> case caApply ca rx1 k of
                                                                                                                                                                                                                                                    Reveal ffv Refl -> case caApply ca ffv ki of
                                                                                                                                                                                                                                                        Reveal ff2 Refl -> case caApply ca ff2 ki of
                                                                                                                                                                                                                                                            Reveal ff22 Refl -> case caApply ca ff22 ki of
                                                                                                                                                                                                                                                                Reveal ff222 Refl -> case caApply ca ff222 ki of
                                                                                                                                                                                                                                                                    Reveal ftotv Refl -> case caApply ca ftotv rx2 of
                                                                                                                                                                                                                                                                        Reveal resSp Refl -> case caApply ca rTot rx of
                                                                                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                                    Reveal cr2 Refl -> case caApply ca p11 rx of
                                                                                                                                                                                                                                                                                        Reveal p11r Refl -> case caApply ca t2 rx of
                                                                                                                                                                                                                                                                                            Reveal t2r Refl -> case caApply ca t22 rx of
                                                                                                                                                                                                                                                                                                Reveal t22r Refl -> case caApply ca t222 rx of
                                                                                                                                                                                                                                                                                                    Reveal t222r Refl ->
                                                                                                                                                                                                                                                                                                        let e11 = caTrans ca (useComp ca pFst (lP11 rx) (lFst rx)) (lFst rx1)
                                                                                                                                                                                                                                                                                                            eT2 = caTrans ca (lT2 rx) (useP2Of k s ca p11r ffv (lSnd p11r) e11)
                                                                                                                                                                                                                                                                                                            eT22 = caTrans ca (lT22 rx) (useP2Of k s ca t2r ff2 (lSnd t2r) eT2)
                                                                                                                                                                                                                                                                                                            eT222 = caTrans ca (lT222 rx) (useP2Of k s ca t22r ff22 (lSnd t22r) eT22)
                                                                                                                                                                                                                                                                                                            eTTot = caTrans ca (lTTot rx) (useP2Of k s ca t222r ff222 (lSnd t222r) eT222)
                                                                                                                                                                                                                                                                                                            eSp = useS1 ca pSnd rx ftotv (lSpTot rx) eTTot (lSnd rx)
                                                                                                                                                                                                                                                                                                         in MkSomeRel
                                                                                                                                                                                                                                                                                                                ( MkRTEvalRel
                                                                                                                                                                                                                                                                                                                    (satProd cr1 rx (caTrans ca (lTot1 rx) (lawI2 rx)) eqP)
                                                                                                                                                                                                                                                                                                                    (satPredSat ca cr2 resSp (caTrans ca (lTot2 rx) eSp) sp)
                                                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                            )

-- | Curried slice relation @SliceRel z relH v w r = relH (z, v) w r@.
data SliceRel (a :: Type) (z :: Type) (x :: Type) (y :: Type) (relH :: RTPair z x -> y -> a -> Type) (u :: z) (v :: x) (w :: y) (r :: a) where
    MkSliceRel ::
        forall (a :: Type) (z :: Type) (x :: Type) (y :: Type) (relH :: RTPair z x -> y -> a -> Type) {u :: z} {v :: x} {w :: y} {r :: a}.
        relH (MkRTPair u v) w r ->
        SliceRel a z x y relH u v w r

-- | Currying morphism relation @curry H : Z -> Y^X@.
type RTCurryRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (z :: Type) ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (z -> z -> a -> Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    (RTPair z x -> y -> a -> Type) ->
    z ->
    RTRel a x y ->
    a ->
    Type
data RTCurryRel a app eqv k s z x y eqZ eqX eqY relH u f r where
    MkRTCurryRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (z :: Type)
            (x :: Type)
            (y :: Type)
            (eqZ :: z -> z -> a -> Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (relH :: RTPair z x -> y -> a -> Type)
            {u :: z}
            {f :: RTRel a x y}
            {r :: a}.
        eqZ u u (P1 app k r) ->
        RTExpEq a app eqv k s x y eqX eqY (SliceRel a z x y relH u) f (P2 app k s r) ->
        RTCurryRel a app eqv k s z x y eqZ eqX eqY relH u f r

-- | Uniform builder producing 'RTExpFun' for the slice @SliceRel u relH@ from @ez : eqZ u u rz@.
type SliceFunBuilder ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (z :: Type) ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (z -> z -> a -> Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    (RTPair z x -> y -> a -> Type) ->
    Type
data SliceFunBuilder a app eqv k s z x y eqZ eqX eqY relH where
    MkSliceFunBuilder ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (z :: Type)
            (x :: Type)
            (y :: Type)
            (eqZ :: z -> z -> a -> Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (relH :: RTPair z x -> y -> a -> Type).
        foreach (cSlice :: a) ->
        (forall {u :: z}. foreach (rz :: a) -> eqZ u u rz -> RTExpFun a app eqv k s x y eqX eqY (SliceRel a z x y relH u) (app cSlice rz)) ->
        SliceFunBuilder a app eqv k s z x y eqZ eqX eqY relH

-- | Build the uniform 'RTExpFun' realizer for @SliceRel u relH@.
mkSliceFunBuilder ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relH :: RTPair z x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv z eqZ ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTMor a app eqv (RTPair z x) (RTProdEq a app k s z x eqZ eqX) y eqY relH ->
    SliceFunBuilder a app eqv k s z x y eqZ eqX eqY relH
mkSliceFunBuilder k s ca (MkRTSet satZ _ _ _ _) (MkRTSet satX _ _ _ _) (MkRTSet satY _ _ _ _) (MkRTMor _ _ _ rSLH hSLH rSRH hSRH rRelH hRelH rSvH hSvH rTotH hTotH) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ _ _ pSnd lSnd pp p1L p2L) ->
            case mkCompC k s ca pSnd rSLH of
                MkCompC slX lSlX -> case mkConstC k ca slX of
                    MkConstC cSL lCSL -> case mkConstC k ca rSRH of
                        MkConstC cSR lCSR ->
                            -- cRelGen rz rf rx = rRelH rf (pp rz rx)
                            case mkArg31C k s ca of
                                MkArg31C a1 l1 -> case mkArg32C k ca of
                                    MkArg32C a2 l2 -> case mkArg33C k s ca of
                                        MkArg33C a3 l3 -> case mkB3C k s ca rRelH a2 of
                                            MkB3C rhA lRhA -> case mkB3C k s ca pp a1 of
                                                MkB3C ppA lPpA -> case mkS3C k s ca ppA a3 of
                                                    MkS3C ppZX lPpZX -> case mkS3C k s ca rhA ppZX of
                                                        MkS3C cRelGen lCRelGen -> case mkConstC k ca rSvH of
                                                            MkConstC cSv lCSv -> case mkB2C k s ca rTotH pp of
                                                                MkB2C cTotGen lCTotGen -> case mkFork1C k s ca po cSv cTotGen of
                                                                    MkFork1C f45 lF45_1 lF45_2 -> case mkFork1C k s ca po cRelGen f45 of
                                                                        MkFork1C f345 lF345_1 lF345_2 -> case mkFork1C k s ca po cSR f345 of
                                                                            MkFork1C f2345 lF2345_1 lF2345_2 -> case mkFork1C k s ca po cSL f2345 of
                                                                                MkFork1C cSlice lCS1 lCS2 ->
                                                                                    MkSliceFunBuilder
                                                                                        cSlice
                                                                                        ( \rz ez -> case kiComb k s ca of
                                                                                            Reveal ki Refl -> case caApply ca cSlice rz of
                                                                                                Reveal cs Refl -> case caApply ca cs k of
                                                                                                    Reveal cs1 Refl -> case caApply ca cs ki of
                                                                                                        Reveal cs2 Refl -> case caApply ca cs2 k of
                                                                                                            Reveal cs21 Refl -> case caApply ca cs2 ki of
                                                                                                                Reveal cs22 Refl -> case caApply ca cs22 k of
                                                                                                                    Reveal cs221 Refl -> case caApply ca cs22 ki of
                                                                                                                        Reveal cs222 Refl -> case caApply ca cs222 k of
                                                                                                                            Reveal cs2221 Refl -> case caApply ca cs222 ki of
                                                                                                                                Reveal cs2222 Refl -> case caApply ca f2345 rz of
                                                                                                                                    Reveal f2r Refl -> case caApply ca f345 rz of
                                                                                                                                        Reveal f3r Refl -> case caApply ca f45 rz of
                                                                                                                                            Reveal f4r Refl ->
                                                                                                                                                let e1 = caTrans ca (lCS1 rz) (lCSL rz)
                                                                                                                                                    e2 = lCS2 rz
                                                                                                                                                    e21 = caTrans ca (p1Eq k ca cs2 f2r e2) (caTrans ca (lF2345_1 rz) (lCSR rz))
                                                                                                                                                    e22 = caTrans ca (p2Eq k s ca cs2 f2r e2) (lF2345_2 rz)
                                                                                                                                                    e221 = caTrans ca (p1Eq k ca cs22 f3r e22) (lF345_1 rz)
                                                                                                                                                    e222 = caTrans ca (p2Eq k s ca cs22 f3r e22) (lF345_2 rz)
                                                                                                                                                    e2221 = caTrans ca (p1Eq k ca cs222 f4r e222) (caTrans ca (lF45_1 rz) (lCSv rz))
                                                                                                                                                    e2222 = caTrans ca (p2Eq k s ca cs222 f4r e222) (lF45_2 rz)
                                                                                                                                                 in MkRTExpFun
                                                                                                                                                        ( \rf (MkSatPred r' er' (MkSliceRel rh)) ->
                                                                                                                                                            case hSLH r' rh of
                                                                                                                                                                MkRTProdEq _ ex -> case caApply ca rSLH r' of
                                                                                                                                                                    Reveal slr Refl -> case caApply ca slr ki of
                                                                                                                                                                        Reveal slr2 Refl -> case caApply ca cs1 rf of
                                                                                                                                                                            Reveal av Refl ->
                                                                                                                                                                                let eA = caTrans ca (caAppL ca rf e1) (caAppR ca slX er')
                                                                                                                                                                                    eB = caTrans ca eA (caTrans ca (lSlX r') (lSnd slr))
                                                                                                                                                                                 in satX av slr2 eB ex
                                                                                                                                                        )
                                                                                                                                                        ( \rf (MkSatPred r' er' (MkSliceRel rh)) ->
                                                                                                                                                            case caApply ca rSRH r' of
                                                                                                                                                                Reveal res Refl -> case caApply ca cs21 rf of
                                                                                                                                                                    Reveal av Refl ->
                                                                                                                                                                        satY av res (caTrans ca (caAppL ca rf e21) (caAppR ca rSRH er')) (hSRH r' rh)
                                                                                                                                                        )
                                                                                                                                                        ( \rf rx ry (MkSatPred r' er' (MkSliceRel rh)) ex ey ->
                                                                                                                                                            case apply2 ca pp rz rx of
                                                                                                                                                                Reveal pzx Refl -> case caApply ca pzx k of
                                                                                                                                                                    Reveal pzx1 Refl -> case caApply ca pzx ki of
                                                                                                                                                                        Reveal pzx2 Refl -> case caApply ca rRelH r' of
                                                                                                                                                                            Reveal rh1 Refl -> case caApply ca rh1 pzx of
                                                                                                                                                                                Reveal rhp Refl -> case caApply ca rhp ry of
                                                                                                                                                                                    Reveal res Refl -> case apply2 ca cs221 rf rx of
                                                                                                                                                                                        Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                            Reveal _ Refl -> case caApply ca cRelGen rz of
                                                                                                                                                                                                Reveal crz Refl -> case caApply ca pp rz of
                                                                                                                                                                                                    Reveal pprz Refl ->
                                                                                                                                                                                                        let eStep1 = caTrans ca (caAppL ca rf e221) (caAppR ca crz er')
                                                                                                                                                                                                            eStep2 = caAppL ca rx eStep1
                                                                                                                                                                                                            ePp = useS3 ca a3 rz r' rx pprz (lPpZX rz r' rx) (useB3 ca pp (lPpA rz r' rx) (l1 rz r' rx)) (l3 rz r' rx)
                                                                                                                                                                                                            eStep3 = useS3 ca ppZX rz r' rx rh1 (lCRelGen rz r' rx) (useB3 ca rRelH (lRhA rz r' rx) (l2 rz r' rx)) ePp
                                                                                                                                                                                                            eAll = caAppL ca ry (caTrans ca eStep2 eStep3)
                                                                                                                                                                                                            prodEq = MkRTProdEq (satZ pzx1 rz (p1L rz rx) ez) (satX pzx2 rx (p2L rz rx) ex)
                                                                                                                                                                                                         in MkSatPred res eAll (MkSliceRel (hRelH r' pzx ry rh prodEq ey))
                                                                                                                                                        )
                                                                                                                                                        ( \r1 r2 (MkSatPred r1' e1' (MkSliceRel rh1)) (MkSatPred r2' e2' (MkSliceRel rh2)) ->
                                                                                                                                                            case caApply ca rSvH r1' of
                                                                                                                                                                Reveal sv1 Refl -> case caApply ca sv1 r2' of
                                                                                                                                                                    Reveal res Refl -> case apply2 ca cs2221 r1 r2 of
                                                                                                                                                                        Reveal av Refl ->
                                                                                                                                                                            let eStep1 = caTrans ca (caAppL ca r1 e2221) (caAppR ca rSvH e1')
                                                                                                                                                                                eAll = caTrans ca (caAppL ca r2 eStep1) (caAppR ca sv1 e2')
                                                                                                                                                                             in satY av res eAll (hSvH r1' r2' rh1 rh2)
                                                                                                                                                        )
                                                                                                                                                        ( \rx ex -> case apply2 ca pp rz rx of
                                                                                                                                                            Reveal pzx Refl -> case caApply ca pzx k of
                                                                                                                                                                Reveal pzx1 Refl -> case caApply ca pzx ki of
                                                                                                                                                                    Reveal pzx2 Refl ->
                                                                                                                                                                        let prodEq = MkRTProdEq (satZ pzx1 rz (p1L rz rx) ez) (satX pzx2 rx (p2L rz rx) ex)
                                                                                                                                                                         in case hTotH pzx prodEq of
                                                                                                                                                                                MkSomeRel rh -> case caApply ca rTotH pzx of
                                                                                                                                                                                    Reveal res Refl -> case caApply ca cs2222 rx of
                                                                                                                                                                                        Reveal _ Refl ->
                                                                                                                                                                                            MkSomeSatRel (MkSatPred res (caTrans ca (caAppL ca rx e2222) (lCTotGen rz rx)) (MkSliceRel rh))
                                                                                                                                                        )
                                                                                        )

-- | Currying morphism @curry H : Z -> Y^X@ for any @H : Z x X -> Y@.
rtCurryMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relH :: RTPair z x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv z eqZ ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTMor a app eqv (RTPair z x) (RTProdEq a app k s z x eqZ eqX) y eqY relH ->
    RTMor a app eqv z eqZ (RTRel a x y) (RTExpEq a app eqv k s x y eqX eqY) (RTCurryRel a app eqv k s z x y eqZ eqX eqY relH)
rtCurryMor k s ca setZ@(MkRTSet satZ rsymZ hsymZ _ _) setX@(MkRTSet satX _ _ _ _) setY morH@(MkRTMor _ _ _ rSLH hSLH rSRH hSRH rRelH hRelH _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI pFst lFst pSnd lSnd pp p1L p2L) ->
            case rtExpObj k s ca setX setY of
                expObj@(MkRTSet satExp rsymExp hsymExp rtrExp htrExp) ->
                    case mkSliceFunBuilder k s ca setZ setX setY morH of
                        MkSliceFunBuilder cSlice hSlice ->
                            case rtExL s ca setZ of
                                MkRTExL exLZ hExLZ -> case rtExR k s ca setZ of
                                    MkRTExR exRZ hExRZ -> case rtExR k s ca expObj of
                                        MkRTExR exRExp hExRExp -> case mkCompC k s ca exRExp pSnd of
                                            MkCompC rStrictR lStrictR ->
                                                -- Slice transport from ez12 : eqZ u1 u2:
                                                --   transStep zEq rf = rRelH rf (pair zEq (P2 (rSLH rf))) (rSRH rf)
                                                case mkArg21C k ca of
                                                    MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                        MkArg22C b2 lb2 -> case mkCompC k s ca pSnd rSLH of
                                                            MkCompC slX lSlX -> case mkB2C k s ca slX b2 of
                                                                MkB2C slX2 lSlX2 -> case mkFork2C k s ca po b1 slX2 of
                                                                    MkFork2C pairZX lPZX1 lPZX2 -> case mkB2C k s ca rRelH b2 of
                                                                        MkB2C rhA lRhA -> case mkS2C k s ca rhA pairZX of
                                                                            MkS2C rhB lRhB -> case mkB2C k s ca rSRH b2 of
                                                                                MkB2C sr2 lSr2 -> case mkS2C k s ca rhB sr2 of
                                                                                    MkS2C stepDir lStepDir ->
                                                                                        -- Given rz12 : eqZ u1 u2:
                                                                                        --   sliceEq rz12 : RTExpEq (SliceRel u2 H) (SliceRel u1 H)
                                                                                        --   = (cSlice (exRZ rz12), (cSlice (exLZ rz12), (stepDir (rsymZ rz12), stepDir rz12)))
                                                                                        case mkCompC k s ca cSlice exRZ of
                                                                                            MkCompC f2C lF2C -> case mkCompC k s ca cSlice exLZ of
                                                                                                MkCompC f1C lF1C -> case mkCompC k s ca stepDir rsymZ of
                                                                                                    MkCompC lrC lLRC -> case mkFork1C k s ca po lrC stepDir of
                                                                                                        MkFork1C eqPair lEP1 lEP2 -> case mkFork1C k s ca po f1C eqPair of
                                                                                                            MkFork1C seR lSER1 lSER2 -> case mkFork1C k s ca po f2C seR of
                                                                                                                MkFork1C sliceEqC lSE1 lSE2 ->
                                                                                                                    -- rRel rf rz re = pair (exRZ rz) (rtrExp (sliceEqC rz) (rtrExp (P2 rf) re))
                                                                                                                    case mkArg31C k s ca of
                                                                                                                        MkArg31C a1 l1 -> case mkArg32C k ca of
                                                                                                                            MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                                                                                                MkArg33C a3 l3 -> case mkB3C k s ca pSnd a1 of
                                                                                                                                    MkB3C ps1 lPs1 -> case mkB3C k s ca exRZ a2 of
                                                                                                                                        MkB3C leftC lLeftC -> case mkB3C k s ca sliceEqC a2 of
                                                                                                                                            MkB3C se3 lSe3 -> case mkB3C k s ca rtrExp se3 of
                                                                                                                                                MkB3C trA lTrA -> case mkB3C k s ca rtrExp ps1 of
                                                                                                                                                    MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                                                                                                        MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                                                                                            MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                                                                                MkFork3C rRel lRel1 lRel2 ->
                                                                                                                                                                    -- rSv r1 r2 = rtrExp (rsymExp (P2 r1)) (P2 r2)
                                                                                                                                                                    case mkB2C k s ca pSnd b1 of
                                                                                                                                                                        MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                                                                            MkB2C bs2 lBs2 -> case mkB2C k s ca rsymExp bs1 of
                                                                                                                                                                                MkB2C sy1 lSy1 -> case mkB2C k s ca rtrExp sy1 of
                                                                                                                                                                                    MkB2C t1 lT1 -> case mkS2C k s ca t1 bs2 of
                                                                                                                                                                                        MkS2C rSv lSv ->
                                                                                                                                                                                            -- rTot rz = pair rz (pair (cSlice rz) (pair (cSlice rz) pii))
                                                                                                                                                                                            case apply2 ca pp ic ic of
                                                                                                                                                                                                Reveal pii Refl -> case mkConstC k ca pii of
                                                                                                                                                                                                    MkConstC kPii lKPii -> case mkFork1C k s ca po cSlice kPii of
                                                                                                                                                                                                        MkFork1C tR lTR1 lTR2 -> case mkFork1C k s ca po cSlice tR of
                                                                                                                                                                                                            MkFork1C reflSlice lRS1 lRS2 -> case mkFork1C k s ca po ic reflSlice of
                                                                                                                                                                                                                MkFork1C rTot lTot1 lTot2 ->
                                                                                                                                                                                                                    let mkStep ::
                                                                                                                                                                                                                            forall {u1 :: z} {u2 :: z} {v :: x} {w :: y}.
                                                                                                                                                                                                                            foreach (ze :: a) (rf :: a) ->
                                                                                                                                                                                                                            eqZ u1 u2 ze ->
                                                                                                                                                                                                                            SatPred a eqv (SliceRel a z x y relH u1 v w) rf ->
                                                                                                                                                                                                                            SatPred a eqv (SliceRel a z x y relH u2 v w) (app (app stepDir ze) rf)
                                                                                                                                                                                                                        mkStep ze rf ez12 (MkSatPred r' er' (MkSliceRel rh)) =
                                                                                                                                                                                                                            case hSLH r' rh of
                                                                                                                                                                                                                                MkRTProdEq _ ex -> case kiComb k s ca of
                                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca rSLH r' of
                                                                                                                                                                                                                                        Reveal slr Refl -> case caApply ca slr ki of
                                                                                                                                                                                                                                            Reveal slr2 Refl -> case caApply ca rSRH r' of
                                                                                                                                                                                                                                                Reveal eyv Refl -> case apply2 ca pairZX ze r' of
                                                                                                                                                                                                                                                    Reveal pzx Refl -> case caApply ca pzx k of
                                                                                                                                                                                                                                                        Reveal pzx1 Refl -> case caApply ca pzx ki of
                                                                                                                                                                                                                                                            Reveal pzx2 Refl -> case caApply ca rRelH r' of
                                                                                                                                                                                                                                                                Reveal rh1 Refl -> case caApply ca rh1 pzx of
                                                                                                                                                                                                                                                                    Reveal rhp Refl -> case caApply ca rhp eyv of
                                                                                                                                                                                                                                                                        Reveal res Refl -> case caApply ca stepDir ze of
                                                                                                                                                                                                                                                                            Reveal sdz Refl -> case caApply ca sdz rf of
                                                                                                                                                                                                                                                                                Reveal _ Refl ->
                                                                                                                                                                                                                                                                                    let eSlX = caTrans ca (useB2 ca slX (lSlX2 ze r') (lb2 ze r')) (caTrans ca (lSlX r') (lSnd slr))
                                                                                                                                                                                                                                                                                        eP1 = caTrans ca (lPZX1 ze r') (lb1 ze r')
                                                                                                                                                                                                                                                                                        eP2 = caTrans ca (lPZX2 ze r') eSlX
                                                                                                                                                                                                                                                                                        eAll = caTrans ca (caAppR ca sdz er') (useS2 ca sr2 ze r' rhp (lStepDir ze r') (useS2 ca pairZX ze r' rh1 (lRhB ze r') (useB2 ca rRelH (lRhA ze r') (lb2 ze r')) (caRefl ca pzx)) (useB2 ca rSRH (lSr2 ze r') (lb2 ze r')))
                                                                                                                                                                                                                                                                                        prodEq = MkRTProdEq (satZ pzx1 ze eP1 ez12) (satX pzx2 slr2 eP2 ex)
                                                                                                                                                                                                                                                                                     in MkSatPred res eAll (MkSliceRel (hRelH r' pzx eyv rh prodEq (hSRH r' rh)))
                                                                                                                                                                                                                        mkSliceEq ::
                                                                                                                                                                                                                            forall {u1 :: z} {u2 :: z}.
                                                                                                                                                                                                                            foreach (rz :: a) ->
                                                                                                                                                                                                                            eqZ u1 u2 rz ->
                                                                                                                                                                                                                            RTExpEq a app eqv k s x y eqX eqY (SliceRel a z x y relH u2) (SliceRel a z x y relH u1) (app sliceEqC rz)
                                                                                                                                                                                                                        mkSliceEq rz ez12 =
                                                                                                                                                                                                                            case kiComb k s ca of
                                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca exRZ rz of
                                                                                                                                                                                                                                    Reveal ez2 Refl -> case caApply ca exLZ rz of
                                                                                                                                                                                                                                        Reveal ez1 Refl -> case caApply ca cSlice ez2 of
                                                                                                                                                                                                                                            Reveal sf2 Refl -> case caApply ca cSlice ez1 of
                                                                                                                                                                                                                                                Reveal sf1 Refl -> case caApply ca rsymZ rz of
                                                                                                                                                                                                                                                    Reveal srz Refl -> case caApply ca sliceEqC rz of
                                                                                                                                                                                                                                                        Reveal se Refl -> case caApply ca se k of
                                                                                                                                                                                                                                                            Reveal se1 Refl -> case caApply ca se ki of
                                                                                                                                                                                                                                                                Reveal se2 Refl -> case caApply ca se2 k of
                                                                                                                                                                                                                                                                    Reveal se21 Refl -> case caApply ca se2 ki of
                                                                                                                                                                                                                                                                        Reveal se22 Refl -> case caApply ca se22 k of
                                                                                                                                                                                                                                                                            Reveal se221 Refl -> case caApply ca se22 ki of
                                                                                                                                                                                                                                                                                Reveal se222 Refl -> case caApply ca seR rz of
                                                                                                                                                                                                                                                                                    Reveal serr Refl -> case caApply ca eqPair rz of
                                                                                                                                                                                                                                                                                        Reveal epr Refl ->
                                                                                                                                                                                                                                                                                            let e2 = lSE2 rz
                                                                                                                                                                                                                                                                                                e22 = caTrans ca (p2Eq k s ca se2 serr e2) (lSER2 rz)
                                                                                                                                                                                                                                                                                             in MkRTExpEq
                                                                                                                                                                                                                                                                                                    (rtExpFunSat k s ca setX setY se1 sf2 (caTrans ca (lSE1 rz) (lF2C rz)) (hSlice ez2 (hExRZ rz ez12)))
                                                                                                                                                                                                                                                                                                    (rtExpFunSat k s ca setX setY se21 sf1 (caTrans ca (p1Eq k ca se2 serr e2) (caTrans ca (lSER1 rz) (lF1C rz))) (hSlice ez1 (hExLZ rz ez12)))
                                                                                                                                                                                                                                                                                                    ( \u sp -> case caApply ca se221 u of
                                                                                                                                                                                                                                                                                                        Reveal av Refl -> case apply2 ca stepDir srz u of
                                                                                                                                                                                                                                                                                                            Reveal bv Refl ->
                                                                                                                                                                                                                                                                                                                satPredSat ca av bv (caAppL ca u (caTrans ca (p1Eq k ca se22 epr e22) (caTrans ca (lEP1 rz) (lLRC rz)))) (mkStep srz u (hsymZ rz ez12) sp)
                                                                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                                                                                                    ( \u sp -> case caApply ca se222 u of
                                                                                                                                                                                                                                                                                                        Reveal av Refl -> case apply2 ca stepDir rz u of
                                                                                                                                                                                                                                                                                                            Reveal bv Refl ->
                                                                                                                                                                                                                                                                                                                satPredSat ca av bv (caAppL ca u (caTrans ca (p2Eq k s ca se22 epr e22) (lEP2 rz))) (mkStep rz u ez12 sp)
                                                                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                     in MkRTMor
                                                                                                                                                                                                                            setZ
                                                                                                                                                                                                                            expObj
                                                                                                                                                                                                                            ( \r1 r2 e12 (MkRTCurryRel ez eqf) -> case kiComb k s ca of
                                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                                Reveal r22 Refl ->
                                                                                                                                                                                                                                                    MkRTCurryRel
                                                                                                                                                                                                                                                        (satZ r11 r21 (p1Eq k ca r1 r2 e12) ez)
                                                                                                                                                                                                                                                        (satExp r12 r22 (p2Eq k s ca r1 r2 e12) eqf)
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            pFst
                                                                                                                                                                                                                            ( \r (MkRTCurryRel ez _) -> case caApply ca r k of
                                                                                                                                                                                                                                Reveal r1 Refl -> case caApply ca pFst r of
                                                                                                                                                                                                                                    Reveal cr Refl -> satZ cr r1 (lFst r) ez
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rStrictR
                                                                                                                                                                                                                            ( \r (MkRTCurryRel _ eqf) -> case kiComb k s ca of
                                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r ki of
                                                                                                                                                                                                                                    Reveal r2 Refl -> case caApply ca exRExp r2 of
                                                                                                                                                                                                                                        Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                                                            Reveal cr Refl ->
                                                                                                                                                                                                                                                satExp cr res (useComp ca exRExp (lStrictR r) (lSnd r)) (hExRExp r2 eqf)
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rRel
                                                                                                                                                                                                                            ( \rf rz re (MkRTCurryRel _ eqf) ez12 eqf12 ->
                                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca rf ki of
                                                                                                                                                                                                                                        Reveal rf2 Refl -> case caApply ca exRZ rz of
                                                                                                                                                                                                                                            Reveal resZ Refl -> case caApply ca sliceEqC rz of
                                                                                                                                                                                                                                                Reveal serz Refl -> case caApply ca rtrExp serz of
                                                                                                                                                                                                                                                    Reveal trA1 Refl -> case caApply ca rtrExp rf2 of
                                                                                                                                                                                                                                                        Reveal trB1 Refl -> case caApply ca trB1 re of
                                                                                                                                                                                                                                                            Reveal trCv Refl -> case caApply ca trA1 trCv of
                                                                                                                                                                                                                                                                Reveal resExp Refl -> case apply2 ca rRel rf rz of
                                                                                                                                                                                                                                                                    Reveal r12 Refl -> case caApply ca r12 re of
                                                                                                                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                                Reveal cr2 Refl -> case apply2 ca a1 rf rz of
                                                                                                                                                                                                                                                                                    Reveal a12 Refl -> case caApply ca a12 re of
                                                                                                                                                                                                                                                                                        Reveal a1v Refl ->
                                                                                                                                                                                                                                                                                            let ePs1 = caTrans ca (lPs1 rf rz re) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rz re))
                                                                                                                                                                                                                                                                                                eL = useB3 ca exRZ (lLeftC rf rz re) (l2 rf rz re)
                                                                                                                                                                                                                                                                                                eSe = useB3 ca sliceEqC (lSe3 rf rz re) (l2 rf rz re)
                                                                                                                                                                                                                                                                                                eTrA = useB3 ca rtrExp (lTrA rf rz re) eSe
                                                                                                                                                                                                                                                                                                eTrC = useS3 ca a3 rf rz re trB1 (lTrC rf rz re) (useB3 ca rtrExp (lTrB rf rz re) ePs1) (l3 rf rz re)
                                                                                                                                                                                                                                                                                                eR = useS3 ca trC rf rz re trA1 (lRightC rf rz re) eTrA eTrC
                                                                                                                                                                                                                                                                                             in MkRTCurryRel
                                                                                                                                                                                                                                                                                                    (satZ cr1 resZ (caTrans ca (lRel1 rf rz re) eL) (hExRZ rz ez12))
                                                                                                                                                                                                                                                                                                    (satExp cr2 resExp (caTrans ca (lRel2 rf rz re) eR) (htrExp serz trCv (mkSliceEq rz ez12) (htrExp rf2 re eqf eqf12)))
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rSv
                                                                                                                                                                                                                            ( \r1 r2 (MkRTCurryRel _ eq1) (MkRTCurryRel _ eq2) ->
                                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                            Reveal r22 Refl -> case caApply ca rsymExp r12 of
                                                                                                                                                                                                                                                Reveal s12 Refl -> case caApply ca rtrExp s12 of
                                                                                                                                                                                                                                                    Reveal ts1 Refl -> case caApply ca ts1 r22 of
                                                                                                                                                                                                                                                        Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                                                                            Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                                                                                Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                                                                                    Reveal b2v Refl ->
                                                                                                                                                                                                                                                                        let e1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                                            e2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                                            eAll = useS2 ca bs2 r1 r2 ts1 (lSv r1 r2) (useB2 ca rtrExp (lT1 r1 r2) (useB2 ca rsymExp (lSy1 r1 r2) e1)) e2
                                                                                                                                                                                                                                                                         in satExp cr res eAll (htrExp s12 r22 (hsymExp r12 eq1) eq2)
                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            rTot
                                                                                                                                                                                                                            ( \rz ez -> case kiComb k s ca of
                                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca cSlice rz of
                                                                                                                                                                                                                                    Reveal csz Refl -> case apply2 ca pp csz pii of
                                                                                                                                                                                                                                        Reveal p2v Refl -> case apply2 ca pp csz p2v of
                                                                                                                                                                                                                                            Reveal _ Refl -> case caApply ca rTot rz of
                                                                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                        Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                            Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                Reveal cr22 Refl -> case caApply ca cr22 k of
                                                                                                                                                                                                                                                                    Reveal cr221 Refl -> case caApply ca cr22 ki of
                                                                                                                                                                                                                                                                        Reveal cr222 Refl -> case caApply ca reflSlice rz of
                                                                                                                                                                                                                                                                            Reveal rsr Refl -> case caApply ca tR rz of
                                                                                                                                                                                                                                                                                Reveal trr Refl ->
                                                                                                                                                                                                                                                                                    let eCr2 = lTot2 rz
                                                                                                                                                                                                                                                                                        eCr22 = caTrans ca (p2Eq k s ca cr2 rsr eCr2) (lRS2 rz)
                                                                                                                                                                                                                                                                                        funS = hSlice rz ez
                                                                                                                                                                                                                                                                                     in MkSomeRel
                                                                                                                                                                                                                                                                                            ( MkRTCurryRel
                                                                                                                                                                                                                                                                                                (satZ cr1 rz (caTrans ca (lTot1 rz) (lawI rz)) ez)
                                                                                                                                                                                                                                                                                                ( MkRTExpEq
                                                                                                                                                                                                                                                                                                    (rtExpFunSat k s ca setX setY cr21 csz (caTrans ca (p1Eq k ca cr2 rsr eCr2) (lRS1 rz)) funS)
                                                                                                                                                                                                                                                                                                    (rtExpFunSat k s ca setX setY cr221 csz (caTrans ca (p1Eq k ca cr22 trr eCr22) (lTR1 rz)) funS)
                                                                                                                                                                                                                                                                                                    ( \u sp -> case caApply ca cr222 k of
                                                                                                                                                                                                                                                                                                        Reveal fa1 Refl -> case caApply ca fa1 u of
                                                                                                                                                                                                                                                                                                            Reveal av Refl ->
                                                                                                                                                                                                                                                                                                                let ePii = caTrans ca (p2Eq k s ca cr22 trr eCr22) (caTrans ca (lTR2 rz) (lKPii rz))
                                                                                                                                                                                                                                                                                                                 in satPredSat ca av u (caTrans ca (caAppL ca u (caTrans ca (p1Eq k ca cr222 pii ePii) (p1L ic ic))) (lawI u)) sp
                                                                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                                                                                                    ( \u sp -> case caApply ca cr222 ki of
                                                                                                                                                                                                                                                                                                        Reveal fa2 Refl -> case caApply ca fa2 u of
                                                                                                                                                                                                                                                                                                            Reveal av Refl ->
                                                                                                                                                                                                                                                                                                                let ePii = caTrans ca (p2Eq k s ca cr22 trr eCr22) (caTrans ca (lTR2 rz) (lKPii rz))
                                                                                                                                                                                                                                                                                                                 in satPredSat ca av u (caTrans ca (caAppL ca u (caTrans ca (p2Eq k s ca cr222 pii ePii) (p2L ic ic))) (lawI u)) sp
                                                                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                                                            )
                                                                                                                                                                                                                            )

-- | Exponential beta law: @eval . (curry H x id_X) = H@.
rtExpBeta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relH :: RTPair z x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv z eqZ ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTMor a app eqv (RTPair z x) (RTProdEq a app k s z x eqZ eqX) y eqY relH ->
    RTMorEq
        a
        app
        (RTPair z x)
        y
        ( RTComp
            a
            app
            k
            s
            (RTPair z x)
            (RTPair (RTRel a x y) x)
            y
            (RTProdMapRel a app k s z x (RTRel a x y) x (RTCurryRel a app eqv k s z x y eqZ eqX eqY relH) eqX)
            (RTEvalRel a app eqv k s x y eqX eqY)
        )
        relH
rtExpBeta k s ca setZ@(MkRTSet satZ _ _ _ _) setX@(MkRTSet satX rsymX hsymX _ _) setY morH@(MkRTMor _ _ satH _ _ rSRH hSRH rRelH hRelH _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let curM = rtCurryMor k s ca setZ setX setY morH
                lhs = compRT k s ca (rtProdMapMor k s ca curM (idRT k s ca setX)) (rtEvalMor k s ca setX setY)
             in -- Given MkRTComp (MkRTProdMapRel (MkRTCurryRel ez (MkRTExpEq _ _ _ eRL)) ex) (MkRTEvalRel _ sp):
                --   spSlice = eRL sp : SatPred (SliceRel u H v' w)
                --   out = rRelH spSlice (pair ez (rsymX ex)) (rSRH spSlice)
                case mkCompC k s ca pFst pFst of
                    MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                        MkCompC p12 lP12 -> case mkCompC k s ca pFst p11 of
                            MkCompC ezC lEzC -> case mkCompC k s ca pSnd p11 of
                                MkCompC eqFC lEqFC -> case mkCompC k s ca pSnd eqFC of
                                    MkCompC eqF2 lEqF2 -> case mkCompC k s ca pSnd eqF2 of
                                        MkCompC eqF22 lEqF22 -> case mkCompC k s ca pSnd eqF22 of
                                            MkCompC erlC lErlC -> case mkCompC k s ca pSnd pSnd of
                                                MkCompC spC lSpC -> case mkS1C s ca erlC spC of
                                                    MkS1C slC lSlC -> case mkCompC k s ca rsymX p12 of
                                                        MkCompC sexC lSexC -> case mkFork1C k s ca po ezC sexC of
                                                            MkFork1C zxEq lZX1 lZX2 -> case mkCompC k s ca rSRH slC of
                                                                MkCompC eyC lEyC -> case mkCompC k s ca rRelH slC of
                                                                    MkCompC rhA lRhA -> case mkS1C s ca rhA zxEq of
                                                                        MkS1C rhB lRhB -> case mkS1C s ca rhB eyC of
                                                                            MkS1C eLR lELR ->
                                                                                rtMorEqFromLeft
                                                                                    k
                                                                                    s
                                                                                    ca
                                                                                    lhs
                                                                                    morH
                                                                                    eLR
                                                                                    ( \r (MkRTComp (MkRTProdMapRel (MkRTCurryRel ez (MkRTExpEq _ _ _ hRL)) ex) (MkRTEvalRel (MkRTProdEq _ _) sp)) ->
                                                                                        case kiComb k s ca of
                                                                                            Reveal ki Refl -> case caApply ca r k of
                                                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                                                    Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                            Reveal r12 Refl -> case caApply ca r11 k of
                                                                                                                Reveal ezv Refl -> case caApply ca r11 ki of
                                                                                                                    Reveal eqfv Refl -> case caApply ca eqfv ki of
                                                                                                                        Reveal eqf2v Refl -> case caApply ca eqf2v ki of
                                                                                                                            Reveal eqf22v Refl -> case caApply ca eqf22v ki of
                                                                                                                                Reveal erlv Refl -> case caApply ca r2 ki of
                                                                                                                                    Reveal spv Refl ->
                                                                                                                                        case hRL spv sp of
                                                                                                                                            MkSatPred h' eh' (MkSliceRel rh) ->
                                                                                                                                                case caApply ca rsymX r12 of
                                                                                                                                                    Reveal sxv Refl -> case caApply ca zxEq r of
                                                                                                                                                        Reveal zxv Refl -> case caApply ca zxv k of
                                                                                                                                                            Reveal zxv1 Refl -> case caApply ca zxv ki of
                                                                                                                                                                Reveal zxv2 Refl -> case caApply ca rSRH h' of
                                                                                                                                                                    Reveal eyv Refl -> case caApply ca rRelH h' of
                                                                                                                                                                        Reveal rhA1 Refl -> case caApply ca rhA1 zxv of
                                                                                                                                                                            Reveal rhB1 Refl -> case caApply ca rhB1 eyv of
                                                                                                                                                                                Reveal res Refl -> case caApply ca eLR r of
                                                                                                                                                                                    Reveal cr Refl -> case caApply ca p11 r of
                                                                                                                                                                                        Reveal p11r Refl -> case caApply ca eqFC r of
                                                                                                                                                                                            Reveal eqfr Refl -> case caApply ca eqF2 r of
                                                                                                                                                                                                Reveal eqf2r Refl -> case caApply ca eqF22 r of
                                                                                                                                                                                                    Reveal eqf22r Refl ->
                                                                                                                                                                                                        let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                                            e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                                                                                                            eEz = caTrans ca (lEzC r) (useP1Of k ca p11r r11 (lFst p11r) e11)
                                                                                                                                                                                                            eEqF = caTrans ca (lEqFC r) (useP2Of k s ca p11r r11 (lSnd p11r) e11)
                                                                                                                                                                                                            eEqF2 = caTrans ca (lEqF2 r) (useP2Of k s ca eqfr eqfv (lSnd eqfr) eEqF)
                                                                                                                                                                                                            eEqF22 = caTrans ca (lEqF22 r) (useP2Of k s ca eqf2r eqf2v (lSnd eqf2r) eEqF2)
                                                                                                                                                                                                            eErl = caTrans ca (lErlC r) (useP2Of k s ca eqf22r eqf22v (lSnd eqf22r) eEqF22)
                                                                                                                                                                                                            eSp = caTrans ca (useComp ca pSnd (lSpC r) (lSnd r)) (lSnd r2)
                                                                                                                                                                                                            eSl = caTrans ca (useS1 ca spC r erlv (lSlC r) eErl eSp) eh'
                                                                                                                                                                                                            eSex = useComp ca rsymX (lSexC r) e12
                                                                                                                                                                                                            eEy = useComp ca rSRH (lEyC r) eSl
                                                                                                                                                                                                            eAll = useS1 ca eyC r rhB1 (lELR r) (useS1 ca zxEq r rhA1 (lRhB r) (useComp ca rRelH (lRhA r) eSl) (caRefl ca zxv)) eEy
                                                                                                                                                                                                            prodEq = MkRTProdEq (satZ zxv1 ezv (caTrans ca (lZX1 r) eEz) ez) (satX zxv2 sxv (caTrans ca (lZX2 r) eSex) (hsymX r12 ex))
                                                                                                                                                                                                         in satH cr res eAll (hRelH h' zxv eyv rh prodEq (hSRH h' rh))
                                                                                    )

-- | Exponential eta / uniqueness law: if @eval . (K x id_X) = H@, then @K = curry H@.
rtExpEta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relH :: RTPair z x -> y -> a -> Type)
        (relK :: z -> RTRel a x y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv z eqZ ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTMor a app eqv (RTPair z x) (RTProdEq a app k s z x eqZ eqX) y eqY relH ->
    RTMor a app eqv z eqZ (RTRel a x y) (RTExpEq a app eqv k s x y eqX eqY) relK ->
    RTMorEq
        a
        app
        (RTPair z x)
        y
        ( RTComp
            a
            app
            k
            s
            (RTPair z x)
            (RTPair (RTRel a x y) x)
            y
            (RTProdMapRel a app k s z x (RTRel a x y) x relK eqX)
            (RTEvalRel a app eqv k s x y eqX eqY)
        )
        relH ->
    RTMorEq a app z (RTRel a x y) relK (RTCurryRel a app eqv k s z x y eqZ eqX eqY relH)
rtExpEta
    k
    s
    ca
    setZ@(MkRTSet satZ _ _ _ _)
    setX@(MkRTSet satX rsymX hsymX _ _)
    setY
    morH
    morK@(MkRTMor _ _ satK rSLK hSLK rSRK hSRK _ _ rSvK hSvK _ _)
    (MkRTMorEq eBetaLR hBetaLR eBetaRL hBetaRL) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let curM = rtCurryMor k s ca setZ setX setY morH
                 in case mkSliceFunBuilder k s ca setZ setX setY morH of
                        MkSliceFunBuilder cSlice hSlice ->
                            -- Given r : relK u f r:
                            --   ez = rSLK r
                            --   rSlice = cSlice (rSLK r)
                            --   rFF = rSRK r  (so rF = P1 rFF)
                            --   fSL  = P1 (P1 rFF)
                            --   fSR  = P1 (P2 (P1 rFF))
                            --   fRel = P1 (P2 (P2 (P1 rFF)))
                            case mkCompC k s ca cSlice rSLK of
                                MkCompC rSlC lRSlC -> case mkCompC k s ca pFst rSRK of
                                    MkCompC fFunC lFFun -> case mkCompC k s ca pFst fFunC of
                                        MkCompC fSL lFSL -> case mkCompC k s ca pSnd fFunC of
                                            MkCompC f2 lF2 -> case mkCompC k s ca pFst f2 of
                                                MkCompC fSR lFSR -> case mkCompC k s ca pSnd f2 of
                                                    MkCompC f22 lF22 -> case mkCompC k s ca pFst f22 of
                                                        MkCompC fRel lFRel ->
                                                            -- cEtaLR r u (u : SliceRel u H v w -> SatPred (f v w)):
                                                            --   ev = eBetaRL u  ->  MkRTComp (MkRTProdMapRel rk' ex) (MkRTEvalRel _ sp)
                                                            --   rk' = P1 (P1 ev), ex = P2 (P1 ev), sp = P2 (P2 ev)
                                                            --   expEq = rSvK rk' r  ->  eLR1 = P1 (P2 (P2 expEq))
                                                            --   sp1 = eLR1 sp
                                                            --   out = fRel r sp1 (rsymX ex) (fSR r sp1)
                                                            case mkArg21C k ca of
                                                                MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                    MkArg22C b2 lb2 -> case mkB2C k s ca eBetaRL b2 of
                                                                        MkB2C evC lEvC -> case mkB2C k s ca pFst evC of
                                                                            MkB2C ev1 lEv1 -> case mkB2C k s ca pSnd evC of
                                                                                MkB2C ev2 lEv2 -> case mkB2C k s ca pFst ev1 of
                                                                                    MkB2C rk'C lRk'C -> case mkB2C k s ca pSnd ev1 of
                                                                                        MkB2C exC lExC -> case mkB2C k s ca pSnd ev2 of
                                                                                            MkB2C spC lSpC -> case mkB2C k s ca rSvK rk'C of
                                                                                                MkB2C svA lSvA -> case mkS2C k s ca svA b1 of
                                                                                                    MkS2C eqFC lEqFC -> case mkB2C k s ca pSnd eqFC of
                                                                                                        MkB2C eqF2 lEqF2 -> case mkB2C k s ca pSnd eqF2 of
                                                                                                            MkB2C eqF22 lEqF22 -> case mkB2C k s ca pFst eqF22 of
                                                                                                                MkB2C elr1C lElr1C -> case mkS2C k s ca elr1C spC of
                                                                                                                    MkS2C sp1C lSp1C -> case mkB2C k s ca rsymX exC of
                                                                                                                        MkB2C sexC lSexC -> case mkB2C k s ca fSR b1 of
                                                                                                                            MkB2C fsr2 lFsr2 -> case mkS2C k s ca fsr2 sp1C of
                                                                                                                                MkS2C eyC lEyC -> case mkB2C k s ca fRel b1 of
                                                                                                                                    MkB2C frel2 lFrel2 -> case mkS2C k s ca frel2 sp1C of
                                                                                                                                        MkS2C frelB lFrelB -> case mkS2C k s ca frelB sexC of
                                                                                                                                            MkS2C frelC lFrelC -> case mkS2C k s ca frelC eyC of
                                                                                                                                                MkS2C cEtaLR lCEtaLR ->
                                                                                                                                                    -- cEtaRL r u (u : SatPred (f v w) -> SliceRel u H v w):
                                                                                                                                                    --   ex = fSL r u
                                                                                                                                                    --   pm = pair r ex
                                                                                                                                                    --   ev = pair (pair (rSRK r) ex) u
                                                                                                                                                    --   out = eBetaLR (pair pm ev)
                                                                                                                                                    case mkB2C k s ca fSL b1 of
                                                                                                                                                        MkB2C fsl2 lFsl2 -> case mkS2C k s ca fsl2 b2 of
                                                                                                                                                            MkS2C exRL lExRL -> case mkFork2C k s ca po b1 exRL of
                                                                                                                                                                MkFork2C pmC lPM1 lPM2 -> case mkB2C k s ca rSRK b1 of
                                                                                                                                                                    MkB2C srk2 lSrk2 -> case mkFork2C k s ca po srk2 exRL of
                                                                                                                                                                        MkFork2C prodEqC lPE1 lPE2 -> case mkFork2C k s ca po prodEqC b2 of
                                                                                                                                                                            MkFork2C evArg lEA1 lEA2 -> case mkFork2C k s ca po pmC evArg of
                                                                                                                                                                                MkFork2C compArg lCA1 lCA2 -> case mkB2C k s ca eBetaLR compArg of
                                                                                                                                                                                    MkB2C cEtaRL lCEtaRL ->
                                                                                                                                                                                        case mkFork1C k s ca po cEtaLR cEtaRL of
                                                                                                                                                                                            MkFork1C etaEq lEE1 lEE2 -> case mkFork1C k s ca po fFunC etaEq of
                                                                                                                                                                                                MkFork1C expR lER1 lER2 -> case mkFork1C k s ca po rSlC expR of
                                                                                                                                                                                                    MkFork1C expFull lEF1 lEF2 -> case mkFork1C k s ca po rSLK expFull of
                                                                                                                                                                                                        MkFork1C eLR lE1 lE2 ->
                                                                                                                                                                                                            rtMorEqFromLeft
                                                                                                                                                                                                                k
                                                                                                                                                                                                                s
                                                                                                                                                                                                                ca
                                                                                                                                                                                                                morK
                                                                                                                                                                                                                curM
                                                                                                                                                                                                                eLR
                                                                                                                                                                                                                ( \r rk ->
                                                                                                                                                                                                                    case kiComb k s ca of
                                                                                                                                                                                                                        Reveal ki Refl -> case caApply ca rSLK r of
                                                                                                                                                                                                                            Reveal ezv Refl -> case hSRK r rk of
                                                                                                                                                                                                                                rff@(MkRTExpEq funF@(MkRTExpFun hFSL hFSR hFRel _ _) _ _ _) ->
                                                                                                                                                                                                                                    case caApply ca rSRK r of
                                                                                                                                                                                                                                        Reveal rffv Refl -> case caApply ca rffv k of
                                                                                                                                                                                                                                            Reveal ffv Refl -> case caApply ca ffv k of
                                                                                                                                                                                                                                                Reveal fslv Refl -> case caApply ca ffv ki of
                                                                                                                                                                                                                                                    Reveal ff2 Refl -> case caApply ca ff2 k of
                                                                                                                                                                                                                                                        Reveal fsrv Refl -> case caApply ca ff2 ki of
                                                                                                                                                                                                                                                            Reveal ff22 Refl -> case caApply ca ff22 k of
                                                                                                                                                                                                                                                                Reveal frelv Refl -> case caApply ca cSlice ezv of
                                                                                                                                                                                                                                                                    Reveal csz Refl -> case caApply ca eLR r of
                                                                                                                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                                Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                                        Reveal cr22 Refl -> case caApply ca cr22 k of
                                                                                                                                                                                                                                                                                            Reveal cr221 Refl -> case caApply ca cr22 ki of
                                                                                                                                                                                                                                                                                                Reveal cr222 Refl -> case caApply ca cr222 k of
                                                                                                                                                                                                                                                                                                    Reveal cr2221 Refl -> case caApply ca cr222 ki of
                                                                                                                                                                                                                                                                                                        Reveal cr2222 Refl -> case caApply ca expFull r of
                                                                                                                                                                                                                                                                                                            Reveal efr Refl -> case caApply ca expR r of
                                                                                                                                                                                                                                                                                                                Reveal err Refl -> case caApply ca etaEq r of
                                                                                                                                                                                                                                                                                                                    Reveal eer Refl -> case caApply ca fFunC r of
                                                                                                                                                                                                                                                                                                                        Reveal ffr Refl -> case caApply ca f2 r of
                                                                                                                                                                                                                                                                                                                            Reveal f2r Refl -> case caApply ca f22 r of
                                                                                                                                                                                                                                                                                                                                Reveal f22r Refl ->
                                                                                                                                                                                                                                                                                                                                    let eFF = caTrans ca (lFFun r) (lFst rffv)
                                                                                                                                                                                                                                                                                                                                        eFSL = caTrans ca (lFSL r) (useP1Of k ca ffr ffv (lFst ffr) eFF)
                                                                                                                                                                                                                                                                                                                                        eF2 = caTrans ca (lF2 r) (useP2Of k s ca ffr ffv (lSnd ffr) eFF)
                                                                                                                                                                                                                                                                                                                                        eFSR = caTrans ca (lFSR r) (useP1Of k ca f2r ff2 (lFst f2r) eF2)
                                                                                                                                                                                                                                                                                                                                        eF22 = caTrans ca (lF22 r) (useP2Of k s ca f2r ff2 (lSnd f2r) eF2)
                                                                                                                                                                                                                                                                                                                                        eFRel = caTrans ca (lFRel r) (useP1Of k ca f22r ff22 (lFst f22r) eF22)
                                                                                                                                                                                                                                                                                                                                        eCr2 = lE2 r
                                                                                                                                                                                                                                                                                                                                        eCr22 = caTrans ca (p2Eq k s ca cr2 efr eCr2) (lEF2 r)
                                                                                                                                                                                                                                                                                                                                        eCr222 = caTrans ca (p2Eq k s ca cr22 err eCr22) (lER2 r)
                                                                                                                                                                                                                                                                                                                                        ez0 = hSLK r rk
                                                                                                                                                                                                                                                                                                                                     in MkRTCurryRel
                                                                                                                                                                                                                                                                                                                                            (satZ cr1 ezv (lE1 r) ez0)
                                                                                                                                                                                                                                                                                                                                            ( MkRTExpEq
                                                                                                                                                                                                                                                                                                                                                (rtExpFunSat k s ca setX setY cr21 csz (caTrans ca (p1Eq k ca cr2 efr eCr2) (caTrans ca (lEF1 r) (lRSlC r))) (hSlice ezv ez0))
                                                                                                                                                                                                                                                                                                                                                (rtExpFunSat k s ca setX setY cr221 ffv (caTrans ca (p1Eq k ca cr22 err eCr22) (caTrans ca (lER1 r) eFF)) funF)
                                                                                                                                                                                                                                                                                                                                                ( \u (MkSatPred u' euu' (MkSliceRel rh)) ->
                                                                                                                                                                                                                                                                                                                                                    case hBetaRL u' rh of
                                                                                                                                                                                                                                                                                                                                                        MkRTComp (MkRTProdMapRel rk' ex) (MkRTEvalRel (MkRTProdEq _ _) sp) ->
                                                                                                                                                                                                                                                                                                                                                            case caApply ca eBetaRL u' of
                                                                                                                                                                                                                                                                                                                                                                Reveal evv Refl -> case caApply ca evv k of
                                                                                                                                                                                                                                                                                                                                                                    Reveal ev1v Refl -> case caApply ca evv ki of
                                                                                                                                                                                                                                                                                                                                                                        Reveal ev2v Refl -> case caApply ca ev1v k of
                                                                                                                                                                                                                                                                                                                                                                            Reveal rk'v Refl -> case caApply ca ev1v ki of
                                                                                                                                                                                                                                                                                                                                                                                Reveal exv Refl -> case caApply ca ev2v ki of
                                                                                                                                                                                                                                                                                                                                                                                    Reveal spv Refl ->
                                                                                                                                                                                                                                                                                                                                                                                        case hSvK rk'v r rk' rk of
                                                                                                                                                                                                                                                                                                                                                                                            MkRTExpEq _ _ hLR1 _ ->
                                                                                                                                                                                                                                                                                                                                                                                                case caApply ca rSvK rk'v of
                                                                                                                                                                                                                                                                                                                                                                                                    Reveal sv1 Refl -> case caApply ca sv1 r of
                                                                                                                                                                                                                                                                                                                                                                                                        Reveal eqfv Refl -> case caApply ca eqfv ki of
                                                                                                                                                                                                                                                                                                                                                                                                            Reveal eqf2v Refl -> case caApply ca eqf2v ki of
                                                                                                                                                                                                                                                                                                                                                                                                                Reveal eqf22v Refl -> case caApply ca eqf22v k of
                                                                                                                                                                                                                                                                                                                                                                                                                    Reveal elr1v Refl -> case caApply ca elr1v spv of
                                                                                                                                                                                                                                                                                                                                                                                                                        Reveal sp1v Refl -> case caApply ca rsymX exv of
                                                                                                                                                                                                                                                                                                                                                                                                                            Reveal sxv Refl -> case caApply ca fsrv sp1v of
                                                                                                                                                                                                                                                                                                                                                                                                                                Reveal eyv Refl -> case caApply ca frelv sp1v of
                                                                                                                                                                                                                                                                                                                                                                                                                                    Reveal fr1 Refl -> case caApply ca fr1 sxv of
                                                                                                                                                                                                                                                                                                                                                                                                                                        Reveal fr2 Refl -> case caApply ca fr2 eyv of
                                                                                                                                                                                                                                                                                                                                                                                                                                            Reveal resSp Refl -> case caApply ca cr2221 u of
                                                                                                                                                                                                                                                                                                                                                                                                                                                Reveal av Refl -> case caApply ca cEtaLR r of
                                                                                                                                                                                                                                                                                                                                                                                                                                                    Reveal celr Refl -> case apply2 ca evC r u' of
                                                                                                                                                                                                                                                                                                                                                                                                                                                        Reveal evcr Refl -> case apply2 ca ev1 r u' of
                                                                                                                                                                                                                                                                                                                                                                                                                                                            Reveal ev1r Refl -> case apply2 ca ev2 r u' of
                                                                                                                                                                                                                                                                                                                                                                                                                                                                Reveal ev2r Refl -> case apply2 ca eqFC r u' of
                                                                                                                                                                                                                                                                                                                                                                                                                                                                    Reveal eqfcr Refl -> case apply2 ca eqF2 r u' of
                                                                                                                                                                                                                                                                                                                                                                                                                                                                        Reveal eqf2r Refl -> case apply2 ca eqF22 r u' of
                                                                                                                                                                                                                                                                                                                                                                                                                                                                            Reveal eqf22r Refl ->
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                let e1 = caTrans ca (p1Eq k ca cr222 eer eCr222) (lEE1 r)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    e2 = caTrans ca (caAppL ca u e1) (caAppR ca celr euu')
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEv = useB2 ca eBetaRL (lEvC r u') (lb2 r u')
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEv1 = caTrans ca (lEv1 r u') (useP1Of k ca evcr evv (lFst evcr) eEv)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEv2 = caTrans ca (lEv2 r u') (useP2Of k s ca evcr evv (lSnd evcr) eEv)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eRk' = caTrans ca (lRk'C r u') (useP1Of k ca ev1r ev1v (lFst ev1r) eEv1)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEx = caTrans ca (lExC r u') (useP2Of k s ca ev1r ev1v (lSnd ev1r) eEv1)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eSp = caTrans ca (lSpC r u') (useP2Of k s ca ev2r ev2v (lSnd ev2r) eEv2)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEqF = useS2 ca b1 r u' sv1 (lEqFC r u') (useB2 ca rSvK (lSvA r u') eRk') (lb1 r u')
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEqF2 = caTrans ca (lEqF2 r u') (useP2Of k s ca eqfcr eqfv (lSnd eqfcr) eEqF)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEqF22 = caTrans ca (lEqF22 r u') (useP2Of k s ca eqf2r eqf2v (lSnd eqf2r) eEqF2)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eElr1 = caTrans ca (lElr1C r u') (useP1Of k ca eqf22r eqf22v (lFst eqf22r) eEqF22)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eSp1 = useS2 ca spC r u' elr1v (lSp1C r u') eElr1 eSp
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eSex = useB2 ca rsymX (lSexC r u') eEx
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eFsr2 = caTrans ca (useB2 ca fSR (lFsr2 r u') (lb1 r u')) eFSR
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eEy = useS2 ca sp1C r u' fsrv (lEyC r u') eFsr2 eSp1
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eFrel2 = caTrans ca (useB2 ca fRel (lFrel2 r u') (lb1 r u')) eFRel
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    eOut = useS2 ca eyC r u' fr2 (lCEtaLR r u') (useS2 ca sexC r u' fr1 (lFrelC r u') (useS2 ca sp1C r u' frelv (lFrelB r u') eFrel2 eSp1) eSex) eEy
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    sp1 = hLR1 spv sp
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 in satPredSat ca av resSp (caTrans ca e2 eOut) (hFRel sp1v sxv eyv sp1 (hsymX exv ex) (hFSR sp1v sp1))
                                                                                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                                                                                                                ( \u sp ->
                                                                                                                                                                                                                                                                                                                                                    let ex0 = hFSL u sp
                                                                                                                                                                                                                                                                                                                                                     in case caApply ca fslv u of
                                                                                                                                                                                                                                                                                                                                                            Reveal exv Refl -> case apply2 ca pmC r u of
                                                                                                                                                                                                                                                                                                                                                                Reveal pmv Refl -> case apply2 ca prodEqC r u of
                                                                                                                                                                                                                                                                                                                                                                    Reveal pev Refl -> case apply2 ca evArg r u of
                                                                                                                                                                                                                                                                                                                                                                        Reveal eav Refl -> case apply2 ca compArg r u of
                                                                                                                                                                                                                                                                                                                                                                            Reveal cav Refl -> case caApply ca cav k of
                                                                                                                                                                                                                                                                                                                                                                                Reveal cav1 Refl -> case caApply ca cav ki of
                                                                                                                                                                                                                                                                                                                                                                                    Reveal cav2 Refl -> case caApply ca cav1 k of
                                                                                                                                                                                                                                                                                                                                                                                        Reveal cav11 Refl -> case caApply ca cav1 ki of
                                                                                                                                                                                                                                                                                                                                                                                            Reveal cav12 Refl -> case caApply ca cav2 k of
                                                                                                                                                                                                                                                                                                                                                                                                Reveal cav21 Refl -> case caApply ca cav2 ki of
                                                                                                                                                                                                                                                                                                                                                                                                    Reveal cav22 Refl -> case caApply ca cav21 k of
                                                                                                                                                                                                                                                                                                                                                                                                        Reveal cav211 Refl -> case caApply ca cav21 ki of
                                                                                                                                                                                                                                                                                                                                                                                                            Reveal cav212 Refl -> case caApply ca eBetaLR cav of
                                                                                                                                                                                                                                                                                                                                                                                                                Reveal resH Refl -> case caApply ca cr2222 u of
                                                                                                                                                                                                                                                                                                                                                                                                                    Reveal _ Refl ->
                                                                                                                                                                                                                                                                                                                                                                                                                        let eExRL = useS2 ca b2 r u fslv (lExRL r u) (caTrans ca (useB2 ca fSL (lFsl2 r u) (lb1 r u)) eFSL) (lb2 r u)
                                                                                                                                                                                                                                                                                                                                                                                                                            eC1 = lCA1 r u
                                                                                                                                                                                                                                                                                                                                                                                                                            eC2 = lCA2 r u
                                                                                                                                                                                                                                                                                                                                                                                                                            eC21 = caTrans ca (p1Eq k ca cav2 eav eC2) (lEA1 r u)
                                                                                                                                                                                                                                                                                                                                                                                                                            rk' = satK cav11 r (caTrans ca (p1Eq k ca cav1 pmv eC1) (caTrans ca (lPM1 r u) (lb1 r u))) rk
                                                                                                                                                                                                                                                                                                                                                                                                                            ex1 = satX cav12 exv (caTrans ca (p2Eq k s ca cav1 pmv eC1) (caTrans ca (lPM2 r u) eExRL)) ex0
                                                                                                                                                                                                                                                                                                                                                                                                                            rff' = rtExpEqSat k s ca setX setY cav211 rffv (caTrans ca (p1Eq k ca cav21 pev eC21) (caTrans ca (lPE1 r u) (useB2 ca rSRK (lSrk2 r u) (lb1 r u)))) rff
                                                                                                                                                                                                                                                                                                                                                                                                                            ex2 = satX cav212 exv (caTrans ca (p2Eq k s ca cav21 pev eC21) (caTrans ca (lPE2 r u) eExRL)) ex0
                                                                                                                                                                                                                                                                                                                                                                                                                            sp' = satPredSat ca cav22 u (caTrans ca (p2Eq k s ca cav2 eav eC2) (caTrans ca (lEA2 r u) (lb2 r u))) sp
                                                                                                                                                                                                                                                                                                                                                                                                                            e1 = caTrans ca (p2Eq k s ca cr222 eer eCr222) (lEE2 r)
                                                                                                                                                                                                                                                                                                                                                                                                                            eAll = caTrans ca (caAppL ca u e1) (lCEtaRL r u)
                                                                                                                                                                                                                                                                                                                                                                                                                         in MkSatPred resH eAll (MkSliceRel (hBetaLR cav (MkRTComp (MkRTProdMapRel rk' ex1) (MkRTEvalRel (MkRTProdEq rff' ex2) sp'))))
                                                                                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                                                                                                            )
                                                                                                                                                                                                                )

-- | Power object @P(X) = Omega^X@ in @RT(A)@.
rtPowerObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv (RTRel a x (RTPred a)) (RTExpEq a app eqv k s x (RTPred a) eqX (OmegaEq a app eqv k s))
rtPowerObj k s ca setX = rtExpObj k s ca setX (rtOmegaObj k s ca)

-- ---------------------------------------------------------------------------
-- 3. Local elementary topos record
-- ---------------------------------------------------------------------------

{- | Local elementary topos witness for @RT(A)@.
See Note [Local topos record vs dependent-math ElementaryTopos].
-}
type IsRealizabilityTopos ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    Type
data IsRealizabilityTopos a app eqv k s where
    MkIsRealizabilityTopos ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a).
        -- | Terminal object @1@.
        RTSet a app eqv RTUnit (RTTermEq a) ->
        -- | Binary products @X x Y@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
          RTSet a app eqv x eqX ->
          RTSet a app eqv y eqY ->
          RTSet a app eqv (RTPair x y) (RTProdEq a app k s x y eqX eqY)
        ) ->
        -- | Equalizers @Eq(F, G)@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type) (relG :: x -> y -> a -> Type).
          RTMor a app eqv x eqX y eqY relF ->
          RTMor a app eqv x eqX y eqY relG ->
          RTSet a app eqv x (RTEqObjEq a app k s x y eqX relF relG)
        ) ->
        -- | Pullbacks @Pb(F, G)@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (z :: Type) (eqZ :: z -> z -> a -> Type) (relF :: x -> z -> a -> Type) (relG :: y -> z -> a -> Type).
          RTMor a app eqv x eqX z eqZ relF ->
          RTMor a app eqv y eqY z eqZ relG ->
          RTSet a app eqv (RTPair x y) (RTPbEq a app k s x y z eqX eqY relF relG)
        ) ->
        -- | Subobject classifier @Omega@.
        RTSet a app eqv (RTPred a) (OmegaEq a app eqv k s) ->
        -- | Truth morphism @true : 1 -> Omega@.
        RTMor a app eqv RTUnit (RTTermEq a) (RTPred a) (OmegaEq a app eqv k s) (RTTrueRel a app eqv k s) ->
        -- | Characteristic morphism @chi_m : X -> Omega@ for any monomorphism @m : S -> X@.
        ( forall (sTy :: Type) (eqS :: sTy -> sTy -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (relM :: sTy -> x -> a -> Type).
          RTMor a app eqv sTy eqS x eqX relM ->
          RTIsMono a app eqv k s sTy x eqS eqX relM ->
          RTMor a app eqv x eqX (RTPred a) (OmegaEq a app eqv k s) (RTChiRel a app eqv k s sTy x eqX relM)
        ) ->
        -- | Exponentials @Y^X@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
          RTSet a app eqv x eqX ->
          RTSet a app eqv y eqY ->
          RTSet a app eqv (RTRel a x y) (RTExpEq a app eqv k s x y eqX eqY)
        ) ->
        -- | Evaluation morphism @eval : Y^X x X -> Y@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
          RTSet a app eqv x eqX ->
          RTSet a app eqv y eqY ->
          RTMor a app eqv (RTPair (RTRel a x y) x) (RTProdEq a app k s (RTRel a x y) x (RTExpEq a app eqv k s x y eqX eqY) eqX) y eqY (RTEvalRel a app eqv k s x y eqX eqY)
        ) ->
        IsRealizabilityTopos a app eqv k s

-- | Every total combinatory algebra @A@ induces a realizability elementary topos @RT(A)@.
realizabilityTopos ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsRealizabilityTopos a app eqv k s
realizabilityTopos k s ca =
    MkIsRealizabilityTopos
        (rtTermObj k s ca)
        (rtProdObj k s ca)
        (rtEqObj k s ca)
        (rtPbObj k s ca)
        (rtOmegaObj k s ca)
        (rtTrueMor k s ca)
        (\morM _ -> rtChiMor k s ca morM)
        (rtExpObj k s ca)
        (rtEvalMor k s ca)
