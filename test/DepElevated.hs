{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and proof-forcing tests for Merge #25: elevated @-XLogicalTypes@
(@TermMode@ @ModeL@/@ModeP@, "DHCore.Dep.Logical.ModeCheck", System T SN
bridge) and elevated @-XSizedTypes@ (@TSize@/@TExtSize@, @MkCoDecl@,
@SizeOrdEv@, @SizeSubEv@, @TDelayed@/@EDelay@/@EForce@/@ECoerceSize@, and
"DHCore.Dep.Sized.CoreBridge").
-}
module DepElevated (
    elevatedTests,
    noModeEqArr,
    noModeEqAll,
    noModeEqPi,
    noFixInLogicalMode,
    noCoDeclInLogicalMode,
    size0NotLtSize0,
    inftyNotLeFin,
) where

import DHCore.Dep.Adjoint.Check (logicalModeToSystemTSN)
import DHCore.Dep.Adjoint.Mode (TermModeGe (..))
import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Complete (absurdClosed)
import DHCore.Dep.EraseThm.Step (eraseStep, eraseTerm)
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Fresh (FreshTy (..), Neq (..), fTyTCon)
import DHCore.Dep.Hilbert.SystemTCompile (CompiledSN (..))
import DHCore.Dep.Logical (checkLogicalSig, mkLogicalWfSig)
import DHCore.Dep.Logical.ModeCheck (
    LookupMode (..),
    ModeOk (..),
    ModeSideOk (..),
    noCoDeclInLogicalMode,
    noFixInLogicalMode,
 )
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Lookup (..), Sig, Slot (..))
import DHCore.Dep.Sized.CoreBridge (
    CastFreeSizeOrd (..),
    SizeOrdHolds (..),
    declSizeVariances,
    evalCoreExtSize,
    evalCoreSize,
    inftyNotLeFin,
    size0NotLtSize0,
    sizeOrdSound,
 )
import DHCore.Dep.Sized.Variance (Polarity (..))
import DHCore.Dep.Syntax (
    CloseCoSlot (..),
    CloseCoTarget (..),
    Co (..),
    Expr (..),
    KType,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RetVis (..),
    ScalarRep (..),
    SizeOrdEv (..),
    SizeOrdRel (..),
    SizeSort (..),
    SizeSubEv (..),
    SlotTag (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    kType,
    kVal,
    shiftE,
    tArrLifted,
    typeHeadLifted,
 )
import DHCore.Dep.Typing (Apart (..), CoHas, Entry (..), HasKind (..), HasType, HasTypeM (..), IsConcreteLev (..), IsConcreteRep (..), LookupEntry (..), SizeOrdHas (..), WfSig, liftedResult)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (NatInf (..), ltZeroSucc)
import Data.Relation.Rewriting.Dependent (OptStep (..))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10 :: Nat
n0 = Zero
n1 = Succ Zero
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n6 = Succ n5
n7 = Succ n6
n8 = Succ n7
n9 = Succ n8
n10 = Succ n9

uFlag :: Ty
uFlag = TTm (EMatch Unmatchable)

-- | Minimal signature with Peano Nat (index 0).
natSig :: Sig
natSig =
    MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]] : []

-- | Minimal signature with inductive SNat (index 0) and coinductive CoBox (index 1).
sizedCoreSig :: Sig
sizedCoreSig =
    MkDecl
        [kVal TSize]
        [ MkCon []
        , MkCon [SEx (kVal TSize), SSizeOrd SizeLt SortSize (TVar n0) (TVar n1), SField TMultMany (TApp (TCon n0) (TVar n0))]
        ]
        : MkCoDecl [kVal TSize, kType] [MkCon [SField TMultMany (TVar n0)]]
        : []

{- | Phase-2 signature exercising covariant inductive datatypes, contravariant
coinductive datatypes, nested size-covariant fields, coinductive limits, and
ill-polarized negative controls:
0: SNat (i :: Size)
1: SList (i :: Size) (a :: Type)
2: ESList (s :: ExtSize) (a :: Type)
3: BoxedSList (i :: Size) (a :: Type)
4: CoBox (i :: Size) (a :: Type)
5: Stream (i :: Size)
6: ExtStream (s :: ExtSize)
7: BadIndNeg (i :: Size)       -- inductive with contravariant size
8: BadCoPos (s :: ExtSize)     -- coinductive with covariant ExtSize
9: BadCoEx (s :: ExtSize)      -- coinductive with existential size bound
10: BadIndPrim (i :: Size)     -- inductive with unlifted-codomain arrow
-}
sizedPhase2Sig :: Sig
sizedPhase2Sig =
    [ MkDecl
        [kVal TSize]
        [ MkCon []
        , MkCon [SEx (kVal TSize), SSizeOrd SizeLt SortSize (TVar n0) (TVar n1), SField TMultMany (TApp (TCon n0) (TVar n0))]
        ]
    , MkDecl
        [kVal TSize, kType]
        [ MkCon []
        , MkCon
            [ SEx (kVal TSize)
            , SSizeOrd SizeLt SortSize (TVar n0) (TVar n2)
            , SField TMultMany (TVar n1)
            , SField TMultMany (TApp (TApp (TCon n1) (TVar n1)) (TVar n2))
            ]
        ]
    , MkDecl
        [kVal TExtSize, kType]
        [ MkCon []
        , MkCon
            [ SEx (kVal TSize)
            , SSizeOrd SizeLt SortExtSize (TVar n0) (TVar n2)
            , SField TMultMany (TVar n1)
            , SField TMultMany (TApp (TApp (TCon n2) (TSizeFin (TVar n1))) (TVar n2))
            ]
        ]
    , MkDecl
        [kVal TSize, kType]
        [MkCon [SField TMultMany (TApp (TApp (TCon n1) (TVar n1)) (TVar n0))]]
    , MkCoDecl
        [kVal TSize, kType]
        [MkCon [SField TMultMany (TVar n0)]]
    , MkCoDecl
        [kVal TSize]
        [MkCon [SField TMultMany TMatchability, SField TMultMany (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n1) (TCon n5))]]
    , MkCoDecl
        [kVal TExtSize]
        [MkCon [SField TMultMany TMatchability, SField TMultMany (TDelayed SortExtSize (TTm (EMatch Matchable)) (TVar n1) (TCon n5))]]
    , MkDecl
        [kVal TSize]
        [MkCon [SField TMultMany (tArrLifted ModeP uFlag TMultMany (TApp (TCon n0) (TVar n0)) TMatchability)]]
    , MkCoDecl
        [kVal TExtSize]
        [MkCon [SField TMultMany (TApp (TApp (TCon n2) (TVar n0)) TMatchability)]]
    , MkCoDecl
        [kVal TExtSize]
        [MkCon [SEx (kVal TSize), SSizeOrd SizeLt SortExtSize (TVar n0) (TVar n1), SField TMultMany (TDelayed SortExtSize (TTm (EMatch Matchable)) (TVar n1) (TCon n5))]]
    , MkDecl
        [kVal TSize]
        [MkCon [SField TMultMany (TArr ModeP uFlag TMultMany typeHeadLifted (TTypeHead SortType (TRepScalar SIntRep)) (TApp (TCon n0) (TVar n0)) (TPrim PInt))]]
    ]

-- | Fuel-bounded typed evaluator verifying preservation and forward erasure at every step.
evalCheck ::
    foreach (sig :: Sig) (fuel :: Nat) (e :: Expr) ->
    WfSig sig ->
    HasType sig [] e a ->
    Maybe Expr
evalCheck _ Zero _ _ _ = Nothing
evalCheck sig (Succ fuel) e ws de = case progress sig ws e de of
    Done _ -> Just e
    Next e' st -> case eraseStep sig e de st of
        OptZero -> evalCheck sig fuel e' ws (preserve sig ws e de st)
        OptOne _ -> evalCheck sig fuel e' ws (preserve sig ws e de st)

-- | Check, evaluate to a value with preservation & erasure, and test a predicate on the value.
acceptsAndEval :: Sig -> Expr -> (Expr -> Bool) -> Bool
acceptsAndEval sig e predVal = case wfSig sig of
    Nothing -> False
    Just ws -> case checkClosed sig e of
        Nothing -> False
        Just (Checked _ _ de) ->
            let fuel = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
             in case evalCheck sig fuel e ws de of
                    Nothing -> False
                    Just v -> derivSize de > 0 && predVal v && eraseTerm v == eraseTerm v

-- | Type-level proof: closed nominal coercion cannot equate %L and %P arrows.
noModeEqArr ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TArr ModeL uFlag TMultMany TypeHeadLifted TypeHeadLifted TMatchability TMatchability) (TArr ModeP uFlag TMultMany TypeHeadLifted TypeHeadLifted TMatchability TMatchability) ->
    Void
noModeEqArr sig ws co dco = absurdClosed sig ws co dco (ApartArrMode (NeqGt ltZeroSucc))

-- | Type-level proof: closed nominal coercion cannot equate %L and %P foralls.
noModeEqAll ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TAll ModeL uFlag KType (TVar n0)) (TAll ModeP uFlag KType (TVar n0)) ->
    Void
noModeEqAll sig ws co dco = absurdClosed sig ws co dco (ApartAllMode (NeqGt ltZeroSucc))

-- | Type-level proof: closed nominal coercion cannot equate %L and %P Pi types.
noModeEqPi ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TPi ModeL Required TMultMany TMatchability TMatchability) (TPi ModeP Required TMultMany TMatchability TMatchability) ->
    Void
noModeEqPi sig ws co dco = absurdClosed sig ws co dco (ApartPiMode (NeqGt ltZeroSucc))

-- | Check a closed expression with 'checkClosed' and force its derivation size.
accepts :: Sig -> Expr -> Bool
accepts sig e = case checkClosed sig e of
    Just (Checked _ _ d) -> derivSize d > 0
    Nothing -> False

-- | Reject an ill-typed closed expression with 'checkClosed' (assuming 'wfSig').
rejects :: Sig -> Expr -> Bool
rejects sig e = case wfSig sig of
    Nothing -> False
    Just _ -> case checkClosed sig e of
        Nothing -> True
        Just _ -> False

elevatedTests :: List (Tuple2 String Bool)
elevatedTests =
    [
        ( "elevated ModeOk -> logicalModeToSystemTSN bridges %L Nat identity to SNT"
        , case (wfSig natSig, checkLogicalSig natSig) of
            (Just ws, Just lsig) ->
                let lws = mkLogicalWfSig natSig ws lsig
                    dm :: ModeOk natSig [] [] ModeL (ELam ModeL TMultMany (TCon n0) (EVar n0)) (TArr ModeL uFlag TMultMany TypeHeadLifted TypeHeadLifted (TCon n0) (TCon n0))
                    dm =
                        MkModeOk
                            (TyLam KMultMany (ICRBoxed ICLev) (KCon LHere) (TyVar EHere) (fTyTCon n0) (liftedResult (KCon LHere)))
                            (MSLam (KCon LHere) (liftedResult (KCon LHere)) (MSVar EHere LMHere TMGeRefl :: ModeSideOk natSig (ETerm (TCon n0) : []) (ModeL : []) ModeL (EVar n0) (TCon n0)))
                 in case logicalModeToSystemTSN natSig (ELam ModeL TMultMany (TCon n0) (EVar n0)) (tArrLifted ModeL uFlag TMultMany (TCon n0) (TCon n0)) lws dm of
                        Just (MkCompiledSN _ _ tt _ hSys _ sn) -> hSys `seq` sn `seq` (tt == tt)
                        Nothing -> False
            _ -> False
        )
    ,
        ( "elevated SizeOrdHas soundness into U7 NatInf (Size0 <= SizeUp Size0 and Fin Size0 < Infty)"
        , let dLe :: SizeOrdHas [] [] (SOrdZeroLe (TSizeUp TSize0)) (TSizeLe SortSize TSize0 (TSizeUp TSize0))
              dLe = SO_ZeroLe (KSizeUp KSize0)
              dLt :: SizeOrdHas [] [] (SOrdFinInf TSize0) (TSizeLt SortExtSize TSize0 TSizeInfty)
              dLt = SO_FinInf KSize0
              okLe = case sizeOrdSound (SOrdZeroLe (TSizeUp TSize0)) dLe CF_ZeroLe of
                HoldsSizeLe h -> h `seq` True
              okLt = case sizeOrdSound (SOrdFinInf TSize0) dLt CF_FinInf of
                HoldsExtLt h -> h `seq` True
           in okLe
                && okLt
                && evalCoreSize (TSizeUp TSize0) == Succ Zero
                && evalCoreExtSize TSizeInfty == Infty
                && evalCoreExtSize (TSizeFin (TSizeUp TSize0)) == FinNat (Succ Zero)
        )
    ,
        ( "elevated TSizeMax non-injectivity: distinct arguments evaluate to equal ordinals"
        , evalCoreSize (TSizeMax TSize0 (TSizeUp TSize0)) == evalCoreSize (TSizeMax (TSizeUp TSize0) TSize0)
            && TSize0 /= TSizeUp TSize0
        )
    ,
        ( "elevated in-kernel declSizeVariances infers covariant SNat, contravariant Stream, and irrelevant CoBox"
        , let streamDecl = MkCoDecl [kVal TSize] [MkCon [SField TMultMany (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n0) (TCon n0))]]
           in case sizedCoreSig of
                (snatDecl : coboxDecl : []) ->
                    declSizeVariances snatDecl == [Pos]
                        && declSizeVariances streamDecl == [Neg]
                        && declSizeVariances coboxDecl == [Irr, Irr]
                _ -> False
        )
    ,
        ( "elevated kernel accepts %L lambda, EDelay, EForce, and ECoerceSize SubDelay"
        , let lamL = ELam ModeL TMultMany TMatchability (EVar n0)
              mkDelay =
                ETLam
                    ModeP
                    (kVal TSize)
                    ( EDelay
                        SortSize
                        (TVar n0)
                        (TCon n0)
                        (ETLam ModeP (kVal TSize) (ESizeOrdLam (TSizeLt SortSize (TVar n0) (TVar n1)) (ECon n0 n0 [TVar n1] [] [] [] [])))
                    )
              subDelay =
                ETLam
                    ModeP
                    (kVal TSize)
                    ( ETLam
                        ModeP
                        (kVal TSize)
                        ( ESizeOrdLam
                            (TSizeLe SortSize (TVar n0) (TVar n1))
                            ( ELam
                                ModeP
                                TMultMany
                                (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n2) (TCon n0))
                                ( ECoerceSize
                                    (EVar n0)
                                    ( SubDelay
                                        SortSize
                                        (TVar n3)
                                        (TVar n2)
                                        (TCon n0)
                                        (TCon n0)
                                        (SOrdVar n1)
                                        (SubRefl (TApp (TCon n0) (TVar n1)))
                                    )
                                )
                            )
                        )
                    )
           in accepts [] lamL && accepts sizedCoreSig mkDelay && accepts sizedCoreSig subDelay
        )
    ,
        ( "negative control: kernel rejects %L -> %P coercion cast"
        , rejects
            []
            ( ELam
                ModeP
                TMultMany
                (tArrLifted ModeL uFlag TMultMany TMatchability TMatchability)
                (ECast (EVar n0) (CoArr ModeP uFlag (CoRefl TMultMany) (CoRefl TMatchability) (CoRefl TMatchability)))
            )
        )
    ,
        ( "negative control: kernel rejects ill-kinded Infty <# Infty (bounded Size LHS)"
        , rejects
            []
            (ESizeOrdLam (TSizeLt SortExtSize TSizeInfty TSizeInfty) (EMatch Matchable))
        )
    ,
        ( "negative control: kernel rejects SizeUp Infty (SizeUp requires Size, not ExtSize)"
        , rejects
            []
            (ELam ModeP TMultMany (TSizeLe SortSize (TSizeUp TSizeInfty) TSize0) (EMatch Matchable))
        )
    ,
        ( "negative control: kernel rejects non-injective TSizeMax decomposition via CoDom"
        , rejects
            []
            ( ECoLam
                (TSizeMax TSize0 (TSizeUp TSize0))
                (TSizeMax (TSizeUp TSize0) TSize0)
                (ECast (EMatch Matchable) (CoDom (CoVar n0)))
            )
        )
    ,
        ( "Phase 2 SubCov: widens SNat, SList, ESList, and nested BoxedSList with preservation & erasure"
        , let s0 = TSize0
              s1 = TSizeUp s0
              s2 = TSizeUp s1
              -- SNat: SSucc @s1 @s0 (s0 <# s1) (SZ @s0) coerced to SNat s2
              snat1 = ECon n0 n1 [s1] [TagTyK, TagCo, TagTm] [s0] [RASizeOrd (SOrdUpLt s0)] [ECon n0 n0 [s0] [] [] [] []]
              widenSNat = ECoerceSize snat1 (SubCov SortSize n0 [] [] s1 s2 (SOrdLtToLe (SOrdUpLt s1)))
              -- SList: SCons @s1 @Matchability @s0 (s0 <# s1) Matchable (SNil @s0 @Matchability) -> SList s2 Matchability
              slist1 = ECon n1 n1 [s1, TMatchability] [TagTyK, TagCo, TagTm, TagTm] [s0] [RASizeOrd (SOrdUpLt s0)] [EMatch Matchable, ECon n1 n0 [s0, TMatchability] [] [] [] []]
              widenSList = ECoerceSize slist1 (SubCov SortSize n1 [] [TMatchability] s1 s2 (SOrdLtToLe (SOrdUpLt s1)))
              -- ESList: ESCons @(Fin s1) @Matchability @s0 (s0 <# Fin s1) Matchable (ESNil @(Fin s0) @Matchability) -> ESList Infty Matchability
              eslist1 = ECon n2 n1 [TSizeFin s1, TMatchability] [TagTyK, TagCo, TagTm, TagTm] [s0] [RASizeOrd (SOrdFinLt (SOrdUpLt s0))] [EMatch Unmatchable, ECon n2 n0 [TSizeFin s0, TMatchability] [] [] [] []]
              widenESList = ECoerceSize eslist1 (SubCov SortExtSize n2 [] [TMatchability] (TSizeFin s1) TSizeInfty (SOrdLeInf (TSizeFin s1)))
              -- Nested BoxedSList: MkBoxed @s1 @Matchability slist1 -> BoxedSList s2 Matchability
              boxed1 = ECon n3 n0 [s1, TMatchability] [TagTm] [] [] [slist1]
              widenBoxed = ECoerceSize boxed1 (SubCov SortSize n3 [] [TMatchability] s1 s2 (SOrdLtToLe (SOrdUpLt s1)))
              isConAt d ts (ECon d' _ ts' _ _ _ _) = d == d' && ts == ts'
              isConAt _ _ _ = False
           in acceptsAndEval sizedPhase2Sig widenSNat (isConAt n0 [s2])
                && acceptsAndEval sizedPhase2Sig widenSList (isConAt n1 [s2, TMatchability])
                && acceptsAndEval sizedPhase2Sig widenESList (isConAt n2 [TSizeInfty, TMatchability])
                && acceptsAndEval sizedPhase2Sig widenBoxed (isConAt n3 [s2, TMatchability])
        )
    ,
        ( "Phase 2 SubContra: narrows coinductive CoBox, Stream (Size), and ExtStream (ExtSize) and forces tail"
        , let s0 = TSize0
              s1 = TSizeUp s0
              s2 = TSizeUp s1
              -- CoBox (irrelevant Size parameter): narrows CoBox s2 Matchability -> CoBox s0 Matchability
              cobox2 = ECon n4 n0 [s2, TMatchability] [TagTm] [] [] [EMatch Matchable]
              narrowCoBox = ECoerceSize cobox2 (SubContra SortSize n4 [] [TMatchability] s2 s0 (SOrdZeroLe s2))
              -- Constant finite Stream at any size i: MkStream @i Matchable (delay @i (\@j ev -> MkStream @j ...))
              mkStreamAt =
                EFix
                    (TAll ModeP uFlag (kVal TSize) (TApp (TCon n5) (TVar n0)))
                    ( ETLam
                        ModeP
                        (kVal TSize)
                        ( ECon
                            n5
                            n0
                            [TVar n0]
                            [TagTm, TagTm]
                            []
                            []
                            [ EMatch Matchable
                            , EDelay
                                SortSize
                                (TVar n0)
                                (TCon n5)
                                ( ETLam
                                    ModeP
                                    (kVal TSize)
                                    ( ESizeOrdLam
                                        (TSizeLt SortSize (TVar n0) (TVar n1))
                                        (ETApp (EVar n3) (TVar n1))
                                    )
                                )
                            ]
                        )
                    )
              -- Narrow Stream s2 -> Stream s1, then extract & force tail at s0 <# s1
              narrowStream = ECoerceSize (ETApp mkStreamAt s2) (SubContra SortSize n5 [] [] s2 s1 (SOrdLtToLe (SOrdUpLt s1)))
              forceNarrowed =
                ECase
                    TMultMany
                    narrowStream
                    (TApp (TCon n5) s0)
                    [ ELam
                        ModeP
                        TMultMany
                        TMatchability
                        ( ELam
                            ModeP
                            TMultMany
                            (TDelayed SortSize (TTm (EMatch Matchable)) s1 (TCon n5))
                            (EForce s0 (SOrdUpLt s0) (EVar n0))
                        )
                    ]
              isConAt d ts (ECon d' _ ts' _ _ _ _) = d == d' && ts == ts'
              isConAt _ _ _ = False
           in acceptsAndEval sizedPhase2Sig narrowCoBox (isConAt n4 [s0, TMatchability])
                && acceptsAndEval sizedPhase2Sig forceNarrowed (isConAt n5 [s0])
        )
    ,
        ( "Phase 2 ECloseCo: closes ExtStream (Fin i) to ExtStream Infty, forces tail, and pushes through CCTArr"
        , let s0 = TSize0
              mkStreamAt =
                EFix
                    (TAll ModeP uFlag (kVal TSize) (TApp (TCon n5) (TVar n0)))
                    ( ETLam
                        ModeP
                        (kVal TSize)
                        ( ECon
                            n5
                            n0
                            [TVar n0]
                            [TagTm, TagTm]
                            []
                            []
                            [ EMatch Matchable
                            , EDelay
                                SortSize
                                (TVar n0)
                                (TCon n5)
                                ( ETLam
                                    ModeP
                                    (kVal TSize)
                                    ( ESizeOrdLam
                                        (TSizeLt SortSize (TVar n0) (TVar n1))
                                        (ETApp (EVar n3) (TVar n1))
                                    )
                                )
                            ]
                        )
                    )
              -- ExtStream body in [EType (KTy TSize)]: MkExtStream @(Fin i) Matchable (delay @(Fin i) (\@j ev -> mkStreamAt @j))
              extStreamBody =
                ECon
                    n6
                    n0
                    [TSizeFin (TVar n0)]
                    [TagTm, TagTm]
                    []
                    []
                    [ EMatch Unmatchable
                    , EDelay
                        SortExtSize
                        (TSizeFin (TVar n0))
                        (TCon n5)
                        ( ETLam
                            ModeP
                            (kVal TSize)
                            ( ESizeOrdLam
                                (TSizeLt SortExtSize (TVar n0) (TSizeFin (TVar n1)))
                                (ETApp mkStreamAt (TVar n1))
                            )
                        )
                    ]
              extStreamTgt = CCTCon n6 [] [] [[CCSlotFresh, CCSlotClose (CCTDelay (TTm (EMatch Matchable)) (TCon n5))]]
              closedInf = ECloseCo extStreamTgt extStreamBody
              -- Extract the Delayed Infty tail from closedInf and force it at s0 <# Infty!
              forceClosedTail =
                ECase
                    TMultMany
                    closedInf
                    (TApp (TCon n5) s0)
                    [ ELam
                        ModeP
                        TMultMany
                        TMatchability
                        ( ELam
                            ModeP
                            TMultMany
                            (TDelayed SortExtSize (TTm (EMatch Matchable)) TSizeInfty (TCon n5))
                            (EForce s0 (SOrdFinInf s0) (EVar n0))
                        )
                    ]
              -- Narrow ExtStream Infty -> ExtStream (Fin s0) via SubContra!
              narrowClosed = ECoerceSize closedInf (SubContra SortExtSize n6 [] [] TSizeInfty (TSizeFin s0) (SOrdLeInf (TSizeFin s0)))
              -- CCTArr: close (\x -> extStreamBody) : Matchability -> ExtStream Infty, then apply to Matchable!
              arrTgt = CCTArr ModeP uFlag TMultMany TMatchability extStreamTgt
              closedArrApp = EApp (ECloseCo arrTgt (ELam ModeP TMultMany TMatchability (shiftE Zero extStreamBody))) (EMatch Matchable)
              isConAt d ts (ECon d' _ ts' _ _ _ _) = d == d' && ts == ts'
              isConAt _ _ _ = False
           in acceptsAndEval sizedPhase2Sig closedInf (isConAt n6 [TSizeInfty])
                && acceptsAndEval sizedPhase2Sig forceClosedTail (isConAt n5 [s0])
                && acceptsAndEval sizedPhase2Sig narrowClosed (isConAt n6 [TSizeFin s0])
                && acceptsAndEval sizedPhase2Sig closedArrApp (isConAt n6 [TSizeInfty])
        )
    ,
        ( "negative controls: fail-closed rejection of ill-polarized SubCov/SubContra and unsound ECloseCo"
        , let s0 = TSize0
              s1 = TSizeUp s0
              snat0 = ECon n0 n0 [s0] [] [] [] []
              cobox1 = ECon n4 n0 [s1, TMatchability] [TagTm] [] [] [EMatch Matchable]
              badIndNeg0 = ECon n7 n0 [s0] [TagTm] [] [] [ELam ModeP TMultMany (TApp (TCon n0) s0) (EMatch Matchable)]
              badCoPosInf = ECon n8 n0 [TSizeInfty] [TagTm] [] [] [ECon n2 n0 [TSizeInfty, TMatchability] [] [] [] []]
              badIndPrim0 = ECon n10 n0 [s0] [TagTm] [] [] [ELam ModeP TMultMany (TApp (TCon n0) s0) (ELit (LInt (Nonnegative BZero)))]
              extTgtOnInd = CCTCon n2 [] [TMatchability] [[], [CCSlotFresh, CCSlotFresh, CCSlotFresh, CCSlotFresh]]
              extTgtBadPlan = CCTCon n6 [] [] [[CCSlotFresh, CCSlotFresh]]
              extTgtOnBadCoPos = CCTCon n8 [] [] [[CCSlotFresh]]
              extTgtOnBadCoEx = CCTCon n9 [] [] [[CCSlotFresh, CCSlotFresh, CCSlotClose (CCTDelay (TTm (EMatch Matchable)) (TCon n5))]]
              extTgtOnSizeParam = CCTCon n5 [] [] [[CCSlotFresh, CCSlotClose (CCTDelay (TTm (EMatch Matchable)) (TCon n5))]]
              esNilBody = ECon n2 n0 [TSizeFin (TVar n0), TMatchability] [] [] [] []
              badCoPosBody = ECon n8 n0 [TSizeFin (TVar n0)] [TagTm] [] [] [esNilBody]
              badCoExBody =
                ECon
                    n9
                    n0
                    [TSizeFin (TVar n0)]
                    [TagTyK, TagCo, TagTm]
                    [TSize0]
                    [RASizeOrd (SOrdFinLt (SOrdUpLt TSize0))]
                    [EDelay SortExtSize (TSizeFin (TVar n0)) (TCon n5) (ETLam ModeP (kVal TSize) (ESizeOrdLam (TSizeLt SortExtSize (TVar n0) (TSizeFin (TVar n1))) (ECon n5 n0 [TVar n1] [TagTm, TagTm] [] [] [EMatch Matchable, EDelay SortSize (TVar n1) (TCon n5) (ETLam ModeP (kVal TSize) (ESizeOrdLam (TSizeLt SortSize (TVar n0) (TVar n1)) (EVar n0)))])))]
              -- 1. SubCov on MkCoDecl (CoBox) must fail
              r1 = rejects sizedPhase2Sig (ECoerceSize cobox1 (SubCov SortSize n4 [] [TMatchability] s1 (TSizeUp s1) (SOrdLtToLe (SOrdUpLt s1))))
              -- 2. SubContra on MkDecl (SNat) must fail
              r2 = rejects sizedPhase2Sig (ECoerceSize snat0 (SubContra SortSize n0 [] [] s0 s0 (SOrdReflLe SortSize s0)))
              -- 3. SubCov on contravariant inductive BadIndNeg must fail
              r3 = rejects sizedPhase2Sig (ECoerceSize badIndNeg0 (SubCov SortSize n7 [] [] s0 s1 (SOrdLtToLe (SOrdUpLt s0))))
              -- 4. SubContra on covariant coinductive BadCoPos must fail
              r4 = rejects sizedPhase2Sig (ECoerceSize badCoPosInf (SubContra SortExtSize n8 [] [] TSizeInfty (TSizeFin s0) (SOrdLeInf (TSizeFin s0))))
              -- 5. SubCov on unlifted-codomain arrow BadIndPrim must fail
              r5 = rejects sizedPhase2Sig (ECoerceSize badIndPrim0 (SubCov SortSize n10 [] [] s0 s1 (SOrdLtToLe (SOrdUpLt s0))))
              -- 6. SubCov with reversed ordering evidence (j <=# i instead of i <=# j) must fail
              r6 = rejects sizedPhase2Sig (ECoerceSize snat0 (SubCov SortSize n0 [] [] s0 s1 (SOrdReflLe SortSize s0)))
              -- 7. SubContra with reversed ordering evidence (i <=# j instead of j <=# i) must fail
              r7 = rejects sizedPhase2Sig (ECoerceSize cobox1 (SubContra SortSize n4 [] [TMatchability] s0 s1 (SOrdLtToLe (SOrdUpLt s0))))
              -- 8. ECloseCo on inductive MkDecl (ESList) must fail
              r8 = rejects sizedPhase2Sig (ECloseCo extTgtOnInd esNilBody)
              -- 9. ECloseCo on covariant coinductive BadCoPos must fail
              r9 = rejects sizedPhase2Sig (ECloseCo extTgtOnBadCoPos badCoPosBody)
              -- 10. ECloseCo with CCSlotFresh on field mentioning s (ExtStream tail) must fail
              r10 = rejects sizedPhase2Sig (ECloseCo extTgtBadPlan (ECon n6 n0 [TSizeFin (TVar n0)] [TagTm, TagTm] [] [] [EMatch Matchable, EDelay SortExtSize (TSizeFin (TVar n0)) (TCon n5) (ETLam ModeP (kVal TSize) (ESizeOrdLam (TSizeLt SortExtSize (TVar n0) (TSizeFin (TVar n1))) (ECon n5 n0 [TVar n1] [TagTm, TagTm] [] [] [EMatch Matchable, EDelay SortSize (TVar n1) (TCon n5) (ETLam ModeP (kVal TSize) (ESizeOrdLam (TSizeLt SortSize (TVar n0) (TVar n1)) (EVar n0)))])))]))
              -- 11. ECloseCo on BadCoEx (existential size bound mentioning s) must fail
              r11 = rejects sizedPhase2Sig (ECloseCo extTgtOnBadCoEx badCoExBody)
              -- 12. ECloseCo on non-ExtSize parameter (Stream :: Size -> Type) must fail
              r12 = rejects sizedPhase2Sig (ECloseCo extTgtOnSizeParam (ECon n5 n0 [TVar n0] [TagTm, TagTm] [] [] [EMatch Matchable, EDelay SortSize (TVar n0) (TCon n5) (ETLam ModeP (kVal TSize) (ESizeOrdLam (TSizeLt SortSize (TVar n0) (TVar n1)) (EVar n0)))]))
           in r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 && r10 && r11 && r12
        )
    ]
