{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -freduction-depth=500 -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Runtime checks and type-checking controls for the consistency-free
semantic model of function extensionality ("DHCore.Dep.FunExt.*").

The runtime examples inspect semantic witnesses. The unused refutation
bindings check theorem types with impossible premises during compilation.
-}
module FunExtModel (funExtModelTests, main) where

import Control.Monad (unless)
import DHCore.Arith (LE (..), Neq (..))
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseCoerFree (CoerAt (..), coerNoVarKind)
import DHCore.Dep.Fresh (fTyTCon)
import DHCore.Dep.FunExt.ClosedErase (CoerCtx (..), parNomStarBeta, shiftUClosed, substUClosed)
import DHCore.Dep.FunExt.FixUnfold (
    eraseUnfoldNatFixN,
    eraseUnfoldNatFixR,
    unfoldNatFixN,
    unfoldNatFixR,
 )
import DHCore.Dep.FunExt.Fundamental (
    CPModeOk (..),
    FundTermRes (..),
    funExtBoolErasedCanonical,
    funExtClosedCoSound,
    funExtClosedRCoSound,
    funExtEmptyConsistent,
    funExtNatErasedCanonical,
    funExtRefutesClosedApart,
    funExtRefutesClosedApartR,
    funExtSemStep,
    fundTerm,
    uBulletClosed,
 )
import DHCore.Dep.FunExt.GroundArrow (GroundDatatype (..), GroundDecl (..), GroundSettlement (..), GroundValue (..))
import DHCore.Dep.FunExt.IdxEq (
    AllObservationsList (..),
    IdxEq (..),
    IdxKindF (..),
    allObsConCong,
    idxEqOfJoin,
    idxEqSym,
    idxEqTrans,
 )
import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..))
import DHCore.Dep.FunExt.Overlay (
    AppFiniteOk (..),
    FCallArgs (..),
    FCoFunExtPremise (..),
    FCoHas (..),
    FCoKind (..),
    FHasKind (..),
    FHasType (..),
    FProArgs (..),
    FRCoHas (..),
    FTelKinds (..),
    MaskFree (..),
    ModeLRestriction (..),
    TermBinderKind (..),
    VarStatus (..),
    exprVarsFinite,
    fHasTypeToHasType,
    isClosedG1RKind,
    isFiniteStatus,
    isGroundType,
    letGroundStatus,
    letOtherStatus,
    modeLRestrictionCheck,
    rdepAllowInTy,
 )
import DHCore.Dep.FunExt.SemRel (
    ClosingPair (..),
    EqOrientation (..),
    NominalEqDecl (..),
    SemRel (..),
    SemRelArr (..),
    UBulletU,
    WorldPushout (..),
    WorldWk (..),
    semRelEmptyVoid,
    worldWkPushout,
 )
import DHCore.Dep.FunExt.TyEq (
    FunExtWorld (..),
    LeafRel (..),
    TyEq (..),
    TyEqLeaf (..),
    tyEqRefl,
    tyEqRefutesApart,
    tyEqStrengthenWk,
 )
import DHCore.Dep.FunExt.World (CoerWk (..))
import DHCore.Dep.Logical.FixNatSyntax (natFixN (..), natFixR (..))
import DHCore.Dep.Par (ParNomStar, joinNomRefl, starNomTarget, stepParNom)
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), FieldsOf (..), Lookup (..), MultProd (..), Sig, Slot (..), lookupAlgInd)
import DHCore.Dep.Step (Step (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    KType,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    kType,
    kVal (..),
    reflect (..),
    tArrLifted,
    tConApp (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
    Apart (..),
    CoHas (..),
    Entry (..),
    FieldMultsOk (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    KArgs (..),
    KFields (..),
    LookupEntry (..),
    SlotMultsOk (..),
    SlotsOkM (..),
    TypeRetKind (..),
    WfResultKind (..),
    icrLifted,
    kArrLifted,
    liftedResult,
    relCtx (..),
    wfKTyLifted,
 )
import DHCore.Dep.Untyped (U (..))
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Unit)
import System.Exit (exitFailure)

--------------------------------------------------------------------------------
-- Shared fragment-F signature: Empty (0), Bool (1), Nat (2), Eq (3)
--------------------------------------------------------------------------------

dEmpty, dBool, dNat, dEq :: Nat
dEmpty = Zero
dBool = Succ Zero
dNat = Succ (Succ Zero)
dEq = Succ (Succ (Succ Zero))

-- | Fragment-F test signature with Empty, Bool, Nat, and nominal equality.
sigF :: Sig
sigF =
    [ MkDecl [] []
    , MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon dNat)]]
    , MkDecl
        [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))), KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero), KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ Zero))]
        [MkCon [SEq (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ (Succ Zero)))) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ (Succ Zero)))) (MkEqn (TVar Zero) (TVar (Succ Zero)))]]
    ]

emptyDecl :: GroundDecl sigF EmptyDatatype dEmpty
emptyDecl = GroundEmptyDecl LHere

boolDecl :: GroundDecl sigF BoolDatatype dBool
boolDecl = GroundBoolDecl (LThere LHere)

natDecl :: GroundDecl sigF NatDatatype dNat
natDecl = GroundNatDecl (LThere (LThere LHere))

eqDecl :: NominalEqDecl sigF dEq
eqDecl = MkNominalEqDecl EqOrientBA (LThere (LThere (LThere LHere)))

boolFalse, boolTrue :: Expr
boolFalse = ECon dBool Zero [] [] [] [] []
boolTrue = ECon dBool (Succ Zero) [] [] [] [] []

natZero :: Expr
natZero = ECon dNat Zero [] [] [] [] []

natOne :: Expr
natOne = ECon dNat (Succ Zero) [] [TagTm] [] [] [natZero]

natTwo :: Expr
natTwo = ECon dNat (Succ Zero) [] [TagTm] [] [] [natOne]

type BoolArrL = TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon dBool) (TCon dBool)
natArrL :: Ty
natArrL = TArr ModeL (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon dNat) (TCon dNat)

--------------------------------------------------------------------------------
-- Test 1: ClosedErase and IdxEq
--------------------------------------------------------------------------------

testClosedEraseAndIdxEq :: IO Bool
testClosedEraseAndIdxEq =
    case (shiftUClosed Zero UBulletU uBulletClosed, substUClosed Zero (UCon (Succ dBool) Zero []) UBulletU uBulletClosed) of
        (Refl, Refl) ->
            let okObs :: Bool
                okObs = case idxEqOfJoin sigF (eraseE natZero) (eraseE natZero) (IKFData natDecl) joinNomRefl of
                    IEData _ obsZ ->
                        case allObsConCong sigF (Succ dNat) (Succ Zero) [eraseE natZero] [eraseE natZero] (AOLCons obsZ AOLNil) (Succ Zero) of
                            ObserveSucc fwd _ -> case fwd (Succ dNat) (Succ Zero) [eraseE natZero] StarRefl of
                                MatchConstructor _ _ _ -> True
                okBool :: Bool
                okBool =
                    case idxEqOfJoin sigF (eraseE boolFalse) (eraseE boolFalse) (IKFData boolDecl) joinNomRefl of
                        ieBool ->
                            case idxEqTrans sigF (eraseE boolFalse) (idxEqSym ieBool) ieBool of
                                IEData _ obs -> case obs (Succ Zero) of
                                    ObserveSucc fwd _ -> case fwd (Succ dBool) Zero [] StarRefl of
                                        MatchConstructor _ _ _ -> True
             in pure (okObs && okBool)

--------------------------------------------------------------------------------
-- Test 2: World pushout and TyEq strengthening
--------------------------------------------------------------------------------

testWorldAndTyEq :: IO Bool
testWorldAndTyEq =
    let refuteApart :: TyEq sigF [] (TPro dBool Zero [] []) (TPro dBool (Succ Zero) [] []) -> Void
        refuteApart eq = tyEqRefutesApart sigF [] (TPro dBool Zero [] []) (TPro dBool (Succ Zero) [] []) eq (ApartPro (NeqLt (LESucc LEZero)))
        -- GHC checks the refutation at its impossible premise type.
        _ = refuteApart
     in case worldWkPushout sigF [] [] [] [] [] WEmpty WWId WWId of
            MkWorldPushout _ _ _ _ _ _ ->
                case tyEqStrengthenWk sigF [] [] [] (TCon dBool) (TCon dBool) CoerCtxNil CWId (tyEqRefl sigF [] (TCon dBool)) of
                    MkTyEq _ Refl Refl _ -> pure True

--------------------------------------------------------------------------------
-- Test 3: SemRel and vacuous Empty ->L Bool function
--------------------------------------------------------------------------------

emptyToBool :: Expr
emptyToBool = ELam ModeL TMultMany (TCon dEmpty) (ECase TMultMany (EVar Zero) (TCon dBool) [])

fEmptyToBool :: FHasType sigF [] [] emptyToBool (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon dEmpty) (TCon dBool))
fEmptyToBool =
    FTyLam
        (TBKLogGround emptyDecl)
        FKMultMany
        (FKGroundCon emptyDecl (KCon LHere))
        Refl
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        ( FTyCaseEmpty
            LHere
            KMultMany
            (FTyVar EHere)
            (FKGroundCon boolDecl (KCon (LThere LHere)))
            Refl
        )
        (fTyTCon dBool)

testSemRelAndEmpty :: IO Bool
testSemRelAndEmpty =
    let checkEmptySem :: SemRel sigF [] (TCon dEmpty) u1 u2 -> Void
        checkEmptySem = semRelEmptyVoid emptyDecl
        checkEmptyClosed :: foreach (e :: Expr) -> FHasType sigF [] [] e (TCon dEmpty) -> Void
        checkEmptyClosed e de = funExtEmptyConsistent sigF dEmpty e emptyDecl de
        -- GHC checks these refutations during compilation.
        _ = (checkEmptySem, checkEmptyClosed)
     in case fundTerm sigF [] [] [] [] [] [] [] emptyToBool (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon dEmpty) (TCon dBool)) fEmptyToBool CPModeId (CPId WEmpty WWId) of
            MkFundTermRes _ _ _ (MkSemRel _ Refl srAt) -> case srAt of
                SRArr _ _ _ -> pure True

--------------------------------------------------------------------------------
-- Test 4: Overlay positive and negative controls (G1-R, R7, Q1=(B), R-Dep)
--------------------------------------------------------------------------------

testOverlayControls :: IO Bool
testOverlayControls = do
    let groundDs :: List Nat
        groundDs = [dEmpty, dBool, dNat]
        posG1R =
            [ isClosedG1RKind groundDs kType
            , isClosedG1RKind groundDs (kVal (TCon dEmpty))
            , isClosedG1RKind groundDs (kVal (TCon dBool))
            , isClosedG1RKind groundDs (kVal (TCon dNat))
            , isClosedG1RKind groundDs (kVal TMatchability)
            , isClosedG1RKind groundDs (kVal TMultiplicity)
            , isClosedG1RKind groundDs (kVal (tArrLifted ModeL (TTm (EMatch Unmatchable)) TMultMany (TCon dBool) (TCon dNat)))
            ]
        negG1R =
            [ not (isClosedG1RKind groundDs (kVal (TCon dEq)))
            , not (isClosedG1RKind groundDs (kVal (tConApp dEq [TCon dBool, TPro dBool Zero [] [], TPro dBool Zero [] []])))
            , not (isClosedG1RKind groundDs (kVal (tArrLifted ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon dBool) (TCon dBool))))
            , not (isClosedG1RKind groundDs (kVal (tArrLifted ModeL (TTm (EMatch Unmatchable)) TMultMany (tArrLifted ModeL (TTm (EMatch Unmatchable)) TMultMany (TCon dBool) (TCon dBool)) (TCon dBool))))
            , not (isClosedG1RKind groundDs (kVal (TAll ModeP (TTm (EMatch Unmatchable)) kType (TVar Zero))))
            , not (isGroundType groundDs (TCon dEq))
            ]
        r7Checks =
            [ modeLRestrictionCheck groundDs ModeL (TCon dBool)
            , modeLRestrictionCheck groundDs ModeL (TCon dNat)
            , modeLRestrictionCheck groundDs ModeP (tArrLifted ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon dBool) (TCon dBool))
            , not (modeLRestrictionCheck groundDs ModeL (tArrLifted ModeL (TTm (EMatch Unmatchable)) TMultMany (TCon dBool) (TCon dBool)))
            , not (modeLRestrictionCheck groundDs ModeL (TCon dEq))
            ]
        q1bChecks =
            [ isFiniteStatus VSFiniteGround
            , isFiniteStatus VSFiniteOther
            , not (isFiniteStatus VSProgGround)
            , not (isFiniteStatus VSProgOther)
            , not (isFiniteStatus VSCoer)
            , exprVarsFinite [VSFiniteGround] (EVar Zero)
            , exprVarsFinite [VSProgOther, VSFiniteGround] (EVar (Succ Zero))
            , not (exprVarsFinite [VSProgOther] (EVar Zero))
            , not (exprVarsFinite [VSProgGround] (EVar Zero))
            , case letOtherStatus [VSProgOther] (EVar Zero) of
                VSProgOther -> True
                _ -> False
            , case letGroundStatus [VSProgOther] (EVar Zero) of
                VSProgGround -> True
                _ -> False
            , case letGroundStatus [VSFiniteGround] (EVar Zero) of
                VSFiniteGround -> True
                _ -> False
            , rdepAllowInTy VSFiniteGround
            , rdepAllowInTy VSProgGround
            , rdepAllowInTy VSCoer
            , not (rdepAllowInTy VSProgOther)
            , not (rdepAllowInTy VSFiniteOther)
            ]
    pure (andList posG1R && andList negG1R && andList r7Checks && andList q1bChecks)

andList :: List Bool -> Bool
andList [] = True
andList (b : bs) = case b of
    True -> andList bs
    False -> False

--------------------------------------------------------------------------------
-- Test 5: FixUnfold open unfolding identities (natFixN and natFixR)
--------------------------------------------------------------------------------

idNatFixN :: Expr
idNatFixN =
    EFix
        natArrL
        ( ELam
            ModeL
            TMultMany
            (TCon dNat)
            ( ECase
                TMultMany
                (EVar Zero)
                (TCon dNat)
                [ natZero
                , ELam ModeP TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EApp (EVar (Succ (Succ Zero))) (EVar Zero)])
                ]
            )
        )

testFixUnfold :: IO Bool
testFixUnfold =
    case unfoldNatFixN dNat (natFixN dNat natArrL ModeL TMultMany [] TMultMany (TCon dNat) natZero ModeP TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero])) ModeL TMultMany [] TMultMany (TCon dNat) natZero ModeP TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero]) of
        Refl ->
            case eraseUnfoldNatFixN dNat (natFixN dNat natArrL ModeL TMultMany [] TMultMany (TCon dNat) natZero ModeP TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero])) ModeL TMultMany [] TMultMany (TCon dNat) natZero ModeP TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero]) of
                Refl ->
                    case unfoldNatFixR dNat (natFixR dNat (TPi ModeL Required TMultMany (TCon dNat) (TCon dNat)) ModeL Required TMultMany [] TMultMany (TVar Zero) (CoRefl (TVar Zero)) (TCon dNat) natZero ModeP Required TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero])) ModeL Required TMultMany [] TMultMany (TVar Zero) (CoRefl (TVar Zero)) (TCon dNat) natZero ModeP Required TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero]) of
                        Refl ->
                            case eraseUnfoldNatFixR dNat (natFixR dNat (TPi ModeL Required TMultMany (TCon dNat) (TCon dNat)) ModeL Required TMultMany [] TMultMany (TVar Zero) (CoRefl (TVar Zero)) (TCon dNat) natZero ModeP Required TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero])) ModeL Required TMultMany [] TMultMany (TVar Zero) (CoRefl (TVar Zero)) (TCon dNat) natZero ModeP Required TMultMany (TCon dNat) (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero]) of
                                Refl -> pure True

--------------------------------------------------------------------------------
-- Test 6: Corollaries 2 & 3 (Bool canonicity, FTyFixNat Nat canonicity, Co soundness)
--------------------------------------------------------------------------------

notBool :: Expr
notBool = ELam ModeL TMultMany (TCon dBool) (ECase TMultMany (EVar Zero) (TCon dBool) [boolTrue, boolFalse])

fNotBool :: FHasType sigF [] [] notBool BoolArrL
fNotBool =
    FTyLam
        (TBKLogGround boolDecl)
        FKMultMany
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        ( FTyCaseBool
            (LThere LHere)
            KMultMany
            (FTyVar EHere)
            (FKGroundCon boolDecl (KCon (LThere LHere)))
            Refl
            (FTyConBoolTrue (LThere LHere))
            (FTyConBoolFalse (LThere LHere))
        )
        (fTyTCon dBool)

fNotTrue :: FHasType sigF [] [] (EApp notBool boolTrue) (TCon dBool)
fNotTrue = FTyApp fNotBool (FTyConBoolTrue (LThere LHere)) (AppFiniteL Refl)

-- | Kernel typing for 'idNatFixN' (used inside 'FTyFixNat').
kNatArrL :: HasKind sigF g natArrL KType
kNatArrL = kArrLifted (KTm (toIrrel TyMatch) (liftedResult KMatchability) Refl) KMultMany (KCon (LThere (LThere LHere))) (KCon (LThere (LThere LHere)))

kIdNatFixN :: HasType sigF [] idNatFixN natArrL
kIdNatFixN =
    TyFix
        kNatArrL
        ( TyLam
            KMultMany
            icrLifted
            (KCon (LThere (LThere LHere)))
            ( TyCase
                KMultMany
                (TyVar EHere)
                (lookupAlgInd (LThere (LThere LHere)))
                KArgsNil
                (liftedResult (KCon (LThere (LThere LHere))))
                ( AltsCons
                    SlotMultsNil
                    (TyCon (lookupAlgInd (LThere (LThere LHere))) LHere KArgsNil SlotsNil)
                    ( AltsCons
                        (SlotMultsField MPManyL SlotMultsNil)
                        ( TyLam
                            KMultMany
                            icrLifted
                            (KCon (LThere (LThere LHere)))
                            ( TyCon
                                (lookupAlgInd (LThere (LThere LHere)))
                                (LThere LHere)
                                KArgsNil
                                (SlotsField (KCon (LThere (LThere LHere))) (TyApp (TyVar (EThere (EThere EHere))) (TyVar EHere)) SlotsNil)
                            )
                            (fTyTCon dNat)
                            (liftedResult (KCon (LThere (LThere LHere))))
                        )
                        AltsNil
                    )
                )
            )
            (fTyTCon dNat)
            (liftedResult (KCon (LThere (LThere LHere))))
        )

fIdNatFixN :: FHasType sigF [] [] idNatFixN natArrL
fIdNatFixN =
    FTyFixNat
        (Is dNat)
        (Is TMultMany)
        (Is natArrL)
        (Is ModeL)
        (Is TMultMany)
        (Is [])
        (Is (TCon dNat))
        (Is TMultMany)
        (Is (TCon dNat))
        (Is natZero)
        (Is ModeP)
        (Is TMultMany)
        (Is (TCon dNat))
        (Is (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero]))
        (Is (TTm (EMatch Unmatchable)))
        (Is TMultMany)
        (LThere (LThere LHere))
        kIdNatFixN
        FTelNil
        (TBKProgGround natDecl)
        (FKGroundCon natDecl (KCon (LThere (LThere LHere))))
        Refl
        (FKArr (MLRLog natDecl) (FKMatch Unmatchable) FKMultMany (FKGroundCon natDecl (KCon (LThere (LThere LHere)))) (FKGroundCon natDecl (KCon (LThere (LThere LHere)))) Refl Refl)
        (FTyConNatZero (LThere (LThere LHere)))
        (FTyConNatSucc (LThere (LThere LHere)) (FTyVar EHere))

fIdNatTwo :: FHasType sigF [] [] (EApp idNatFixN natTwo) (TCon dNat)
fIdNatTwo =
    FTyApp
        fIdNatFixN
        (FTyConNatSucc (LThere (LThere LHere)) (FTyConNatSucc (LThere (LThere LHere)) (FTyConNatZero (LThere (LThere LHere)))))
        (AppFiniteL Refl)

-- | The retained arrow of the Nat recursor.
retNatArrow :: Ty
retNatArrow = TPi ModeL Specified TMultMany (TCon dNat) (TCon dNat)

-- | Retained Nat recursion with base one and successor of the recursive result.
retNatFix :: Expr
retNatFix =
    EFix
        retNatArrow
        ( ELamR
            ModeL
            Specified
            TMultMany
            (TCon dNat)
            ( ECaseR
                TMultMany
                (TVar Zero)
                (EVar Zero)
                (CoRefl (TVar Zero))
                (TCon dNat)
                [ ECoLam (TVar Zero) (TPro dNat Zero [] []) natOne
                , ELamR
                    ModeP
                    Required
                    TMultMany
                    (TCon dNat)
                    ( ECoLam
                        (TVar (Succ Zero))
                        (TPro dNat (Succ Zero) [] [TVar Zero])
                        (ECon dNat (Succ Zero) [] [TagTm] [] [] [EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ Zero))])
                    )
                ]
            )
        )

-- | Kind the Nat declaration in any context.
kNat :: HasKind sigF g (TCon dNat) KType
kNat = KCon (LThere (LThere LHere))

-- | Kind the index of the most recent retained Nat binder.
kRetNat :: HasKind sigF (ERet (TCon dNat) : g) (TVar Zero) (kVal (TCon dNat))
kRetNat = KVarR EHere (liftedResult kNat)

-- | Kind the original scrutinee below the retained predecessor.
kOuterNat :: HasKind sigF (ERet (TCon dNat) : ERet (TCon dNat) : g) (TVar (Succ Zero)) (kVal (TCon dNat))
kOuterNat = KVarR (EThere EHere) (liftedResult kNat)

-- | Kind the promoted zero used in the branch equation.
kPromNatZero :: HasKind sigF g (TPro dNat Zero [] []) (kVal (TCon dNat))
kPromNatZero = KPro (lookupAlgInd (LThere (LThere LHere))) KArgsNil LHere FieldsOfNil KFieldsNil

-- | Kind the promoted successor of the retained predecessor.
kPromNatSucc :: HasKind sigF (ERet (TCon dNat) : g) (TPro dNat (Succ Zero) [] [TVar Zero]) (kVal (TCon dNat))
kPromNatSucc =
    KPro
        (lookupAlgInd (LThere (LThere LHere)))
        KArgsNil
        (LThere LHere)
        (FieldsOfCons FieldsOfNil)
        (KFieldsCons kNat kRetNat KFieldsNil)

-- | The kind used on each side of the retained case equations.
wfNatResult :: WfResultKind sigF g (kVal (TCon dNat))
wfNatResult = WRKBind (wfKTyLifted kNat)

-- | The kernel typing of the actual retained fixed point.
kRetNatFix :: HasType sigF [] retNatFix retNatArrow
kRetNatFix =
    TyFix
        (KPi Refl KMultMany kNat kNat)
        ( TyLamR
            KMultMany
            kNat
            kNat
            ( TyCaseR
                KMultMany
                (TyVarR EHere)
                kRetNat
                (CRefl kRetNat)
                (lookupAlgInd (LThere (LThere LHere)))
                KArgsNil
                kNat
                ( AltsRCons
                    FieldsOfNil
                    FieldMultsNil
                    ( TyCoLam
                        wfNatResult
                        wfNatResult
                        kRetNat
                        kPromNatZero
                        kNat
                        ( TyCon
                            (lookupAlgInd (LThere (LThere LHere)))
                            (LThere LHere)
                            KArgsNil
                            (SlotsField kNat (TyCon (lookupAlgInd (LThere (LThere LHere))) LHere KArgsNil SlotsNil) SlotsNil)
                        )
                    )
                    ( AltsRCons
                        (FieldsOfCons FieldsOfNil)
                        (FieldMultsCons MPManyL FieldMultsNil)
                        ( TyLamR
                            KMultMany
                            kNat
                            (KCoArr wfNatResult wfNatResult kOuterNat kPromNatSucc kNat)
                            ( TyCoLam
                                wfNatResult
                                wfNatResult
                                kOuterNat
                                kPromNatSucc
                                kNat
                                ( TyCon
                                    (lookupAlgInd (LThere (LThere LHere)))
                                    (LThere LHere)
                                    KArgsNil
                                    ( SlotsField
                                        kNat
                                        (TyAppR (TyVar (EThere (EThere (EThere EHere)))) (TyVarR (EThere EHere)))
                                        SlotsNil
                                    )
                                )
                            )
                        )
                        AltsRNil
                    )
                )
            )
        )

-- | The retained recursor with the case equation and induction hypothesis.
fRetNatFix :: FHasType sigF [] [] retNatFix retNatArrow
fRetNatFix =
    FTyFixNatR
        (Is dNat)
        (Is TMultMany)
        (Is retNatArrow)
        (Is ModeL)
        (Is Specified)
        (Is TMultMany)
        (Is [])
        (Is (TCon dNat))
        (Is TMultMany)
        (Is (TVar Zero))
        (Is (CoRefl (TVar Zero)))
        (Is (TCon dNat))
        (Is natOne)
        (Is ModeP)
        (Is Required)
        (Is TMultMany)
        (Is (TCon dNat))
        (Is (ECon dNat (Succ Zero) [] [TagTm] [] [] [EVar Zero]))
        (Is TMultMany)
        (LThere (LThere LHere))
        kRetNatFix
        FTelNil
        (TBKProgGround natDecl)
        (FKGroundCon natDecl kNat)
        Refl
        (FKPi Refl natDecl kNat FKMultMany (FKGroundCon natDecl kNat))
        (FKVarR EHere (IKFData natDecl) (MFTrue MFNil))
        (FCRefl kRetNat)
        (FTyConNatSucc (LThere (LThere LHere)) (FTyConNatZero (LThere (LThere LHere))))
        (FTyConNatSucc (LThere (LThere LHere)) (FTyVar EHere))

-- | Observe an erased Peano constructor tree.
erasedNat :: U -> Maybe Int
erasedNat (UCon d Zero []) | natToInt d == natToInt (Succ dNat) = Just 0
erasedNat (UCon d (Succ Zero) [p])
    | natToInt d == natToInt (Succ dNat) =
        fmap (+ 1) (erasedNat p)
erasedNat _ = Nothing

-- | Run the retained recursor on two and replay both reductions to three.
retainedNatSettles :: Bool
retainedNatSettles =
    let fApplied =
            FTyAppR
                natDecl
                fRetNatFix
                (FTyConNatSucc (LThere (LThere LHere)) (FTyConNatSucc (LThere (LThere LHere)) (FTyConNatZero (LThere (LThere LHere)))))
                (AppFiniteL Refl)
                (FKGroundCon natDecl kNat)
     in case funExtNatErasedCanonical sigF dNat (EApp retNatFix natTwo) natDecl fApplied of
            GroundSettlement _ _ (NatValue n) left right ->
                case (starNomTarget (eraseE (EApp retNatFix natTwo)) left, starNomTarget (eraseE (EApp retNatFix natTwo)) right) of
                    (Is l, Is r) -> erasedNat l == Just 3 && erasedNat r == Just 3 && natToInt n == 3

testCorollaries :: IO Bool
testCorollaries =
    let okBool :: Bool
        okBool = case funExtBoolErasedCanonical sigF dBool (EApp notBool boolTrue) boolDecl fNotTrue of
            GroundSettlement _ _ BoolFalse _ _ -> True
            GroundSettlement _ _ BoolTrue _ _ -> False
        okNat :: Bool
        okNat = case funExtNatErasedCanonical sigF dNat (EApp idNatFixN natTwo) natDecl fIdNatTwo of
            GroundSettlement _ _ (NatValue n) _ _ -> natToInt n == 2
        fCoBeta =
            FCStep
                (IKFData boolDecl)
                SBeta
                (toIrrel (fHasTypeToHasType (FTyCaseBool (LThere LHere) KMultMany (FTyConBoolTrue (LThere LHere)) (FKGroundCon boolDecl (KCon (LThere LHere))) Refl (FTyConBoolTrue (LThere LHere)) (FTyConBoolFalse (LThere LHere)))))
                (toIrrel (fHasTypeToHasType fNotTrue))
        okCo :: Bool
        okCo =
            case funExtClosedCoSound sigF (CoStep (EApp notBool boolTrue) (ECase TMultMany boolTrue (TCon dBool) [boolTrue, boolFalse])) (TTm (EApp notBool boolTrue)) (reflect (ECase TMultMany boolTrue (TCon dBool) [boolTrue, boolFalse])) fCoBeta of
                MkTyEq _ Refl Refl _ ->
                    case funExtClosedRCoSound sigF (RCoSub (CoStep (EApp notBool boolTrue) (ECase TMultMany boolTrue (TCon dBool) [boolTrue, boolFalse]))) (TTm (EApp notBool boolTrue)) (reflect (ECase TMultMany boolTrue (TCon dBool) [boolTrue, boolFalse])) (FRCSub fCoBeta) of
                        MkTyEq _ Refl Refl _ -> True
        checkApartCo :: foreach (co :: Co) (t1 :: Ty) (t2 :: Ty) -> FCoHas sigF [] [] co t1 t2 -> Apart t1 t2 -> Void
        checkApartCo co t1 t2 fc ap = funExtRefutesClosedApart sigF co t1 t2 fc ap
        checkApartRCo :: foreach (rco :: RCo) (t1 :: Ty) (t2 :: Ty) -> FRCoHas sigF [] [] rco t1 t2 -> Apart t1 t2 -> Void
        checkApartRCo rco t1 t2 fr ap = funExtRefutesClosedApartR sigF rco t1 t2 fr ap
        -- GHC checks these refutations during compilation.
        _ = (checkApartCo, checkApartRCo)
     in pure (okBool && okNat && retainedNatSettles && okCo)

--------------------------------------------------------------------------------
-- Test 7: Stage B CFunExt semantic hook (funExtSemStep) on distinct Bool ->L Bool
--------------------------------------------------------------------------------

fBoolId, fBoolCaseId :: Expr
fBoolId = ELam ModeL TMultMany (TCon dBool) (EVar Zero)
fBoolCaseId = ELam ModeL TMultMany (TCon dBool) (ECase TMultMany (EVar Zero) (TCon dBool) [boolFalse, boolTrue])

fTyBoolId :: FHasType sigF [] [] fBoolId BoolArrL
fTyBoolId =
    FTyLam
        (TBKLogGround boolDecl)
        FKMultMany
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        (FTyVar EHere)
        (fTyTCon dBool)

fTyBoolCaseId :: FHasType sigF [] [] fBoolCaseId BoolArrL
fTyBoolCaseId =
    FTyLam
        (TBKLogGround boolDecl)
        FKMultMany
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        ( FTyCaseBool
            (LThere LHere)
            KMultMany
            (FTyVar EHere)
            (FKGroundCon boolDecl (KCon (LThere LHere)))
            Refl
            (FTyConBoolFalse (LThere LHere))
            (FTyConBoolTrue (LThere LHere))
        )
        (fTyTCon dBool)

kBoolIdCtx :: HasType sigF g fBoolId BoolArrL
kBoolIdCtx = TyLam KMultMany icrLifted (KCon (LThere LHere)) (TyVar EHere) (fTyTCon dBool) (liftedResult (KCon (LThere LHere)))

kBoolCaseIdCtx :: HasType sigF g fBoolCaseId BoolArrL
kBoolCaseIdCtx =
    TyLam
        KMultMany
        icrLifted
        (KCon (LThere LHere))
        ( TyCase
            KMultMany
            (TyVar EHere)
            (lookupAlgInd (LThere LHere))
            KArgsNil
            (liftedResult (KCon (LThere LHere)))
            ( AltsCons
                SlotMultsNil
                (TyCon (lookupAlgInd (LThere LHere)) LHere KArgsNil SlotsNil)
                (AltsCons SlotMultsNil (TyCon (lookupAlgInd (LThere LHere)) (LThere LHere) KArgsNil SlotsNil) AltsNil)
            )
        )
        (fTyTCon dBool)
        (liftedResult (KCon (LThere LHere)))

fBoolIdCtx :: FHasType sigF g mctx fBoolId BoolArrL
fBoolIdCtx =
    FTyLam
        (TBKLogGround boolDecl)
        FKMultMany
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        (FTyVar EHere)
        (fTyTCon dBool)

fBoolCaseIdCtx :: FHasType sigF g mctx fBoolCaseId BoolArrL
fBoolCaseIdCtx =
    FTyLam
        (TBKLogGround boolDecl)
        FKMultMany
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        (FKGroundCon boolDecl (KCon (LThere LHere)))
        Refl
        ( FTyCaseBool
            (LThere LHere)
            KMultMany
            (FTyVar EHere)
            (FKGroundCon boolDecl (KCon (LThere LHere)))
            Refl
            (FTyConBoolFalse (LThere LHere))
            (FTyConBoolTrue (LThere LHere))
        )
        (fTyTCon dBool)

-- | Build the branch equality coercion @fBoolCaseId x ~ fBoolId x@ under @x ~ bExpr@.
mkBranchCo ::
    forall g mctx i a.
    foreach (bExpr :: Expr) ->
    HasType sigF (relCtx g) (EVar (Succ Zero)) (TCon dBool) ->
    HasType sigF (relCtx g) bExpr (TCon dBool) ->
    FHasType sigF g mctx (EVar (Succ Zero)) (TCon dBool) ->
    FHasType sigF g mctx bExpr (TCon dBool) ->
    unreflect (TPro dBool i [] []) :~: bExpr ->
    reflect bExpr :~: TPro dBool i [] [] ->
    FCoHas sigF g mctx (CoVar Zero) (TVar (Succ Zero)) (TPro dBool i [] []) ->
    Step sigF (relCtx g) (ECase TMultMany bExpr (TCon dBool) [boolFalse, boolTrue]) bExpr ->
    ( foreach (co :: Co) ->
      FCoHas sigF g mctx co (TTm (EApp fBoolCaseId (EVar (Succ Zero)))) (TTm (EApp fBoolId (EVar (Succ Zero)))) ->
      a
    ) ->
    a
mkBranchCo bExpr dVar dB fVar fB eqUnr eqReflB fCoVar stCase k =
    case eqUnr of
        Refl -> case eqReflB of
            Refl ->
                let dCaseB =
                        TyCase
                            KMultMany
                            dB
                            (lookupAlgInd (LThere LHere))
                            KArgsNil
                            (liftedResult (KCon (LThere LHere)))
                            ( AltsCons
                                SlotMultsNil
                                (TyCon (lookupAlgInd (LThere LHere)) LHere KArgsNil SlotsNil)
                                (AltsCons SlotMultsNil (TyCon (lookupAlgInd (LThere LHere)) (LThere LHere) KArgsNil SlotsNil) AltsNil)
                            )
                    fCoCallCase =
                        FCCall
                            fBoolCaseIdCtx
                            (FCAConsArr boolDecl fCoVar fVar fB Refl eqReflB (FCANil (IKFData boolDecl)))
                            (toIrrel (TyApp kBoolCaseIdCtx dVar))
                            (toIrrel (TyApp kBoolCaseIdCtx dB))
                    fCoBetaCase = FCStep (IKFData boolDecl) SBeta (toIrrel dCaseB) (toIrrel (TyApp kBoolCaseIdCtx dB))
                    fCoMatchCase = FCStep (IKFData boolDecl) stCase (toIrrel dB) (toIrrel dCaseB)
                    fCoBetaId = FCStep (IKFData boolDecl) SBeta (toIrrel dB) (toIrrel (TyApp kBoolIdCtx dB))
                    fCoCallId =
                        FCCall
                            fBoolIdCtx
                            (FCAConsArr boolDecl fCoVar fVar fB Refl eqReflB (FCANil (IKFData boolDecl)))
                            (toIrrel (TyApp kBoolIdCtx dVar))
                            (toIrrel (TyApp kBoolIdCtx dB))
                    fCoAll =
                        FCTrans
                            (FCTrans fCoCallCase (FCTrans fCoBetaCase fCoMatchCase))
                            (FCSym (FCTrans fCoCallId fCoBetaId))
                 in k
                        ( CoTrans
                            ( CoTrans
                                (CoCall fBoolCaseId [CoVar Zero])
                                ( CoTrans
                                    (CoStep (EApp fBoolCaseId bExpr) (ECase TMultMany bExpr (TCon dBool) [boolFalse, boolTrue]))
                                    (CoStep (ECase TMultMany bExpr (TCon dBool) [boolFalse, boolTrue]) bExpr)
                                )
                            )
                            ( CoSym
                                ( CoTrans
                                    (CoCall fBoolId [CoVar Zero])
                                    (CoStep (EApp fBoolId bExpr) bExpr)
                                )
                            )
                        )
                        fCoAll

-- | Build a reduction of the case-based identity using beta and the selected arm.
boolCaseTrace ::
    foreach (b :: Expr) ->
    Step sigF [] (ECase TMultMany b (TCon dBool) [boolFalse, boolTrue]) b ->
    ParNomStar sigF (eraseE (EApp fBoolCaseId b)) (eraseE b)
boolCaseTrace b branch =
    starTrans
        (stepParNom @[] sigF (EApp fBoolCaseId b) SBeta)
        (stepParNom @[] sigF (ECase TMultMany b (TCon dBool) [boolFalse, boolTrue]) branch)

-- | Decode the constructor of an erased, nullary Bool value.
erasedBoolTag :: U -> Maybe Int
erasedBoolTag (UCon d tag []) | natToInt d == natToInt (Succ dBool) = Just (natToInt tag)
erasedBoolTag _ = Nothing

-- | Force the field relation and replay the matched trace from its source.
replayBoolMatch ::
    foreach (source :: U) (tag :: Nat) ->
    ConstructorMatch sigF Zero (Succ dBool) tag [] source ->
    Bool
replayBoolMatch source tag (MatchConstructor _ trace ANil2) =
    case starNomTarget source trace of
        Is target -> erasedBoolTag target == Just (natToInt tag)

testFunExtSemStep :: IO Bool
testFunExtSemStep = do
    let kBool :: HasKind sigF g (TCon dBool) KType
        kBool = KCon (LThere LHere)
        fkBool :: FHasKind sigF g mctx (TCon dBool) KType
        fkBool = FKGroundCon boolDecl kBool
        dAppId1 :: HasType sigF [ERet (TCon dBool)] (EApp fBoolId (EVar Zero)) (TCon dBool)
        dAppId1 = TyApp kBoolIdCtx (TyVarR EHere)
        dAppCase1 :: HasType sigF [ERet (TCon dBool)] (EApp fBoolCaseId (EVar Zero)) (TCon dBool)
        dAppCase1 = TyApp kBoolCaseIdCtx (TyVarR EHere)
        fAppId1 :: FHasType sigF [ERet (TCon dBool)] [VSFiniteGround] (EApp fBoolId (EVar Zero)) (TCon dBool)
        fAppId1 = FTyApp fBoolIdCtx (FTyVarR EHere) (AppFiniteL Refl)
        fAppCase1 :: FHasType sigF [ERet (TCon dBool)] [VSFiniteGround] (EApp fBoolCaseId (EVar Zero)) (TCon dBool)
        fAppCase1 = FTyApp fBoolCaseIdCtx (FTyVarR EHere) (AppFiniteL Refl)
        fkAppId1 = FKTm (IKFData boolDecl) fAppId1 Refl (KTm (toIrrel dAppId1) (liftedResult kBool) Refl) (MFTrue MFNil)
        fkAppCase1 = FKTm (IKFData boolDecl) fAppCase1 Refl (KTm (toIrrel dAppCase1) (liftedResult kBool) Refl) (MFTrue MFNil)
        kEqBody1 = KApp (KApp (KApp (KCon (LThere (LThere (LThere LHere)))) kBool TRKFun) (KTm (toIrrel dAppId1) (liftedResult kBool) Refl) TRKFun) (KTm (toIrrel dAppCase1) (liftedResult kBool) Refl) TRKType
        fkEqBody1 = FKEq eqDecl (IKFData boolDecl) fkBool fkAppId1 fkAppCase1 kEqBody1
        kEqBody2F :: HasKind sigF [ECoer (TVar Zero) (TPro dBool Zero [] []), ERet (TCon dBool)] (tConApp dEq [TCon dBool, TTm (EApp fBoolId (EVar (Succ Zero))), TTm (EApp fBoolCaseId (EVar (Succ Zero)))]) KType
        kEqBody2F = KApp (KApp (KApp (KCon (LThere (LThere (LThere LHere)))) kBool TRKFun) (KTm (toIrrel (TyApp kBoolIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) TRKFun) (KTm (toIrrel (TyApp kBoolCaseIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) TRKType
        fkAppId2F = FKTm (IKFData boolDecl) (FTyApp fBoolIdCtx (FTyVarR (EThere EHere)) (AppFiniteL Refl)) Refl (KTm (toIrrel (TyApp kBoolIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) (MFTrue (MFTrue MFNil))
        fkAppCase2F = FKTm (IKFData boolDecl) (FTyApp fBoolCaseIdCtx (FTyVarR (EThere EHere)) (AppFiniteL Refl)) Refl (KTm (toIrrel (TyApp kBoolCaseIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) (MFTrue (MFTrue MFNil))
        kEqBody2T :: HasKind sigF [ECoer (TVar Zero) (TPro dBool (Succ Zero) [] []), ERet (TCon dBool)] (tConApp dEq [TCon dBool, TTm (EApp fBoolId (EVar (Succ Zero))), TTm (EApp fBoolCaseId (EVar (Succ Zero)))]) KType
        kEqBody2T = KApp (KApp (KApp (KCon (LThere (LThere (LThere LHere)))) kBool TRKFun) (KTm (toIrrel (TyApp kBoolIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) TRKFun) (KTm (toIrrel (TyApp kBoolCaseIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) TRKType
        fkAppId2T = FKTm (IKFData boolDecl) (FTyApp fBoolIdCtx (FTyVarR (EThere EHere)) (AppFiniteL Refl)) Refl (KTm (toIrrel (TyApp kBoolIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) (MFTrue (MFTrue MFNil))
        fkAppCase2T = FKTm (IKFData boolDecl) (FTyApp fBoolCaseIdCtx (FTyVarR (EThere EHere)) (AppFiniteL Refl)) Refl (KTm (toIrrel (TyApp kBoolCaseIdCtx (TyVarR (EThere EHere)))) (liftedResult kBool) Refl) (MFTrue (MFTrue MFNil))
        okFunExt :: Bool
        okFunExt =
            mkBranchCo
                @[ECoer (TVar Zero) (TPro dBool Zero [] []), ERet (TCon dBool)]
                @[VSCoer, VSFiniteGround]
                boolFalse
                (TyVarR (EThere EHere))
                (TyCon (lookupAlgInd (LThere LHere)) LHere KArgsNil SlotsNil)
                (FTyVarR (EThere EHere))
                (FTyConBoolFalse (LThere LHere))
                Refl
                Refl
                (FCVar EHere)
                (SCase ReadyEnd LHere)
                ( \coF fCoF ->
                    mkBranchCo
                        @[ECoer (TVar Zero) (TPro dBool (Succ Zero) [] []), ERet (TCon dBool)]
                        @[VSCoer, VSFiniteGround]
                        boolTrue
                        (TyVarR (EThere EHere))
                        (TyCon (lookupAlgInd (LThere LHere)) (LThere LHere) KArgsNil SlotsNil)
                        (FTyVarR (EThere EHere))
                        (FTyConBoolTrue (LThere LHere))
                        Refl
                        Refl
                        (FCVar EHere)
                        (SCase ReadyEnd (LThere LHere))
                        ( \coT fCoT ->
                            let altF =
                                    FTyCoLam
                                        (FCKIdx (IKFData boolDecl))
                                        (FCKIdx (IKFData boolDecl))
                                        (FKVarR EHere (IKFData boolDecl) (MFTrue MFNil))
                                        (FKPro boolDecl (KPro (lookupAlgInd (LThere LHere)) KArgsNil LHere FieldsOfNil KFieldsNil) FProNil)
                                        (FKEq eqDecl (IKFData boolDecl) fkBool fkAppId2F fkAppCase2F kEqBody2F)
                                        (coerNoVarKind sigF Zero CAHere kEqBody2F)
                                        (FTyConRefl EqOrientBA (LThere (LThere (LThere LHere))) (IKFData boolDecl) fkBool fkAppId2F fkAppCase2F fCoF)
                                altT =
                                    FTyCoLam
                                        (FCKIdx (IKFData boolDecl))
                                        (FCKIdx (IKFData boolDecl))
                                        (FKVarR EHere (IKFData boolDecl) (MFTrue MFNil))
                                        (FKPro boolDecl (KPro (lookupAlgInd (LThere LHere)) KArgsNil (LThere LHere) FieldsOfNil KFieldsNil) FProNil)
                                        (FKEq eqDecl (IKFData boolDecl) fkBool fkAppId2T fkAppCase2T kEqBody2T)
                                        (coerNoVarKind sigF Zero CAHere kEqBody2T)
                                        (FTyConRefl EqOrientBA (LThere (LThere (LThere LHere))) (IKFData boolDecl) fkBool fkAppId2T fkAppCase2T fCoT)
                                fCaseR =
                                    FTyCaseRBool
                                        (LThere LHere)
                                        KMultMany
                                        (FTyVarR EHere)
                                        (FKVarR EHere (IKFData boolDecl) (MFTrue MFNil))
                                        (FCRefl (KVarR EHere (liftedResult kBool)))
                                        fkEqBody1
                                        Refl
                                        altF
                                        altT
                                fProof =
                                    FTyLamR
                                        Refl
                                        boolDecl
                                        FKMultMany
                                        kBool
                                        fkEqBody1
                                        fCaseR
                                kBoolArrL :: HasKind sigF [] BoolArrL KType
                                kBoolArrL = kArrLifted (KTm (toIrrel TyMatch) (liftedResult KMatchability) Refl) KMultMany kBool kBool
                                fkFunId = FKTm (IKFFun boolDecl boolDecl) fTyBoolId Refl (KTm (toIrrel kBoolIdCtx) (liftedResult kBoolArrL) Refl) MFNil
                                fkFunCase = FKTm (IKFFun boolDecl boolDecl) fTyBoolCaseId Refl (KTm (toIrrel kBoolCaseIdCtx) (liftedResult kBoolArrL) Refl) MFNil
                                prem =
                                    MkFCoFunExtPremise
                                        dBool
                                        dBool
                                        dEq
                                        Required
                                        TMultMany
                                        ( ELamR
                                            ModeL
                                            Required
                                            TMultMany
                                            (TCon dBool)
                                            ( ECaseR
                                                TMultMany
                                                (TVar Zero)
                                                (EVar Zero)
                                                (CoRefl (TVar Zero))
                                                (tConApp dEq [TCon dBool, TTm (EApp fBoolId (EVar Zero)), TTm (EApp fBoolCaseId (EVar Zero))])
                                                [ ECoLam
                                                    (TVar Zero)
                                                    (TPro dBool Zero [] [])
                                                    (ECon dEq Zero [TCon dBool, TTm (EApp fBoolId (EVar (Succ Zero))), TTm (EApp fBoolCaseId (EVar (Succ Zero)))] [TagCo] [] [RANom coF] [])
                                                , ECoLam
                                                    (TVar Zero)
                                                    (TPro dBool (Succ Zero) [] [])
                                                    (ECon dEq Zero [TCon dBool, TTm (EApp fBoolId (EVar (Succ Zero))), TTm (EApp fBoolCaseId (EVar (Succ Zero)))] [TagCo] [] [RANom coT] [])
                                                ]
                                            )
                                        )
                                        boolDecl
                                        boolDecl
                                        eqDecl
                                        fkFunId
                                        fkFunCase
                                        fProof
                             in case funExtSemStep sigF [] [] [] [] [] [] [] (TTm fBoolId) (TTm fBoolCaseId) prem CPModeId (CPId WEmpty WWId) of
                                    MkTyEq _ eq1 eq2 teq -> case eq1 of
                                        Refl -> case eq2 of
                                            Refl -> case teq of
                                                TEqLeaf _ _ (LeafIdx _ (IKFFun _ _) _ _ _ (IEFun declDom _ obsFn)) ->
                                                    case declDom of
                                                        GroundBoolDecl (LThere LHere) ->
                                                            let okF = case obsFn boolFalse BoolFalse (Succ Zero) of
                                                                    ObserveSucc fwd rev ->
                                                                        replayBoolMatch
                                                                            (eraseE (EApp fBoolCaseId boolFalse))
                                                                            Zero
                                                                            (fwd (Succ dBool) Zero [] (parNomStarBeta @sigF (UVar Zero) (eraseE boolFalse)))
                                                                            && replayBoolMatch
                                                                                (eraseE (EApp fBoolId boolFalse))
                                                                                Zero
                                                                                (rev (Succ dBool) Zero [] (boolCaseTrace boolFalse (SCase ReadyEnd LHere)))
                                                                okT = case obsFn boolTrue BoolTrue (Succ Zero) of
                                                                    ObserveSucc fwd rev ->
                                                                        replayBoolMatch
                                                                            (eraseE (EApp fBoolCaseId boolTrue))
                                                                            (Succ Zero)
                                                                            (fwd (Succ dBool) (Succ Zero) [] (parNomStarBeta @sigF (UVar Zero) (eraseE boolTrue)))
                                                                            && replayBoolMatch
                                                                                (eraseE (EApp fBoolId boolTrue))
                                                                                (Succ Zero)
                                                                                (rev (Succ dBool) (Succ Zero) [] (boolCaseTrace boolTrue (SCase ReadyEnd (LThere LHere))))
                                                             in okF && okT
                                                        _ -> False
                                                _ -> False
                        )
                )
    pure okFunExt

--------------------------------------------------------------------------------
-- Runner
--------------------------------------------------------------------------------

runCheck :: String -> IO Bool -> IO Bool
runCheck name act = do
    ok <- act
    putStrLn ((if ok then "PASS " else "FAIL ") ++ name)
    pure ok

-- | Execute all Slice 15 semantic model checks.
funExtModelTests :: IO Unit
funExtModelTests = do
    results <-
        sequence
            [ runCheck "ClosedErase + IdxEq" testClosedEraseAndIdxEq
            , runCheck "World pushout and TyEq strengthening" testWorldAndTyEq
            , runCheck "SemRel arrow from Empty to Bool" testSemRelAndEmpty
            , runCheck "Overlay controls (G1-R, R7, Q1=(B), R-Dep)" testOverlayControls
            , runCheck "FixUnfold open identities (natFixN, natFixR)" testFixUnfold
            , runCheck "Corollaries 2-3 (Bool, ordinary and retained Nat, Co/RCo soundness)" testCorollaries
            , runCheck "Stage B funExtSemStep (fBoolId ~ fBoolCaseId)" testFunExtSemStep
            ]
    unless (andList results) exitFailure
    putStrLn "ALL 7 FUNEXT MODEL TESTS PASSED"

main :: IO Unit
main = funExtModelTests
