{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Negative controls proving that the refactored 'ModeOk' ("DHCore.Dep.Logical.ModeCheck")
and predicative universe stratification ("DHCore.Dep.Logical.Universe") close:

  1. The case-alternative recursion gap in both ordinary 'ECase' and retained
     'ECaseR': an 'EFix' inside a case alternative of a 'ModeL' term is
     uninhabited ('Void'), even though 'DHCore.Dep.Sig.galtTy' and
     'DHCore.Dep.Syntax.altTy' annotate arm binders with 'ModeP'.
  2. The erased type-application mode gap ('MSTApp'): passing 'EFix' directly
     or nested inside an erased type argument to a 'ModeL' universal binder is
     uninhabited ('Void') at the mode layer itself.
  3. The Hook-Howe strong existential boundary: strong existentials over
     'KType' (@exists (a :: Type). b@) are restricted strictly to 'L1'
     ('LogicalExistsKind'), banned from 'L0' datatypes ('LogicalKind') and
     rejected in 'ModeL' packing/unpacking/erased type application, whereas
     small index existentials @exists (n :: Nat). b@ remain admissible at
     'L0' and 'ModeL'.
-}
module DepModeOkFix (
    natSig,
    natTagSig,
    fixInCaseExpr,
    fixInCaseRExpr,
    tappFixInLogicalExpr,
    tappNestedFixInLogicalExpr,
    packKTypeExpr,
    packIdxExpr,
    modeOkFixInCaseRejected,
    modeOkFixInCaseRRejected,
    modeOkProgVarAppRejected,
    modeOkFixInErasedTAppRejected,
    modeOkNestedFixInErasedTAppRejected,
    modeOkPackKTypeRejected,
    modeOkTExistsKTypeInTAppRejected,
    universeExistsKTypeAtL0Rejected,
    universeExistsInLogicalKind0Rejected,
    universeExistsIdxAtL0Ok,
    universeExistsKTypeAtL1Ok,
) where

import DHCore.Dep.Adjoint.Mode (TermModeGe (..), notProgGeLogical)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.ModeCheck (
    AltArmModeOk (..),
    AltRArmModeOk (..),
    AltsModeOk (..),
    AltsRModeOk (..),
    ModeOk (..),
    ModeSideOk (..),
    TyModeOk (..),
    noFixInErasedTAppLogicalMode,
    noPackKTypeInLogicalMode,
    noTExistsKTypeInTAppLogicalMode,
 )
import DHCore.Dep.Logical.Universe (
    Level (..),
    LogicalExistsKind (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalWfIdxKind (..),
    noExistsInLogicalKind0,
    noExistsTypeAtL0,
 )
import DHCore.Dep.Sig (
    AlgDecl (..),
    Con (..),
    Decl (..),
    FieldsOf (..),
    Lookup (..),
    LookupAlg (..),
    Sig,
    Slot (..),
 )
import DHCore.Dep.Syntax (
    Co (..),
    ExistsFlag (..),
    Expr (..),
    KType,
    KVal,
    MatchFlag (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    kType,
    kVal,
 )
import DHCore.Dep.Typing (Entry (..), LookupEntry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Void (Void)

n0, n1 :: Nat
n0 = Zero
n1 = Succ Zero

-- | Minimal Peano @Nat@ signature (index 0).
natSig :: Sig
natSig = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]] : []

-- | Signature with Peano @Nat@ (0) and index-parameterized @Tag (n :: Nat)@ (1).
natTagSig :: Sig
natTagSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [kVal (TCon n0)] [MkCon [SField TMultMany (TCon n0)]]
    ]

-- | The closed term @case Z of { Z -> Z; S (x :: Nat) -> fix y. y }@.
fixInCaseExpr :: Expr
fixInCaseExpr =
    ECase
        TMultMany
        (ECon n0 n0 [] [] [] [] [])
        (TCon n0)
        [ ECon n0 n0 [] [] [] [] []
        , ELamR ModeP Required TMultMany (TCon n0) (EFix (TCon n0) (EVar n0))
        ]

-- | The closed retained-case term @case_R Z of { Z -> Z; S (x :: Nat) -> fix y. y }@.
fixInCaseRExpr :: Expr
fixInCaseRExpr =
    ECaseR
        TMultMany
        (TPro n0 n0 [] [])
        (ECon n0 n0 [] [] [] [] [])
        (CoRefl (TPro n0 n0 [] []))
        (TCon n0)
        [ ECoLam (TPro n0 n0 [] []) (TPro n0 n0 [] []) (ECon n0 n0 [] [] [] [] [])
        , ELamR
            ModeP
            Required
            TMultMany
            (TCon n0)
            ( ECoLam
                (TPro n0 n0 [] [])
                (TPro n0 n1 [] [TVar n0])
                (EFix (TCon n0) (EVar n0))
            )
        ]

-- | 'ModeOk' rejects 'EFix' inside an ordinary 'ECase' arm at 'ModeL'.
modeOkFixInCaseRejected ::
    ModeOk
        natSig
        []
        []
        ModeL
        ( ECase
            TMultMany
            (ECon n0 n0 [] [] [] [] [])
            (TCon n0)
            [ ECon n0 n0 [] [] [] [] []
            , ELamR ModeP Required TMultMany (TCon n0) (EFix (TCon n0) (EVar n0))
            ]
        )
        (TCon n0) ->
    Void
modeOkFixInCaseRejected (MkModeOk _ (MSCase _ _ (LookupAlg (LThere l) _) _)) = case l of {}
modeOkFixInCaseRejected (MkModeOk _ (MSCase _ _ (LookupAlg LHere AlgInd) (AMCons _ (AMCons arm1 AMNil)))) =
    case arm1 of
        AltArmProg g _ -> notProgGeLogical g
        AltArmFieldR rest -> case rest of
            AltArmProg g _ -> notProgGeLogical g
            AltArmNil (MSFix g _) -> notProgGeLogical g

-- | 'ModeOk' rejects 'EFix' inside a retained 'ECaseR' arm at 'ModeL'.
modeOkFixInCaseRRejected ::
    ModeOk
        natSig
        []
        []
        ModeL
        ( ECaseR
            TMultMany
            (TPro n0 n0 [] [])
            (ECon n0 n0 [] [] [] [] [])
            (CoRefl (TPro n0 n0 [] []))
            (TCon n0)
            [ ECoLam (TPro n0 n0 [] []) (TPro n0 n0 [] []) (ECon n0 n0 [] [] [] [] [])
            , ELamR
                ModeP
                Required
                TMultMany
                (TCon n0)
                ( ECoLam
                    (TPro n0 n0 [] [])
                    (TPro n0 n1 [] [TVar n0])
                    (EFix (TCon n0) (EVar n0))
                )
            ]
        )
        (TCon n0) ->
    Void
modeOkFixInCaseRRejected (MkModeOk _ (MSCaseR _ _ (LookupAlg (LThere l) _) _)) = case l of {}
modeOkFixInCaseRRejected (MkModeOk _ (MSCaseR _ _ (LookupAlg LHere AlgInd) (AMRConsGadt g _ _))) = notProgGeLogical g
modeOkFixInCaseRRejected (MkModeOk _ (MSCaseR _ _ (LookupAlg LHere AlgInd) (AMRCons _ _ (AMRConsGadt g _ _)))) = notProgGeLogical g
modeOkFixInCaseRRejected (MkModeOk _ (MSCaseR _ _ (LookupAlg LHere AlgInd) (AMRCons _ _ (AMRCons (FieldsOfCons FieldsOfNil) arm1 AMRNil)))) =
    case arm1 of
        AltRArmProg g _ -> notProgGeLogical g
        AltRArmField rest -> case rest of
            AltRArmProg g _ -> notProgGeLogical g
            AltRArmCo (MSFix g _) -> notProgGeLogical g

-- | 'ModeOk' rejects applying a 'ModeP'-arrow variable in 'ModeL' even under manual construction.
modeOkProgVarAppRejected ::
    ModeOk
        natSig
        [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon n0) (TCon n0))]
        [ModeL]
        ModeL
        (EApp (EVar n0) (ECon n0 n0 [] [] [] [] []))
        (TCon n0) ->
    Void
modeOkProgVarAppRejected (MkModeOk _ (MSApp gtm mf _)) = case mf of
    MSVar EHere _ _ -> notProgGeLogical gtm
    MSVarR l _ _ -> case l of {}
    MSVarTR l _ _ -> case l of {}
modeOkProgVarAppRejected (MkModeOk _ (MSAppR _ mf _)) = case mf of
    MSVar l _ _ -> case l of {}
    MSVarR l _ _ -> case l of {}
    MSVarTR l _ _ -> case l of {}

-- | Closed erased type application passing 'EFix' directly to a 'ModeL' index binder.
tappFixInLogicalExpr :: Expr
tappFixInLogicalExpr =
    ETApp
        (ETLam ModeL (kVal (TCon n0)) (ECon n0 n0 [] [] [] [] []))
        (TTm (EFix (TCon n0) (EVar n0)))

-- | Closed erased type application nesting 'EFix' inside @Tag (fix x. x)@ at a 'ModeL' type binder.
tappNestedFixInLogicalExpr :: Expr
tappNestedFixInLogicalExpr =
    ETApp
        (ETLam ModeL kType (ECon n0 n0 [] [] [] [] []))
        (TApp (TCon n1) (TTm (EFix (TCon n0) (EVar n0))))

-- | Closed strong existential package over 'KType': @pack (exists (a :: Type). a) Nat Z@.
packKTypeExpr :: Expr
packKTypeExpr =
    EPack
        (TExists ExplicitExists kType (TVar n0))
        (TCon n0)
        (ECon n0 n0 [] [] [] [] [])

-- | Closed small index existential package: @pack (exists (n :: Nat). Nat) Z Z@.
packIdxExpr :: Expr
packIdxExpr =
    EPack
        (TExists ExplicitExists (kVal (TCon n0)) (TCon n0))
        (TPro n0 n0 [] [])
        (ECon n0 n0 [] [] [] [] [])

-- | 'ModeOk' rejects @ETApp f (TTm (EFix ...))@ at 'ModeL' directly at the mode layer.
modeOkFixInErasedTAppRejected ::
    ModeOk
        natSig
        []
        []
        ModeL
        (ETApp (ETLam ModeL (KVal (TCon n0)) (ECon n0 n0 [] [] [] [] [])) (TTm (EFix (TCon n0) (EVar n0))))
        (TCon n0) ->
    Void
modeOkFixInErasedTAppRejected = noFixInErasedTAppLogicalMode

-- | 'ModeOk' rejects 'EFix' nested inside an erased type argument @Tag (fix x. x)@ at 'ModeL'.
modeOkNestedFixInErasedTAppRejected ::
    ModeOk
        natTagSig
        []
        []
        ModeL
        (ETApp (ETLam ModeL KType (ECon n0 n0 [] [] [] [] [])) (TApp (TCon n1) (TTm (EFix (TCon n0) (EVar n0)))))
        (TCon n0) ->
    Void
modeOkNestedFixInErasedTAppRejected (MkModeOk _ (MSTApp TMGeRefl _ (TMApp _ (TMTm (MSFix gP _))))) =
    notProgGeLogical gP

-- | 'ModeOk' rejects packing @exists (a :: Type). a@ at 'ModeL'.
modeOkPackKTypeRejected ::
    ModeOk
        natSig
        []
        []
        ModeL
        (EPack (TExists ExplicitExists KType (TVar n0)) (TCon n0) (ECon n0 n0 [] [] [] [] []))
        (TExists ExplicitExists KType (TVar n0)) ->
    Void
modeOkPackKTypeRejected = noPackKTypeInLogicalMode

-- | 'ModeOk' rejects passing @exists (a :: Type). a@ as an erased type argument at 'ModeL'.
modeOkTExistsKTypeInTAppRejected ::
    ModeOk
        natSig
        []
        []
        ModeL
        (ETApp (ETLam ModeL KType (ECon n0 n0 [] [] [] [] [])) (TExists ExplicitExists KType (TVar n0)))
        (TCon n0) ->
    Void
modeOkTExistsKTypeInTAppRejected = noTExistsKTypeInTAppLogicalMode

-- | Predicative universe stratification rejects @exists (a :: Type). a@ at 'L0'.
universeExistsKTypeAtL0Rejected ::
    LogicalExistsKind natSig [] L0 (TExists ExplicitExists KType (TVar n0)) ->
    Void
universeExistsKTypeAtL0Rejected = noExistsTypeAtL0

-- | No 'TExists' type inhabits 'LogicalKind' at 'L0' (banned from 'L0' datatypes).
universeExistsInLogicalKind0Rejected ::
    LogicalKind natSig [] L0 (TExists ExplicitExists KType (TVar n0)) KType ->
    Void
universeExistsInLogicalKind0Rejected = noExistsInLogicalKind0

-- | Small index existential @exists (n :: Nat). Nat@ remains valid at 'L0'.
universeExistsIdxAtL0Ok ::
    LogicalExistsKind natSig [] L0 (TExists ExplicitExists (KVal (TCon n0)) (TCon n0))
universeExistsIdxAtL0Ok =
    LExistsIdx
        (LWIKTy (LKConApp (Is n0) (Is []) LHere LKArgsNil))
        (LKConApp (Is n0) (Is []) LHere LKArgsNil)

-- | Strong existential @exists (a :: Type). a@ is admitted strictly at 'L1'.
universeExistsKTypeAtL1Ok ::
    LogicalExistsKind natSig [] L1 (TExists ExplicitExists KType (TVar n0))
universeExistsKTypeAtL1Ok = LExistsType (LK0To1 (LKVarT EHere))
