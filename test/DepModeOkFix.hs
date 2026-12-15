{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Negative controls proving that the refactored 'ModeOk' ("DHCore.Dep.Logical.ModeCheck")
closes the case-alternative recursion gap in both ordinary 'ECase' and retained
'ECaseR': an 'EFix' inside a case alternative of a 'ModeL' term is uninhabited
('Void'), even though 'DHCore.Dep.Sig.galtTy' and 'DHCore.Dep.Syntax.altTy'
annotate arm binders with 'ModeP'.
-}
module DepModeOkFix (
    natSig,
    fixInCaseExpr,
    fixInCaseRExpr,
    modeOkFixInCaseRejected,
    modeOkFixInCaseRRejected,
    modeOkProgVarAppRejected,
) where

import DHCore.Dep.Adjoint.Mode (notProgGeLogical)
import DHCore.Dep.Logical.ModeCheck (
    AltArmModeOk (..),
    AltRArmModeOk (..),
    AltsModeOk (..),
    AltsRModeOk (..),
    ModeOk (..),
    ModeSideOk (..),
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
import DHCore.Dep.Syntax (Co (..), Expr (..), MatchFlag (..), RetVis (..), TermMode (..), Ty (..))
import DHCore.Dep.Typing (Entry (..), LookupEntry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Void (Void)

n0, n1 :: Nat
n0 = Zero
n1 = Succ Zero

-- | Minimal Peano @Nat@ signature (index 0).
natSig :: Sig
natSig = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]] : []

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
        [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon n0) (TCon n0))]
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
