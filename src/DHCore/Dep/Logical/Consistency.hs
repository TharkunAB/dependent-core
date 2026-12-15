{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Logical consistency of the unified 'LogicalModeOk' ('HasType' +
'ModeSideOk' at 'ModeL' + 'StratSideOk') fragment and counterexamples showing
why 'EFix'-freedom, acyclic newtypes, and strict positivity are all necessary.

This module has zero dependency on the standalone reference presentation
"DHCore.Dep.Logical.Typing". See Note [Logical consistency over ModeSideOk ModeL].
-}
module DHCore.Dep.Logical.Consistency (
    -- * Logical consistency theorems
    logicalConsistent (..),
    logicalConsistentApp (..),

    -- * Necessity counterexamples in unconstrained 'HasType'
    VoidSig,
    voidSig (..),
    wfVoidSig (..),
    EFixVoidExpr,
    efixVoidExpr (..),
    efixInhabitsVoid (..),
    NegNewtypeSig,
    negNewtypeSig (..),
    wfNegNewtypeSig (..),
    NegNewtypeOmega,
    NegNewtypeVoidExpr,
    negNewtypeOmega (..),
    negNewtypeVoidExpr (..),
    negNewtypeInhabitsVoid (..),
    NegDataSig,
    negDataSig (..),
    wfNegDataSig (..),
    NegDataOmega,
    NegDataVoidExpr,
    negDataOmega (..),
    negDataVoidExpr (..),
    negDataInhabitsVoid (..),
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Fresh (fEEMatch, fTyTArr, fTyTCon, fTyTMultMany, fTyTTm, fTyTypeHeadLifted)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Logical.ModeFundamental (
    LogicalModeOk,
    modeCanonicalData,
 )
import DHCore.Dep.Logical.NbE (CanonicalData (..))
import DHCore.Dep.Logical.Universe (LogicalWfSig (..))
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Lookup (..),
    MultProd (..),
    Sig,
    Slot (..),
    lookupAlgInd,
 )
import DHCore.Dep.Syntax (
    Expr (..),
    KType,
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RCo (..),
    SlotTag (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    tConApp (..),
 )
import DHCore.Dep.Typing (
    AltsOk,
    AltsOkM (..),
    Entry (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    KArgs (..),
    LookupEntry (..),
    RCoHas (..),
    RuntimeType (..),
    SlotMultsOk (..),
    SlotsOk,
    SlotsOkM (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfKinds (..),
    WfNew (..),
    WfSig,
    WfSlots (..),
    icrLifted,
    liftedResult,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Logical consistency over ModeSideOk ModeL]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Logical consistency ('logicalConsistent', 'logicalConsistentApp') runs
directly over the unified 'LogicalModeOk' judgment
("DHCore.Dep.Logical.ModeFundamental"), combining:

  * Core typing ('HasType'),
  * Adjoint termination-mode checking ('ModeSideOk' at 'ModeL' in
    "DHCore.Dep.Logical.ModeCheck"),
  * Predicative universe stratification ('StratSideOk' over the single
    universe guard in "DHCore.Dep.Logical.Universe"), and
  * Strictly positive, acyclic-newtype signatures ('LogicalWfSig').

The three counterexamples below ('efixInhabitsVoid', 'negNewtypeInhabitsVoid',
'negDataInhabitsVoid') show that unconstrained 'HasType' inhabits an empty
datatype whenever any one of 'EFix'-freedom, acyclic newtypes, or strict
positivity is removed.
-}

--------------------------------------------------------------------------------
-- Logical consistency theorems
--------------------------------------------------------------------------------

-- | No closed 'LogicalModeOk' term inhabits a nullary empty datatype @MkDecl [] []@.
logicalConsistent ::
    forall lvl a.
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl [] []) ->
    LogicalModeOk sig [] [] lvl e (TCon d) ->
    a
logicalConsistent sig d e lws ld de =
    logicalConsistentApp sig d [] [] e lws ld de

-- | No closed 'LogicalModeOk' term inhabits any empty datatype @MkDecl ks []@ applied to @ts@.
logicalConsistentApp ::
    forall lvl a.
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks []) ->
    LogicalModeOk sig [] [] lvl e (tConApp d ts) ->
    a
logicalConsistentApp sig d ks ts e lws ld de =
    case modeCanonicalData sig d ks [] ts e lws ld de of
        CanonicalData _ _ _ _ lcon _ _ -> case lcon of {}

--------------------------------------------------------------------------------
-- Necessity counterexample 1: EFix inhabits Void
--------------------------------------------------------------------------------

-- | Signature containing only @data Void@ at declaration 0.
type VoidSig = [MkDecl [] []]

-- | Value-level copy of 'VoidSig'.
voidSig :: Sig
voidSig = [MkDecl [] []]

-- | 'VoidSig' is well formed in the kernel.
wfVoidSig :: WfSig VoidSig
wfVoidSig = WfDeclsCons WfKindsNil WfConsNil WfDeclsNil

-- | Non-terminating closed term @fix (x :: Void). x@ (type-level alias).
type EFixVoidExpr = EFix (TCon Zero) (EVar Zero)

-- | Non-terminating closed term @fix (x :: Void). x@.
efixVoidExpr :: Expr
efixVoidExpr = EFix (TCon Zero) (EVar Zero)

-- | Unconstrained 'HasType' inhabits @Void@ via 'EFix' even in a strictly positive signature.
efixInhabitsVoid :: HasType VoidSig [] EFixVoidExpr (TCon Zero)
efixInhabitsVoid = TyFix (KCon LHere) (TyVar EHere)

--------------------------------------------------------------------------------
-- Necessity counterexample 2: negative recursive newtype inhabits Void (no EFix)
--------------------------------------------------------------------------------

-- | Signature with @0 = data Void@ and @1 = newtype Bad = MkBad (Bad -> Void)@.
type NegNewtypeSig =
    [ MkDecl [] []
    , MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero))
    ]

-- | Value-level copy of 'NegNewtypeSig'.
negNewtypeSig :: Sig
negNewtypeSig =
    [ MkDecl [] []
    , MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon (Succ Zero)) (TCon Zero))
    ]

-- | Scope witness helper for closed indexed field and representation types.
scopedClosedTy :: foreach (tree :: I.Ty (I.Bounds Zero Zero)) -> I.ImageTy (I.Bounds Zero Zero) (I.forgetTy tree)
scopedClosedTy tree = I.ImageTy (Is tree) Refl

-- | 'NegNewtypeSig' is well formed in the full kernel (though rejected by 'checkLogicalSig').
wfNegNewtypeSig :: WfSig NegNewtypeSig
wfNegNewtypeSig =
    WfDeclsCons
        WfKindsNil
        WfConsNil
        ( WfDeclsNew
            ( WfNew
                WfKindsNil
                (KArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (KRepBoxed KLevVal) (KRepBoxed KLevVal) (KCon (LThere LHere)) (KCon LHere))
                (scopedClosedTy (I.TArr ModeP (I.TTm (I.EMatch Unmatchable)) I.TMultMany (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) (I.TCon (Succ Zero)) (I.TCon Zero) :: I.Ty (I.Bounds Zero Zero)))
            )
            WfDeclsNil
        )

-- | Self-application @\(x :: Bad). (x |> RCoNew Bad) x :: Bad -> Void@ (type-level alias).
type NegNewtypeOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        (EApp (ECastR (EVar Zero) (RCoNew (Succ Zero) [])) (EVar Zero))

-- | Value-level copy of 'NegNewtypeOmega'.
negNewtypeOmega :: Expr
negNewtypeOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        (EApp (ECastR (EVar Zero) (RCoNew (Succ Zero) [])) (EVar Zero))

-- | Curry's paradox @omega (omega |> sym (RCoNew Bad)) :: Void@ (type-level alias).
type NegNewtypeVoidExpr =
    EApp
        NegNewtypeOmega
        (ECastR NegNewtypeOmega (RCoSym (RCoNew (Succ Zero) [])))

-- | Value-level copy of 'NegNewtypeVoidExpr'.
negNewtypeVoidExpr :: Expr
negNewtypeVoidExpr =
    EApp
        negNewtypeOmega
        (ECastR negNewtypeOmega (RCoSym (RCoNew (Succ Zero) [])))

-- | Unconstrained 'HasType' inhabits @Void@ with a negative newtype and zero 'EFix'.
negNewtypeInhabitsVoid :: HasType NegNewtypeSig [] NegNewtypeVoidExpr (TCon Zero)
negNewtypeInhabitsVoid =
    let kBadToVoid :: HasKind NegNewtypeSig g (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero)) KType
        kBadToVoid = KArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (KRepBoxed KLevVal) (KRepBoxed KLevVal) (KCon (LThere LHere)) (KCon LHere)
        dOmega :: HasType NegNewtypeSig [] NegNewtypeOmega (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero))
        dOmega =
            TyLam
                KMultMany
                icrLifted
                (KCon (LThere LHere))
                ( TyApp
                    (TyCastR (TyVar EHere) (RCNew (LThere LHere) KArgsNil) (liftedResult kBadToVoid))
                    (TyVar EHere)
                )
                (fTyTCon Zero)
                (liftedResult (KCon LHere))
     in TyApp
            dOmega
            (TyCastR dOmega (RCSym (RCNew (LThere LHere) KArgsNil)) (liftedResult (KCon (LThere LHere))))

--------------------------------------------------------------------------------
-- Necessity counterexample 3: negative datatype inhabits Void (no EFix, no newtype)
--------------------------------------------------------------------------------

-- | Signature with @0 = data Void@ and @1 = data Bad = MkBad (Bad -> Void)@.
type NegDataSig =
    [ MkDecl [] []
    , MkDecl [] [MkCon [SField TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero))]]
    ]

-- | Value-level copy of 'NegDataSig'.
negDataSig :: Sig
negDataSig =
    [ MkDecl [] []
    , MkDecl [] [MkCon [SField TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon (Succ Zero)) (TCon Zero))]]
    ]

-- | 'NegDataSig' is well formed in the full kernel (though rejected by 'checkLogicalSig').
wfNegDataSig :: WfSig NegDataSig
wfNegDataSig =
    WfDeclsCons
        WfKindsNil
        WfConsNil
        ( WfDeclsCons
            WfKindsNil
            ( WfConsCons
                ( WfCon
                    ( WfSlotsField
                        KMultMany
                        (scopedClosedTy (I.TMultMany :: I.Ty (I.Bounds Zero Zero)))
                        (KArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (KRepBoxed KLevVal) (KRepBoxed KLevVal) (KCon (LThere LHere)) (KCon LHere))
                        (scopedClosedTy (I.TArr ModeP (I.TTm (I.EMatch Unmatchable)) I.TMultMany (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) (I.TCon (Succ Zero)) (I.TCon Zero) :: I.Ty (I.Bounds Zero Zero)))
                        WfSlotsNil
                    )
                )
                WfConsNil
            )
            WfDeclsNil
        )

-- | Self-application @\(x :: Bad). (case x of MkBad f -> f) x :: Bad -> Void@ (type-level alias).
type NegDataOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        ( EApp
            ( ECase
                TMultMany
                (EVar Zero)
                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero))
                [ELam ModeP TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero)) (EVar Zero)]
            )
            (EVar Zero)
        )

-- | Value-level copy of 'NegDataOmega'.
negDataOmega :: Expr
negDataOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        ( EApp
            ( ECase
                TMultMany
                (EVar Zero)
                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon (Succ Zero)) (TCon Zero))
                [ELam ModeP TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon (Succ Zero)) (TCon Zero)) (EVar Zero)]
            )
            (EVar Zero)
        )

-- | Curry's paradox @omega (MkBad omega) :: Void@ (type-level alias).
type NegDataVoidExpr =
    EApp
        NegDataOmega
        (ECon (Succ Zero) Zero [] [TagTm] [] [] [NegDataOmega])

-- | Value-level copy of 'NegDataVoidExpr'.
negDataVoidExpr :: Expr
negDataVoidExpr =
    EApp
        negDataOmega
        (ECon (Succ Zero) Zero [] [TagTm] [] [] [negDataOmega])

-- | Unconstrained 'HasType' inhabits @Void@ with a negative datatype, zero 'EFix', and zero newtypes.
negDataInhabitsVoid :: HasType NegDataSig [] NegDataVoidExpr (TCon Zero)
negDataInhabitsVoid =
    let kBadToVoid :: HasKind NegDataSig g (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero)) KType
        kBadToVoid = KArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (KRepBoxed KLevVal) (KRepBoxed KLevVal) (KCon (LThere LHere)) (KCon LHere)
        dIdBadToVoid ::
            HasType
                NegDataSig
                [ETerm (TCon (Succ Zero))]
                (ELam ModeP TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero)) (EVar Zero))
                ( TArr
                    ModeP
                    (TTm (EMatch Unmatchable))
                    TMultMany
                    TypeHeadLifted
                    TypeHeadLifted
                    (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero))
                    (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero))
                )
        dIdBadToVoid =
            TyLam
                KMultMany
                icrLifted
                kBadToVoid
                (TyVar EHere)
                (fTyTArr ModeP (fTyTTm (fEEMatch Unmatchable)) fTyTMultMany fTyTypeHeadLifted fTyTypeHeadLifted (fTyTCon (Succ Zero)) (fTyTCon Zero))
                (liftedResult kBadToVoid)
        dOmega :: HasType NegDataSig [] NegDataOmega (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon (Succ Zero)) (TCon Zero))
        dOmega =
            TyLam
                KMultMany
                icrLifted
                (KCon (LThere LHere))
                ( TyApp
                    ( TyCase
                        KMultMany
                        (TyVar EHere)
                        (lookupAlgInd (LThere LHere))
                        KArgsNil
                        (liftedResult kBadToVoid)
                        (AltsCons (SlotMultsField MPManyL SlotMultsNil) dIdBadToVoid AltsNil)
                    )
                    (TyVar EHere)
                )
                (fTyTCon Zero)
                (liftedResult (KCon LHere))
     in TyApp
            dOmega
            (TyCon (lookupAlgInd (LThere LHere)) LHere KArgsNil (SlotsField kBadToVoid dOmega SlotsNil))
