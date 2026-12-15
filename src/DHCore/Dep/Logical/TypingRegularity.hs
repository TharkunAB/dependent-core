{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Regularity and universe-level extraction for the standalone reference
judgment 'DHCore.Dep.Logical.Typing.LogicalHasType'.

Kept outside the active adjoint/NbE pipeline so "DHCore.Dep.Logical.NbE" has
zero dependency on "DHCore.Dep.Logical.Typing".
-}
module DHCore.Dep.Logical.TypingRegularity (
    logicalRegularity0 (..),
    isLevelHT (..),
) where

import DHCore.Dep.Context (Is (..), typeOfD)
import DHCore.Dep.Logical.NbE (
    LogicalTypeHit (..),
    isLevel,
    isLevelRT,
    logicalKindSubst,
    lowerFreshLogicalRetKind,
    lowerFreshLogicalRuntime,
    tConAppAbsurd,
 )
import DHCore.Dep.Logical.Typing (
    Level (..),
    LogicalHasType (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    logicalToHasKind,
    logicalToHasType,
 )
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Retained (RetFunView (..), retFunView)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Subst (HitM (..), SubstAtM (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    TermMode (..),
    Ty (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (Entry (..), HasKind (..), HasTypeM (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Level-0 regularity: every Level-0 standalone 'LogicalHasType' derivation has a Level-0 logical runtime type.
logicalRegularity0 ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    LogicalHasType sig g L0 e a ->
    LogicalRuntimeType sig g L0 a
logicalRegularity0 _ _ _ _ (LTyVar _ lrt) = lrt
logicalRegularity0 _ _ _ _ (LTyVarR _ ka) = LLiftedResult ka
logicalRegularity0 _ _ _ _ (LTyVarTR _ ka) = LLiftedResult ka
logicalRegularity0 _ _ _ _ LTyMatch = LLiftedResult LKMatchability
logicalRegularity0 _ _ _ _ LTyMultOne = LLiftedResult LKMultiplicity
logicalRegularity0 _ _ _ _ LTyMultMany = LLiftedResult LKMultiplicity
logicalRegularity0 _ _ _ _ (LTyMultMul _ _) = LLiftedResult LKMultiplicity
logicalRegularity0 _ _ _ _ LTyLit = LPrimitiveResult
logicalRegularity0 sig g (ELam _ _ a body) _ (LTyLam kmp ka de fr) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
        Is b -> case lowerFreshLogicalRuntime sig g a b (logicalToHasKind sig ka) fr (logicalRegularity0 sig (ETerm a : g) body b de) of
            LLiftedResult kb' -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka kb')
            LPrimitiveResult -> LLiftedResult (LKArrPrim (KTm TyMatch Refl) kmp ka)
logicalRegularity0 sig g (ELamR tm vis mp a body) _ (LTyLamR kmp ka kb de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case retFunView tm vis mp a b of
            KeptRetained -> LLiftedResult (LKPi Refl kmp ka kb)
            RequiredUnused fr -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka (lowerFreshLogicalRetKind sig g a b (logicalToHasKind sig ka) fr kb))
logicalRegularity0 sig g (EApp f _) _ (LTyApp df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp a b) -> case logicalRegularity0 sig g f (TArr tm mf mp a b) df of
            LLiftedResult kFun -> case kFun of
                LKArr _ _ _ kb -> LLiftedResult kb
                LKArrPrim _ _ _ -> LPrimitiveResult
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 sig g (EApp f u) _ (LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) -> case logicalRegularity0 sig g f (TPi tm vis mp a b) df of
            LLiftedResult kFun -> case kFun of
                LKPi _ _ _ kb ->
                    LLiftedResult
                        ( logicalKindSubst
                            sig
                            Zero
                            (ERet a : g)
                            g
                            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                            u
                            b
                            (SZ (Is (ERet a)) (HitRet (Is u) (logicalToHasType sig de)))
                            LTHRet
                            kb
                        )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 _ _ _ _ (LTyTLamIdx wk kb _) = LLiftedResult (LKAllIdx (KTm TyMatch Refl) wk kb)
logicalRegularity0 sig g (ETApp f t) _ (LTyTAppIdx df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy a) b) -> case logicalRegularity0 sig g f (TAll tm mf (KTy a) b) df of
            LLiftedResult kFun -> case kFun of
                LKAllIdx _ _ kb -> case kindedCanon t kt of
                    Refl ->
                        LLiftedResult
                            ( logicalKindSubst
                                sig
                                Zero
                                (EType (KTy a) : g)
                                g
                                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                (unreflect t)
                                b
                                (SZ (Is (EType (KTy a))) (HitType (Is t) kt))
                                LTHIdx
                                kb
                            )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 _ _ _ _ (LTyCoLam k1 k2 kb _) = LLiftedResult (LKCoArr k1 k2 kb)
logicalRegularity0 _ _ _ _ (LTyCoLamR k1 k2 kb _) = LLiftedResult (LKCoArrR k1 k2 kb)
logicalRegularity0 sig g (ECoApp f co) _ (LTyCoApp df hco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr t1 t2 b) -> case logicalRegularity0 sig g f (TCoArr t1 t2 b) df of
            LLiftedResult kFun -> case kFun of
                LKCoArr _ _ kb ->
                    LLiftedResult
                        ( logicalKindSubst
                            sig
                            Zero
                            (ECoer t1 t2 : g)
                            g
                            (RANom co)
                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                            b
                            (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) hco))
                            LTHCoer
                            kb
                        )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 sig g (ECoAppR f rco) _ (LTyCoAppR df hrco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case logicalRegularity0 sig g f (TCoArrR t1 t2 b) df of
            LLiftedResult kFun -> case kFun of
                LKCoArrR _ _ kb ->
                    LLiftedResult
                        ( logicalKindSubst
                            sig
                            Zero
                            (ECoerR t1 t2 : g)
                            g
                            (RARep rco)
                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                            b
                            (SZ (Is (ECoerR t1 t2)) (HitRep (Is rco) hrco))
                            LTHCoerR
                            kb
                        )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 _ _ _ _ (LTyCastPrim _ _) = LPrimitiveResult
logicalRegularity0 _ _ _ _ (LTyCast _ _ kt2) = LLiftedResult kt2
logicalRegularity0 _ _ _ _ (LTyCastRPrim _ _) = LPrimitiveResult
logicalRegularity0 _ _ _ _ (LTyCastR _ _ kt2) = LLiftedResult kt2
logicalRegularity0 _ _ (ECon d _ ts _ _ _ _) _ (LTyCon ld _ lka _) =
    LLiftedResult (LKConApp (Is d) (Is ts) ld lka)
logicalRegularity0 _ _ _ _ (LTyCaseMatch _ lr _ _) = lr
logicalRegularity0 _ _ _ _ (LTyCaseLit _ lr _ _ _) = lr
logicalRegularity0 _ _ _ _ (LTyCase _ _ _ _ lr _) = lr
logicalRegularity0 _ _ _ _ (LTyCaseR _ _ _ _ _ _ kr _) = LLiftedResult kr
logicalRegularity0 sig g (ELet _ a _ body) _ (LTyLet _ ka _ db fr _) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
        Is r -> lowerFreshLogicalRuntime sig g a r (logicalToHasKind sig ka) fr (logicalRegularity0 sig (ETerm a : g) body r db)
logicalRegularity0 _ _ _ _ (LTyAbsurd _ _ kr) = LLiftedResult kr
logicalRegularity0 _ _ _ _ (LTyFixNat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kF _ _) = LLiftedResult kF
logicalRegularity0 _ _ _ _ (LTyFixNatR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kF _ _) = LLiftedResult kF
logicalRegularity0 _ _ _ _ (LTyFixData _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kF _ _ _) = LLiftedResult kF

-- | Extract the retained universe 'Level' from a standalone 'LogicalHasType' derivation.
isLevelHT :: LogicalHasType sig g lvl e a -> Is lvl
isLevelHT (LTyVar _ lrt) = isLevelRT lrt
isLevelHT (LTyVarR _ _) = Is L0
isLevelHT (LTyVarTR _ _) = Is L0
isLevelHT LTyMatch = Is L0
isLevelHT LTyMultOne = Is L0
isLevelHT LTyMultMany = Is L0
isLevelHT (LTyMultMul _ _) = Is L0
isLevelHT LTyLit = Is L0
isLevelHT (LTyLam _ _ de _) = isLevelHT de
isLevelHT (LTyLamR _ _ _ de) = isLevelHT de
isLevelHT (LTyApp df _) = isLevelHT df
isLevelHT (LTyAppR df _) = isLevelHT df
isLevelHT (LTyTLamIdx _ _ de) = isLevelHT de
isLevelHT (LTyTAppIdx df _) = isLevelHT df
isLevelHT (LTyTLamType _ _) = Is L1
isLevelHT (LTyTAppType _ _) = Is L1
isLevelHT (LTyCoLam _ _ _ de) = isLevelHT de
isLevelHT (LTyCoLamR _ _ _ de) = isLevelHT de
isLevelHT (LTyCoApp df _) = isLevelHT df
isLevelHT (LTyCoAppR df _) = isLevelHT df
isLevelHT (LTyCastPrim _ _) = Is L0
isLevelHT (LTyCast _ _ _) = Is L0
isLevelHT (LTyCastRPrim _ _) = Is L0
isLevelHT (LTyCastR _ _ _) = Is L0
isLevelHT (LTyCon _ _ _ _) = Is L0
isLevelHT (LTyCaseMatch _ _ dm _) = isLevelHT dm
isLevelHT (LTyCaseLit _ _ _ _ ddef) = isLevelHT ddef
isLevelHT (LTyCase _ _ _ _ _ _) = Is L0
isLevelHT (LTyCaseR _ _ _ _ _ _ _ _) = Is L0
isLevelHT (LTyLet _ _ _ db _ _) = isLevelHT db
isLevelHT (LTyAbsurd _ _ kr) = isLevel kr
isLevelHT (LTyFixNat{}) = Is L0
isLevelHT (LTyFixNatR{}) = Is L0
isLevelHT (LTyFixData{}) = Is L0
isLevelHT (LTy0To1 _) = Is L1
