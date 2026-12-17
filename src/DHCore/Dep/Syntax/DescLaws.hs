{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Homomorphism laws connecting "DHCore.Dep.Syntax" operations to "DHCore.Dep.Desc".

See Note [Multi-sorted Desc transport] in "DHCore.Dep.Desc".
-}
module DHCore.Dep.Syntax.DescLaws (
    DummyRepl4,
    toShiftK,
    toShiftTy,
    toShiftTys,
    toShiftCo,
    toShiftCos,
    toShiftKCo,
    toShiftRCo,
    toShiftRCos,
    toShiftRArg,
    toShiftRArgs,
    toShiftSubMultCo,
    toShiftSizeOrd,
    toShiftSizeSub,
    toShiftCloseCoTarget,
    toShiftE,
    toShiftEs,
    fromShift1K,
    fromShift1Ty,
    fromShift1Tys,
    fromShift1Co,
    fromShift1Cos,
    fromShift1KCo,
    fromShift1RCo,
    fromShift1RCos,
    fromShift1RArg,
    fromShift1RArgs,
    fromShift1SubMultCo,
    fromShift1SizeOrd,
    fromShift1SizeSub,
    fromShift1CloseCoTarget,
    fromShift1E,
    fromShift1Es,
    fromShift2K,
    fromShift2Ty,
    fromShift2Tys,
    fromShift2Co,
    fromShift2Cos,
    fromShift2KCo,
    fromShift2RCo,
    fromShift2RCos,
    fromShift2RArg,
    fromShift2RArgs,
    fromShift2SubMultCo,
    fromShift2SizeOrd,
    fromShift2SizeSub,
    fromShift2CloseCoTarget,
    fromShift2E,
    fromShift2Es,
    toSubstK,
    toSubstTy,
    toSubstTys,
    toSubstCo,
    toSubstCos,
    toSubstKCo,
    toSubstRCo,
    toSubstRCos,
    toSubstRArg,
    toSubstRArgs,
    toSubstSubMultCo,
    toSubstSizeOrd,
    toSubstSizeSub,
    toSubstCloseCoTarget,
    toSubstE,
    toSubstEs,
    fromSubstFreshK,
    fromSubstFreshTy,
    fromSubstFreshTys,
    fromSubstFreshCo,
    fromSubstFreshCos,
    fromSubstFreshKCo,
    fromSubstFreshRCo,
    fromSubstFreshRCos,
    fromSubstFreshRArg,
    fromSubstFreshRArgs,
    fromSubstFreshSubMultCo,
    fromSubstFreshSizeOrd,
    fromSubstFreshSizeSub,
    fromSubstFreshCloseCoTarget,
    fromSubstFreshE,
    fromSubstFreshEs,
    toSubstParamsDK,
    toSubstParamsDTy,
    toSubstParamsDTys,
    toSubstParamsDCo,
    toSubstParamsDCos,
    toSubstParamsDKCo,
    toSubstParamsDRCo,
    toSubstParamsDRCos,
    toSubstParamsDRArg,
    toSubstParamsDRArgs,
    toSubstParamsDSubMultCo,
    toSubstParamsDSizeOrd,
    toSubstParamsDSizeSub,
    toSubstParamsDCloseCoTarget,
    toSubstParamsDE,
    toSubstParamsDEs,
    toIterSubstK,
    toIterSubstTy,
    toIterSubstTys,
    toIterSubstCo,
    toIterSubstCos,
    toIterSubstKCo,
    toIterSubstRCo,
    toIterSubstRCos,
    toIterSubstRArg,
    toIterSubstRArgs,
    toIterSubstSubMultCo,
    toIterSubstSizeOrd,
    toIterSubstSizeSub,
    toIterSubstE,
    toIterSubstEs,
    toShiftRepl,
    toSubstRepl,
    toShiftReplN,
) where

import DHCore.Dep.Desc (
    FreshArg4 (..),
    FreshArgs4 (..),
    FreshTm4 (..),
    FreshTms4 (..),
    Repl4 (..),
    Thicked4 (..),
    Tm4 (..),
    VarSort (..),
    neqThick4,
    shiftRepl4 (..),
    shiftTm4 (..),
    shiftTms4 (..),
    substRepl4 (..),
    substTm4 (..),
    substTms4 (..),
    substVar4 (..),
 )
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc
import DHCore.Type (thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Closed dummy replacement for 'fromSubstFresh*'.
type DummyRepl4 = 'Repl4 ('DCon 'STMatchability []) ('DCon 'STMatchability []) ('DCon 'STMatchability []) ('DCon 'STMatchability []) ('DCon 'STMatchability []) ('DCon 'STMatchability [])

-- | 'toDescK' commutes with 'shiftKind'.
toShiftK :: foreach (c :: Nat) (t :: Kind) -> toDescK (shiftKind c t) :~: shiftTm4 c (toDescK t)
toShiftK c (KTy KClassSort a0) = case toShiftTy c a0 of Refl -> Refl
toShiftK c (KTy (KClassVal h0) a0) = case toShiftTy c h0 of Refl -> case toShiftTy c a0 of Refl -> Refl
toShiftK c (KFun a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftK c a1 of Refl -> case toShiftK (Succ c) a2 of Refl -> Refl
toShiftK c (KCoFun a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftK (Succ c) a2 of Refl -> Refl

-- | 'toDescTy' commutes with 'shiftTy'.
toShiftTy :: foreach (c :: Nat) (t :: Ty) -> toDescTy (shiftTy c t) :~: shiftTm4 c (toDescTy t)
toShiftTy _ (TVar _) = Refl
toShiftTy _ TSort = Refl
toShiftTy c (TTypeHead _ a0) = case toShiftTy c a0 of Refl -> Refl
toShiftTy _ TLevity = Refl
toShiftTy _ (TLevVal _) = Refl
toShiftTy _ TRuntimeRep = Refl
toShiftTy c (TRepBoxed a0) = case toShiftTy c a0 of Refl -> Refl
toShiftTy _ (TRepScalar _) = Refl
toShiftTy c (TRepTuple a0) = case toShiftTys c a0 of Refl -> Refl
toShiftTy c (TRepSum a0) = case toShiftTys c a0 of Refl -> Refl
toShiftTy c (TStatePrim a0) = case toShiftTy c a0 of Refl -> Refl
toShiftTy c (TUnboxedTuple a0 a1) = case toShiftTys c a0 of Refl -> case toShiftTys c a1 of Refl -> Refl
toShiftTy c (TUnboxedSum a0 a1) = case toShiftTys c a0 of Refl -> case toShiftTys c a1 of Refl -> Refl
toShiftTy _ TMatchability = Refl
toShiftTy _ TMultiplicity = Refl
toShiftTy _ TMultOne = Refl
toShiftTy _ TMultMany = Refl
toShiftTy c (TMultMul a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftTy _ TSize = Refl
toShiftTy _ TExtSize = Refl
toShiftTy _ TSize0 = Refl
toShiftTy c (TSizeUp a0) = case toShiftTy c a0 of Refl -> Refl
toShiftTy c (TSolo a0) = case toShiftTy c a0 of Refl -> Refl
toShiftTy c (TSizeMax a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftTy c (TSizeFin a0) = case toShiftTy c a0 of Refl -> Refl
toShiftTy _ TSizeInfty = Refl
toShiftTy c (TSizeLt _ a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftTy c (TSizeLe _ a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftTy c (TSizeSub a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftTy c (TDelayed _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy c a2 of Refl -> Refl
toShiftTy c (TSizeArr a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftTy c (THidden a0) = case toShiftE c a0 of Refl -> Refl
toShiftTy c (TArr _ a0 a1 h1 h2 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy c h1 of Refl -> case toShiftTy c h2 of Refl -> case toShiftTy c a2 of Refl -> case toShiftTy c a3 of Refl -> Refl
toShiftTy c (TAll _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftK c a1 of Refl -> case toShiftTy (Succ c) a2 of Refl -> Refl
toShiftTy c (TExists _ a1 a2) = case toShiftK c a1 of Refl -> case toShiftTy (Succ c) a2 of Refl -> Refl
toShiftTy c (TPi _ _ a1 a2 a3) = case toShiftTy c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftTy (Succ c) a3 of Refl -> Refl
toShiftTy c (TCoArr k0 k1 a0 a1 a2) = case toShiftK c k0 of Refl -> case toShiftK c k1 of Refl -> case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy (Succ c) a2 of Refl -> Refl
toShiftTy c (TCoArrR a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy (Succ c) a2 of Refl -> Refl
toShiftTy _ (TCon _) = Refl
toShiftTy c (TFam _ a1) = case toShiftTys c a1 of Refl -> Refl
toShiftTy _ (TPrim _) = Refl
toShiftTy c (TApp a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftTy c (TCast a0 a1) = case toShiftTy c a0 of Refl -> case toShiftKCo c a1 of Refl -> Refl
toShiftTy c (TCApp a0 a1) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftTy c (TPro _ _ a2 a3) = case toShiftTys c a2 of Refl -> case toShiftTys c a3 of Refl -> Refl
toShiftTy c (TTm a0) = case toShiftE c a0 of Refl -> Refl

-- | 'toDescCo' commutes with 'shiftCo'.
toShiftCo :: foreach (c :: Nat) (t :: Co) -> toDescCo (shiftCo c t) :~: shiftTm4 c (toDescCo t)
toShiftCo _ (CoVar _) = Refl
toShiftCo c (CoRefl a0) = case toShiftTy c a0 of Refl -> Refl
toShiftCo c (CoSym a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoTrans a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoCon _ a1) = case toShiftCos c a1 of Refl -> Refl
toShiftCo c (CoFamily _ _ a2 a3) = case toShiftTys c a2 of Refl -> case toShiftTys c a3 of Refl -> Refl
toShiftCo c (CoFamilyCong _ a1) = case toShiftCos c a1 of Refl -> Refl
toShiftCo c (CoApp a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoAppE a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoCApp a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> Refl
toShiftCo c (CoAppL a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoAppR a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoPro _ _ a2 a3) = case toShiftTys c a2 of Refl -> case toShiftCos c a3 of Refl -> Refl
toShiftCo c (CoStep a0 a1) = case toShiftE c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftCo c (CoNth _ a1) = case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoCall a0 a1) = case toShiftE c a0 of Refl -> case toShiftCos c a1 of Refl -> Refl
toShiftCo c (CoFunExt _ f g p) = case toShiftTy c f of Refl -> case toShiftTy c g of Refl -> case toShiftE c p of Refl -> Refl
toShiftCo c (CoCase a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> case toShiftCos c a3 of Refl -> Refl
toShiftCo c (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> case toShiftCo c a3 of Refl -> case toShiftCo c a4 of Refl -> case toShiftCo c a5 of Refl -> case toShiftCos c a6 of Refl -> Refl
toShiftCo c (CoFieldR _ _ a2 a3 a4 a5) = case toShiftTys c a2 of Refl -> case toShiftRArgs c a3 of Refl -> case toShiftEs c a4 of Refl -> case toShiftRCo c a5 of Refl -> Refl
toShiftCo c (CoCoArrL a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftCo c (CoCoArrR a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftCo c (CoKindDom a0) = case toShiftKCo c a0 of Refl -> Refl
toShiftCo c (CoMultMul a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoSelMult a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSelMultR a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftCo c (CoSizeUp a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSizeUpDom a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSizeMax a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoSizeFin a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSizeFinDom a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSizeLt _ a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoSizeLe _ a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoSizeOrdL a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSizeOrdR a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSizeSub a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoSizeSubL a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoSizeSubR a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoDelayed _ a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoDelayedSize a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftCo c (CoDelayedFn a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftCo c (CoSizeArr a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoSizeArrDom a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftCo c (CoSizeArrCod a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoArr _ a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> case toShiftCo c a3 of Refl -> Refl
toShiftCo c (CoAll _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftK c a1 of Refl -> case toShiftCo (Succ c) a2 of Refl -> Refl
toShiftCo c (CoAllD _ a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftKCo c a1 of Refl -> case toShiftCo (Succ c) a2 of Refl -> Refl
toShiftCo c (CoExists _ a1) = case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoPi _ _ _ a2 a3 a4) = case toShiftTy c a2 of Refl -> case toShiftTy c a3 of Refl -> case toShiftCo (Succ c) a4 of Refl -> Refl
toShiftCo c (CoPiD _ _ _ a2 a3 a4) = case toShiftCo c a2 of Refl -> case toShiftCo c a3 of Refl -> case toShiftCo (Succ c) a4 of Refl -> Refl
toShiftCo c (CoCoArr a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo (Succ c) a2 of Refl -> Refl
toShiftCo c (CoPiDom a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoDom a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoCod a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoInst a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoInstR a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoCoInst a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> Refl
toShiftCo c (CoGRefl a0 a1) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftCo c (CoGReflFun a0 a1) = case toShiftTy c a0 of Refl -> case toShiftKCo c a1 of Refl -> Refl
toShiftCo c (CoLam _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo (Succ c) a2 of Refl -> Refl
toShiftCo c (CoLamR _ _ _ a2 a3 a4) = case toShiftTy c a2 of Refl -> case toShiftCo c a3 of Refl -> case toShiftCo (Succ c) a4 of Refl -> Refl
toShiftCo c (CoTLam _ a0 a1) = case toShiftKCo c a0 of Refl -> case toShiftCo (Succ c) a1 of Refl -> Refl
toShiftCo c (CoCoLam a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo (Succ c) a2 of Refl -> Refl
toShiftCo c (CoFix a0 a1) = case toShiftCo c a0 of Refl -> case toShiftCo (Succ c) a1 of Refl -> Refl
toShiftCo c (CoLet a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> case toShiftCo (Succ c) a3 of Refl -> Refl
toShiftCo c (CoTypeHead _ a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoTypeHeadRep a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoRepBoxed a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoRepBoxedLev a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoRepTuple a0) = case toShiftCos c a0 of Refl -> Refl
toShiftCo c (CoRepTupleNth _ a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoRepSum a0) = case toShiftCos c a0 of Refl -> Refl
toShiftCo c (CoRepSumNth _ a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoStatePrim a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoStatePrimDom a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoUTuple a0 a1) = case toShiftCos c a0 of Refl -> case toShiftCos c a1 of Refl -> Refl
toShiftCo c (CoUTupleRepNth _ a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoUTupleElemNth _ a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoUSum a0 a1) = case toShiftCos c a0 of Refl -> case toShiftCos c a1 of Refl -> Refl
toShiftCo c (CoUSumRepNth _ a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoUSumElemNth _ a0) = case toShiftCo c a0 of Refl -> Refl
toShiftCo c (CoAbsurd a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> Refl

-- | 'toDescKCo' commutes with 'shiftKCo'.
toShiftKCo :: foreach (c :: Nat) (t :: KCo) -> toDescKCo (shiftKCo c t) :~: shiftTm4 c (toDescKCo t)
toShiftKCo c (KCoRefl a0) = case toShiftK c a0 of Refl -> Refl
toShiftKCo c (KCoSym a0) = case toShiftKCo c a0 of Refl -> Refl
toShiftKCo c (KCoTrans a0 a1) = case toShiftKCo c a0 of Refl -> case toShiftKCo c a1 of Refl -> Refl
toShiftKCo c (KCoTy a0) = case toShiftCo c a0 of Refl -> Refl
toShiftKCo c (KCoFunK a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftKCo c a1 of Refl -> case toShiftKCo (Succ c) a2 of Refl -> Refl
toShiftKCo c (KCoCoFun a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftKCo (Succ c) a2 of Refl -> Refl
toShiftKCo c (KCoAllDom a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftKCo c (KCoKind a0) = case toShiftCo c a0 of Refl -> Refl

-- | 'toDescRCo' commutes with 'shiftRCo'.
toShiftRCo :: foreach (c :: Nat) (t :: RCo) -> toDescRCo (shiftRCo c t) :~: shiftTm4 c (toDescRCo t)
toShiftRCo _ (RCoVar _) = Refl
toShiftRCo c (RCoRefl a0) = case toShiftTy c a0 of Refl -> Refl
toShiftRCo c (RCoReplay a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> case toShiftE c a3 of Refl -> Refl
toShiftRCo c (RCoPackPush a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> case toShiftRCo c a3 of Refl -> Refl
toShiftRCo c (RCoSym a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoTrans a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftRCo c a1 of Refl -> Refl
toShiftRCo c (RCoSub a0) = case toShiftCo c a0 of Refl -> Refl
toShiftRCo c (RCoNew _ a1) = case toShiftTys c a1 of Refl -> Refl
toShiftRCo c (RCoArr _ a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftRCo c a2 of Refl -> case toShiftRCo c a3 of Refl -> Refl
toShiftRCo c (RCoAll _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftK c a1 of Refl -> case toShiftRCo (Succ c) a2 of Refl -> Refl
toShiftRCo c (RCoAllD _ a0 a1 a2) = case toShiftCo c a0 of Refl -> case toShiftKCo c a1 of Refl -> case toShiftRCo (Succ c) a2 of Refl -> Refl
toShiftRCo c (RCoExists _ a1) = case toShiftRCo c a1 of Refl -> Refl
toShiftRCo c (RCoPi _ _ _ a2 a3 a4) = case toShiftTy c a2 of Refl -> case toShiftTy c a3 of Refl -> case toShiftRCo (Succ c) a4 of Refl -> Refl
toShiftRCo c (RCoPiD _ _ _ a2 a3 a4) = case toShiftCo c a2 of Refl -> case toShiftCo c a3 of Refl -> case toShiftRCo (Succ c) a4 of Refl -> Refl
toShiftRCo c (RCoCon _ a1) = case toShiftRArgs c a1 of Refl -> Refl
toShiftRCo c (RCoApp a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftRCo c (RCoDom a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoSoloField a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoCod a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoInst a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftRCo c (RCoInstK a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftRCo c (RCoInstArr a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftRCo c (RCoFunDom a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoFunInst a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftRCo c (RCoPiDom a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoInstR a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftRCo c (RCoCoInst a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftRCo c (RCoRCoArrL a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoRCoArrR a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoRCoInst a0 a1) = case toShiftRCo c a0 of Refl -> case toShiftRCo c a1 of Refl -> Refl
toShiftRCo c (RCoField _ _ a2 a3 a4 a5) = case toShiftTys c a2 of Refl -> case toShiftRArgs c a3 of Refl -> case toShiftEs c a4 of Refl -> case toShiftRCo c a5 of Refl -> Refl
toShiftRCo c (RCoSizeArr a0 a1) = case toShiftCo c a0 of Refl -> case toShiftRCo c a1 of Refl -> Refl
toShiftRCo c (RCoSizeArrCod a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoUTuple a0 a1) = case toShiftTys c a0 of Refl -> case toShiftRCos c a1 of Refl -> Refl
toShiftRCo c (RCoUTupleElem _ a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRCo c (RCoUSum a0 a1) = case toShiftTys c a0 of Refl -> case toShiftRCos c a1 of Refl -> Refl
toShiftRCo c (RCoUSumElem _ a0) = case toShiftRCo c a0 of Refl -> Refl

-- | 'toDescRArg' commutes with 'shiftRArg'.
toShiftRArg :: foreach (c :: Nat) (t :: RArg) -> toDescRArg (shiftRArg c t) :~: shiftTm4 c (toDescRArg t)
toShiftRArg c (RANom a0) = case toShiftCo c a0 of Refl -> Refl
toShiftRArg c (RARep a0) = case toShiftRCo c a0 of Refl -> Refl
toShiftRArg c (RAPhant a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftRArg c (RASizeOrd a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftRArg c (RASizeSub a0) = case toShiftSizeSub c a0 of Refl -> Refl

-- | 'toDescSubMultCo' commutes with 'shiftSubMultCo'.
toShiftSubMultCo :: foreach (c :: Nat) (t :: SubMultCo) -> toDescSubMultCo (shiftSubMultCo c t) :~: shiftTm4 c (toDescSubMultCo t)
toShiftSubMultCo c (SMCoRefl a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSubMultCo c (SMCoOne _ a0 a1 h1 h2 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy c h1 of Refl -> case toShiftTy c h2 of Refl -> case toShiftTy c a2 of Refl -> case toShiftTy c a3 of Refl -> Refl
toShiftSubMultCo c (SMCoArr _ a0 a1 h1 h2 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy c h1 of Refl -> case toShiftTy c h2 of Refl -> case toShiftSubMultCo c a2 of Refl -> case toShiftSubMultCo c a3 of Refl -> Refl
toShiftSubMultCo c (SMCoAll _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftK c a1 of Refl -> case toShiftSubMultCo (Succ c) a2 of Refl -> Refl
toShiftSubMultCo c (SMCoPi _ _ a1 a2 a3) = case toShiftTy c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftSubMultCo (Succ c) a3 of Refl -> Refl
toShiftSubMultCo c (SMCoTrans a0 a1) = case toShiftSubMultCo c a0 of Refl -> case toShiftSubMultCo c a1 of Refl -> Refl

-- | 'toDescSizeOrd' commutes with 'shiftSizeOrd'.
toShiftSizeOrd :: foreach (c :: Nat) (t :: SizeOrdEv) -> toDescSizeOrd (shiftSizeOrd c t) :~: shiftTm4 c (toDescSizeOrd t)
toShiftSizeOrd _ (SOrdVar _) = Refl
toShiftSizeOrd c (SOrdCast a0 a1 a2) = case toShiftSizeOrd c a0 of Refl -> case toShiftCo c a1 of Refl -> case toShiftCo c a2 of Refl -> Refl
toShiftSizeOrd c (SOrdReflLe _ a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdZeroLe a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdUpLt a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdTransLe _ a0 a1) = case toShiftSizeOrd c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdTransLt _ a0 a1) = case toShiftSizeOrd c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdTransLtLe _ a0 a1) = case toShiftSizeOrd c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdTransLeLt _ a0 a1) = case toShiftSizeOrd c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdLtToLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdUpMonoLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdUpMonoLt a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdLtUp a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdUpLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdMaxL a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdMaxR a0 a1) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdMaxLubLe a0 a1) = case toShiftSizeOrd c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdMaxLubLt _ a0 a1) = case toShiftSizeOrd c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl
toShiftSizeOrd c (SOrdFinInf a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdLeInf a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdExtZeroLe a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdFinMonoLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdFinUnpackLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdFinLt a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdFinUnpackLt a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdExtLtToLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdExtUpLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdExtLtToUpLe a0) = case toShiftSizeOrd c a0 of Refl -> Refl
toShiftSizeOrd c (SOrdExtMaxLubLe a0 a1) = case toShiftSizeOrd c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl

-- | 'toDescSizeSub' commutes with 'shiftSizeSub'.
toShiftSizeSub :: foreach (c :: Nat) (t :: SizeSubEv) -> toDescSizeSub (shiftSizeSub c t) :~: shiftTm4 c (toDescSizeSub t)
toShiftSizeSub _ (SSubVar _) = Refl
toShiftSizeSub c (SubCast a0 a1) = case toShiftSizeSub c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftSizeSub c (SubRefl a0) = case toShiftTy c a0 of Refl -> Refl
toShiftSizeSub c (SubTrans a0 a1) = case toShiftSizeSub c a0 of Refl -> case toShiftSizeSub c a1 of Refl -> Refl
toShiftSizeSub c (SubFun _ a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftSizeSub c a2 of Refl -> case toShiftSizeSub c a3 of Refl -> Refl
toShiftSizeSub c (SubDelay _ a0 a1 a2 a3 a4 a5) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftTy c a3 of Refl -> case toShiftSizeOrd c a4 of Refl -> case toShiftSizeSub (Succ (Succ c)) a5 of Refl -> Refl
toShiftSizeSub c (SubCov _ _ pre post i j ev) = case toShiftTys c pre of Refl -> case toShiftTys c post of Refl -> case toShiftTy c i of Refl -> case toShiftTy c j of Refl -> case toShiftSizeOrd c ev of Refl -> Refl
toShiftSizeSub c (SubContra _ _ pre post i j ev) = case toShiftTys c pre of Refl -> case toShiftTys c post of Refl -> case toShiftTy c i of Refl -> case toShiftTy c j of Refl -> case toShiftSizeOrd c ev of Refl -> Refl

toShiftCloseCoSlot :: foreach (c :: Nat) (sl :: CloseCoSlot) -> toDescCloseCoSlot (shiftCloseCoSlot c sl) :~: shiftTm4 c (toDescCloseCoSlot sl)
toShiftCloseCoSlot _ CCSlotFresh = Refl
toShiftCloseCoSlot c (CCSlotClose tgt) = case toShiftCloseCoTarget c tgt of Refl -> Refl

toShiftCloseCoSlots :: foreach (c :: Nat) (sls :: List CloseCoSlot) -> toDescCloseCoSlots (shiftCloseCoSlots c sls) :~: shiftTms4 c (toDescCloseCoSlots sls)
toShiftCloseCoSlots _ [] = Refl
toShiftCloseCoSlots c (sl : sls) = case toShiftCloseCoSlot c sl of Refl -> case toShiftCloseCoSlots c sls of Refl -> Refl

toShiftCloseCoPlans :: foreach (c :: Nat) (ps :: List (List CloseCoSlot)) -> toDescCloseCoPlans (shiftCloseCoPlans c ps) :~: shiftTms4 c (toDescCloseCoPlans ps)
toShiftCloseCoPlans _ [] = Refl
toShiftCloseCoPlans c (p : ps) = case toShiftCloseCoSlots c p of Refl -> case toShiftCloseCoPlans c ps of Refl -> Refl

-- | 'toDescCloseCoTarget' commutes with 'shiftCloseCoTarget'.
toShiftCloseCoTarget :: foreach (c :: Nat) (tgt :: CloseCoTarget) -> toDescCloseCoTarget (shiftCloseCoTarget c tgt) :~: shiftTm4 c (toDescCloseCoTarget tgt)
toShiftCloseCoTarget c (CCTCon _ pre post plans) = case toShiftTys c pre of Refl -> case toShiftTys c post of Refl -> case toShiftCloseCoPlans c plans of Refl -> Refl
toShiftCloseCoTarget c (CCTDelay mf fn) = case toShiftTy c mf of Refl -> case toShiftTy c fn of Refl -> Refl
toShiftCloseCoTarget c (CCTArr _ mf mp a tgt) = case toShiftTy c mf of Refl -> case toShiftTy c mp of Refl -> case toShiftTy c a of Refl -> case toShiftCloseCoTarget c tgt of Refl -> Refl

-- | 'toDescE' commutes with 'shiftE'.
toShiftE :: foreach (c :: Nat) (t :: Expr) -> toDescE (shiftE c t) :~: shiftTm4 c (toDescE t)
toShiftE _ (EVar _) = Refl
toShiftE _ (EMatch _) = Refl
toShiftE _ EMultOne = Refl
toShiftE _ EMultMany = Refl
toShiftE c (EMultMul a0 a1) = case toShiftE c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftE _ ESize0 = Refl
toShiftE c (ESizeUp a0) = case toShiftE c a0 of Refl -> Refl
toShiftE c (ESolo a0) = case toShiftE c a0 of Refl -> Refl
toShiftE c (ESizeMax a0 a1) = case toShiftE c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftE c (ESizeFin a0) = case toShiftE c a0 of Refl -> Refl
toShiftE _ ESizeInfty = Refl
toShiftE c (ELam _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE (Succ c) a2 of Refl -> Refl
toShiftE c (ELamR _ _ a1 a2 a3) = case toShiftTy c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftE (Succ c) a3 of Refl -> Refl
toShiftE c (EIntAdd _ a0 a1) = case toShiftE c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftE c (EPrimOp1 _ _ a0) = case toShiftE c a0 of Refl -> Refl
toShiftE c (EPrimOp2 _ _ a0 a1) = case toShiftE c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftE c (EUTuple rs ts es) = case toShiftTys c rs of Refl -> case toShiftTys c ts of Refl -> case toShiftEs c es of Refl -> Refl
toShiftE c (ECaseUTuple e r arm) = case toShiftE c e of Refl -> case toShiftTy c r of Refl -> case toShiftE c arm of Refl -> Refl
toShiftE c (EUSum rs ts _ e) = case toShiftTys c rs of Refl -> case toShiftTys c ts of Refl -> case toShiftE c e of Refl -> Refl
toShiftE c (ECaseUSum e r alts) = case toShiftE c e of Refl -> case toShiftTy c r of Refl -> case toShiftEs c alts of Refl -> Refl
toShiftE c (EApp a0 a1) = case toShiftE c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftE c (ECaseSolo a0 a1) = case toShiftE c a0 of Refl -> case toShiftE c a1 of Refl -> Refl
toShiftE c (ETLam _ a0 a1) = case toShiftK c a0 of Refl -> case toShiftE (Succ c) a1 of Refl -> Refl
toShiftE c (ETApp a0 a1) = case toShiftE c a0 of Refl -> case toShiftTy c a1 of Refl -> Refl
toShiftE c (ECoLam a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE (Succ c) a2 of Refl -> Refl
toShiftE c (ECoLamR a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE (Succ c) a2 of Refl -> Refl
toShiftE c (EPack a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> Refl
toShiftE c (EUnpack a0 a1 a2 a3 a4) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> case toShiftTy c a3 of Refl -> case toShiftE (Succ (Succ c)) a4 of Refl -> Refl
toShiftE c (EObservedCase a0 a1 a2 a3 a4) = case toShiftTy c a0 of Refl -> case toShiftE c a1 of Refl -> case toShiftE c a2 of Refl -> case toShiftTy c a3 of Refl -> case toShiftEs (Succ (Succ c)) a4 of Refl -> Refl
toShiftE c (EObservedField a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftE c a1 of Refl -> case toShiftE c a2 of Refl -> Refl
toShiftE c (EPrivateField a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftE c a1 of Refl -> case toShiftE c a2 of Refl -> Refl
toShiftE c (EUnpackNested a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftE c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftEs (Succ (Succ c)) a3 of Refl -> Refl
toShiftE c (EUnpackCase a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftE c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftEs (Succ c) a3 of Refl -> Refl
toShiftE c (EUnpackPack a0 a1 a2 a3 a4) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftE c a3 of Refl -> case toShiftE (Succ (Succ c)) a4 of Refl -> Refl
toShiftE c (ECoApp a0 a1) = case toShiftE c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftE c (ECoAppR a0 a1) = case toShiftE c a0 of Refl -> case toShiftRCo c a1 of Refl -> Refl
toShiftE c (ECast a0 a1) = case toShiftE c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl
toShiftE c (ECastR a0 a1) = case toShiftE c a0 of Refl -> case toShiftRCo c a1 of Refl -> Refl
toShiftE c (ESubMult a0 a1) = case toShiftE c a0 of Refl -> case toShiftSubMultCo c a1 of Refl -> Refl
toShiftE c (ESizeOrdLam a0 a1) = case toShiftTy c a0 of Refl -> case toShiftE (Succ c) a1 of Refl -> Refl
toShiftE c (ESizeSubLam a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE (Succ c) a2 of Refl -> Refl
toShiftE c (ESizeOrdApp a0 a1) = case toShiftE c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> Refl
toShiftE c (ESizeSubApp a0 a1) = case toShiftE c a0 of Refl -> case toShiftSizeSub c a1 of Refl -> Refl
toShiftE c (EDelay _ a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> Refl
toShiftE c (EForce a0 a1 a2) = case toShiftTy c a0 of Refl -> case toShiftSizeOrd c a1 of Refl -> case toShiftE c a2 of Refl -> Refl
toShiftE c (ECoerceSize a0 a1) = case toShiftE c a0 of Refl -> case toShiftSizeSub c a1 of Refl -> Refl
toShiftE c (ECloseCo tgt body) = case toShiftCloseCoTarget c tgt of Refl -> case toShiftE (Succ c) body of Refl -> Refl
toShiftE c (ECon _ _ a2 _ a4 a5 a6) = case toShiftTys c a2 of Refl -> case toShiftTys c a4 of Refl -> case toShiftRArgs c a5 of Refl -> case toShiftEs c a6 of Refl -> Refl
toShiftE c (ECaseLit a0 a1 _ a3 a4) = case toShiftE c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftEs (Succ c) a3 of Refl -> case toShiftE (Succ c) a4 of Refl -> Refl
toShiftE c (ECase a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftE c a1 of Refl -> case toShiftTy c a2 of Refl -> case toShiftEs c a3 of Refl -> Refl
toShiftE c (ECaseMatch a0 a1 a2 a3) = case toShiftE c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> case toShiftE c a3 of Refl -> Refl
toShiftE c (ECaseR a0 a1 a2 a3 a4 a5) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> case toShiftCo c a3 of Refl -> case toShiftTy c a4 of Refl -> case toShiftEs c a5 of Refl -> Refl
toShiftE c (ELet a0 a1 a2 a3) = case toShiftTy c a0 of Refl -> case toShiftTy c a1 of Refl -> case toShiftE c a2 of Refl -> case toShiftE (Succ c) a3 of Refl -> Refl
toShiftE c (EFix a0 a1) = case toShiftTy c a0 of Refl -> case toShiftE (Succ c) a1 of Refl -> Refl
toShiftE _ (ELit _) = Refl
toShiftE c (ETy a0) = case toShiftTy c a0 of Refl -> Refl
toShiftE c (EAbsurd a0 a1) = case toShiftTy c a0 of Refl -> case toShiftCo c a1 of Refl -> Refl

toShiftTys :: foreach (c :: Nat) (ts :: List Ty) -> toDescTys (shiftTys c ts) :~: shiftTms4 c (toDescTys ts)
toShiftTys _ [] = Refl
toShiftTys c (x : xs) = case toShiftTy c x of Refl -> case toShiftTys c xs of Refl -> Refl

toShiftCos :: foreach (c :: Nat) (ts :: List Co) -> toDescCos (shiftCos c ts) :~: shiftTms4 c (toDescCos ts)
toShiftCos _ [] = Refl
toShiftCos c (x : xs) = case toShiftCo c x of Refl -> case toShiftCos c xs of Refl -> Refl

toShiftRCos :: foreach (c :: Nat) (ts :: List RCo) -> toDescRCos (shiftRCos c ts) :~: shiftTms4 c (toDescRCos ts)
toShiftRCos _ [] = Refl
toShiftRCos c (x : xs) = case toShiftRCo c x of Refl -> case toShiftRCos c xs of Refl -> Refl

toShiftRArgs :: foreach (c :: Nat) (ts :: List RArg) -> toDescRArgs (shiftRArgs c ts) :~: shiftTms4 c (toDescRArgs ts)
toShiftRArgs _ [] = Refl
toShiftRArgs c (x : xs) = case toShiftRArg c x of Refl -> case toShiftRArgs c xs of Refl -> Refl

toShiftEs :: foreach (c :: Nat) (ts :: List Expr) -> toDescEs (shiftEs c ts) :~: shiftTms4 c (toDescEs ts)
toShiftEs _ [] = Refl
toShiftEs c (x : xs) = case toShiftE c x of Refl -> case toShiftEs c xs of Refl -> Refl

-- | 'toDescRepl' commutes with 'shiftRepl'.
toShiftRepl :: foreach (c :: Nat) (r :: Repl) -> toDescRepl (shiftRepl c r) :~: shiftRepl4 c (toDescRepl r)
toShiftRepl c (Repl t (RANom k) e) = case toShiftTy c t of
    Refl -> case toShiftCo c k of
        Refl -> case toShiftE c e of Refl -> Refl
toShiftRepl c (Repl t (RARep r) e) = case toShiftTy c t of
    Refl -> case toShiftRCo c r of
        Refl -> case toShiftE c e of Refl -> Refl
toShiftRepl c (Repl t (RAPhant _ _) e) = case toShiftTy c t of
    Refl -> case toShiftE c e of Refl -> Refl
toShiftRepl c (Repl t (RASizeOrd ev) e) = case toShiftTy c t of
    Refl -> case toShiftSizeOrd c ev of
        Refl -> case toShiftE c e of Refl -> Refl
toShiftRepl c (Repl t (RASizeSub ev) e) = case toShiftTy c t of
    Refl -> case toShiftSizeSub c ev of
        Refl -> case toShiftE c e of Refl -> Refl

-- | 'toDescRepl' commutes with 'shiftReplN'.
toShiftReplN :: foreach (n :: Nat) (r :: Repl) -> toDescRepl (shiftReplN n r) :~: shiftRepl4N n (toDescRepl r)
toShiftReplN Zero _ = Refl
toShiftReplN (Succ n) r = case toShiftRepl Zero (shiftReplN n r) of
    Refl -> case toShiftReplN n r of Refl -> Refl

fromShift1K :: forall (a :: Nat). foreach (t :: Kind) -> fromDescK (shiftTm4 a (toDescK t)) :~: shiftKind a t
fromShift1K (KTy KClassSort a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1K (KTy (KClassVal h0) a0) = case fromShift1Ty @a h0 of Refl -> case fromShift1Ty @a a0 of Refl -> Refl
fromShift1K (KFun a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1K @a a1 of Refl -> case fromShift1K @(Succ a) a2 of Refl -> Refl
fromShift1K (KCoFun a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1K @(Succ a) a2 of Refl -> Refl

fromShift1Ty :: forall (a :: Nat). foreach (t :: Ty) -> fromDescTy (shiftTm4 a (toDescTy t)) :~: shiftTy a t
fromShift1Ty (TVar _) = Refl
fromShift1Ty TSort = Refl
fromShift1Ty (TTypeHead _ a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1Ty TLevity = Refl
fromShift1Ty (TLevVal _) = Refl
fromShift1Ty TRuntimeRep = Refl
fromShift1Ty (TRepBoxed a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1Ty (TRepScalar _) = Refl
fromShift1Ty (TRepTuple a0) = case fromShift1Tys @a a0 of Refl -> Refl
fromShift1Ty (TRepSum a0) = case fromShift1Tys @a a0 of Refl -> Refl
fromShift1Ty (TStatePrim a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1Ty (TUnboxedTuple a0 a1) = case fromShift1Tys @a a0 of Refl -> case fromShift1Tys @a a1 of Refl -> Refl
fromShift1Ty (TUnboxedSum a0 a1) = case fromShift1Tys @a a0 of Refl -> case fromShift1Tys @a a1 of Refl -> Refl
fromShift1Ty TMatchability = Refl
fromShift1Ty TMultiplicity = Refl
fromShift1Ty TMultOne = Refl
fromShift1Ty TMultMany = Refl
fromShift1Ty (TMultMul a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1Ty TSize = Refl
fromShift1Ty TExtSize = Refl
fromShift1Ty TSize0 = Refl
fromShift1Ty (TSizeUp a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1Ty (TSolo a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1Ty (TSizeMax a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1Ty (TSizeFin a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1Ty TSizeInfty = Refl
fromShift1Ty (TSizeLt _ a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1Ty (TSizeLe _ a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1Ty (TSizeSub a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1Ty (TDelayed _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> Refl
fromShift1Ty (TSizeArr a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1Ty (THidden a0) = case fromShift1E @a a0 of Refl -> Refl
fromShift1Ty (TArr _ a0 a1 h1 h2 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a h1 of Refl -> case fromShift1Ty @a h2 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1Ty @a a3 of Refl -> Refl
fromShift1Ty (TAll _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1K @a a1 of Refl -> case fromShift1Ty @(Succ a) a2 of Refl -> Refl
fromShift1Ty (TExists _ a1 a2) = case fromShift1K @a a1 of Refl -> case fromShift1Ty @(Succ a) a2 of Refl -> Refl
fromShift1Ty (TPi _ _ a1 a2 a3) = case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1Ty @(Succ a) a3 of Refl -> Refl
fromShift1Ty (TCoArr k0 k1 a0 a1 a2) = case fromShift1K @a k0 of Refl -> case fromShift1K @a k1 of Refl -> case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @(Succ a) a2 of Refl -> Refl
fromShift1Ty (TCoArrR a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @(Succ a) a2 of Refl -> Refl
fromShift1Ty (TCon _) = Refl
fromShift1Ty (TFam _ a1) = case fromShift1Tys @a a1 of Refl -> Refl
fromShift1Ty (TPrim _) = Refl
fromShift1Ty (TApp a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1Ty (TCast a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1KCo @a a1 of Refl -> Refl
fromShift1Ty (TCApp a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Ty (TPro _ _ a2 a3) = case fromShift1Tys @a a2 of Refl -> case fromShift1Tys @a a3 of Refl -> Refl
fromShift1Ty (TTm a0) = case fromShift1E @a a0 of Refl -> Refl

fromShift1Co :: forall (a :: Nat). foreach (t :: Co) -> fromDescCo (shiftTm4 a (toDescCo t)) :~: shiftCo a t
fromShift1Co (CoVar _) = Refl
fromShift1Co (CoRefl a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1Co (CoSym a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoTrans a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoCon _ a1) = case fromShift1Cos @a a1 of Refl -> Refl
fromShift1Co (CoFamily _ _ a2 a3) = case fromShift1Tys @a a2 of Refl -> case fromShift1Tys @a a3 of Refl -> Refl
fromShift1Co (CoFamilyCong _ a1) = case fromShift1Cos @a a1 of Refl -> Refl
fromShift1Co (CoApp a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoAppE a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoCApp a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> Refl
fromShift1Co (CoAppL a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoAppR a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoPro _ _ a2 a3) = case fromShift1Tys @a a2 of Refl -> case fromShift1Cos @a a3 of Refl -> Refl
fromShift1Co (CoStep a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1Co (CoNth _ a1) = case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoCall a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1Cos @a a1 of Refl -> Refl
fromShift1Co (CoFunExt _ f g p) = case fromShift1Ty @a f of Refl -> case fromShift1Ty @a g of Refl -> case fromShift1E @a p of Refl -> Refl
fromShift1Co (CoCase a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> case fromShift1Cos @a a3 of Refl -> Refl
fromShift1Co (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> case fromShift1Co @a a3 of Refl -> case fromShift1Co @a a4 of Refl -> case fromShift1Co @a a5 of Refl -> case fromShift1Cos @a a6 of Refl -> Refl
fromShift1Co (CoFieldR _ _ a2 a3 a4 a5) = case fromShift1Tys @a a2 of Refl -> case fromShift1RArgs @a a3 of Refl -> case fromShift1Es @a a4 of Refl -> case fromShift1RCo @a a5 of Refl -> Refl
fromShift1Co (CoCoArrL a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1Co (CoCoArrR a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1Co (CoKindDom a0) = case fromShift1KCo @a a0 of Refl -> Refl
fromShift1Co (CoMultMul a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoSelMult a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSelMultR a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1Co (CoSizeUp a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSizeUpDom a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSizeMax a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoSizeFin a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSizeFinDom a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSizeLt _ a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoSizeLe _ a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoSizeOrdL a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSizeOrdR a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSizeSub a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoSizeSubL a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoSizeSubR a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoDelayed _ a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoDelayedSize a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1Co (CoDelayedFn a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1Co (CoSizeArr a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoSizeArrDom a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1Co (CoSizeArrCod a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoArr _ a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> case fromShift1Co @a a3 of Refl -> Refl
fromShift1Co (CoAll _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1K @a a1 of Refl -> case fromShift1Co @(Succ a) a2 of Refl -> Refl
fromShift1Co (CoAllD _ a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1KCo @a a1 of Refl -> case fromShift1Co @(Succ a) a2 of Refl -> Refl
fromShift1Co (CoExists _ a1) = case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoPi _ _ _ a2 a3 a4) = case fromShift1Ty @a a2 of Refl -> case fromShift1Ty @a a3 of Refl -> case fromShift1Co @(Succ a) a4 of Refl -> Refl
fromShift1Co (CoPiD _ _ _ a2 a3 a4) = case fromShift1Co @a a2 of Refl -> case fromShift1Co @a a3 of Refl -> case fromShift1Co @(Succ a) a4 of Refl -> Refl
fromShift1Co (CoCoArr a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @(Succ a) a2 of Refl -> Refl
fromShift1Co (CoPiDom a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoDom a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoCod a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoInst a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoInstR a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoCoInst a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> Refl
fromShift1Co (CoGRefl a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1Co (CoGReflFun a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1KCo @a a1 of Refl -> Refl
fromShift1Co (CoLam _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @(Succ a) a2 of Refl -> Refl
fromShift1Co (CoLamR _ _ _ a2 a3 a4) = case fromShift1Ty @a a2 of Refl -> case fromShift1Co @a a3 of Refl -> case fromShift1Co @(Succ a) a4 of Refl -> Refl
fromShift1Co (CoTLam _ a0 a1) = case fromShift1KCo @a a0 of Refl -> case fromShift1Co @(Succ a) a1 of Refl -> Refl
fromShift1Co (CoCoLam a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @(Succ a) a2 of Refl -> Refl
fromShift1Co (CoFix a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @(Succ a) a1 of Refl -> Refl
fromShift1Co (CoLet a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> case fromShift1Co @(Succ a) a3 of Refl -> Refl
fromShift1Co (CoTypeHead _ a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoTypeHeadRep a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoRepBoxed a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoRepBoxedLev a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoRepTuple a0) = case fromShift1Cos @a a0 of Refl -> Refl
fromShift1Co (CoRepTupleNth _ a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoRepSum a0) = case fromShift1Cos @a a0 of Refl -> Refl
fromShift1Co (CoRepSumNth _ a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoStatePrim a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoStatePrimDom a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoUTuple a0 a1) = case fromShift1Cos @a a0 of Refl -> case fromShift1Cos @a a1 of Refl -> Refl
fromShift1Co (CoUTupleRepNth _ a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoUTupleElemNth _ a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoUSum a0 a1) = case fromShift1Cos @a a0 of Refl -> case fromShift1Cos @a a1 of Refl -> Refl
fromShift1Co (CoUSumRepNth _ a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoUSumElemNth _ a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1Co (CoAbsurd a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> Refl

fromShift1KCo :: forall (a :: Nat). foreach (t :: KCo) -> fromDescKCo (shiftTm4 a (toDescKCo t)) :~: shiftKCo a t
fromShift1KCo (KCoRefl a0) = case fromShift1K @a a0 of Refl -> Refl
fromShift1KCo (KCoSym a0) = case fromShift1KCo @a a0 of Refl -> Refl
fromShift1KCo (KCoTrans a0 a1) = case fromShift1KCo @a a0 of Refl -> case fromShift1KCo @a a1 of Refl -> Refl
fromShift1KCo (KCoTy a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1KCo (KCoFunK a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1KCo @a a1 of Refl -> case fromShift1KCo @(Succ a) a2 of Refl -> Refl
fromShift1KCo (KCoCoFun a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1KCo @(Succ a) a2 of Refl -> Refl
fromShift1KCo (KCoAllDom a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1KCo (KCoKind a0) = case fromShift1Co @a a0 of Refl -> Refl

fromShift1RCo :: forall (a :: Nat). foreach (t :: RCo) -> fromDescRCo (shiftTm4 a (toDescRCo t)) :~: shiftRCo a t
fromShift1RCo (RCoVar _) = Refl
fromShift1RCo (RCoRefl a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1RCo (RCoReplay a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> case fromShift1E @a a3 of Refl -> Refl
fromShift1RCo (RCoPackPush a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> case fromShift1RCo @a a3 of Refl -> Refl
fromShift1RCo (RCoSym a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoTrans a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1RCo @a a1 of Refl -> Refl
fromShift1RCo (RCoSub a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1RCo (RCoNew _ a1) = case fromShift1Tys @a a1 of Refl -> Refl
fromShift1RCo (RCoArr _ a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1RCo @a a2 of Refl -> case fromShift1RCo @a a3 of Refl -> Refl
fromShift1RCo (RCoAll _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1K @a a1 of Refl -> case fromShift1RCo @(Succ a) a2 of Refl -> Refl
fromShift1RCo (RCoAllD _ a0 a1 a2) = case fromShift1Co @a a0 of Refl -> case fromShift1KCo @a a1 of Refl -> case fromShift1RCo @(Succ a) a2 of Refl -> Refl
fromShift1RCo (RCoExists _ a1) = case fromShift1RCo @a a1 of Refl -> Refl
fromShift1RCo (RCoPi _ _ _ a2 a3 a4) = case fromShift1Ty @a a2 of Refl -> case fromShift1Ty @a a3 of Refl -> case fromShift1RCo @(Succ a) a4 of Refl -> Refl
fromShift1RCo (RCoPiD _ _ _ a2 a3 a4) = case fromShift1Co @a a2 of Refl -> case fromShift1Co @a a3 of Refl -> case fromShift1RCo @(Succ a) a4 of Refl -> Refl
fromShift1RCo (RCoCon _ a1) = case fromShift1RArgs @a a1 of Refl -> Refl
fromShift1RCo (RCoApp a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1RCo (RCoDom a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoSoloField a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoCod a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoInst a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1RCo (RCoInstK a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1RCo (RCoInstArr a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1RCo (RCoFunDom a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoFunInst a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1RCo (RCoPiDom a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoInstR a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1RCo (RCoCoInst a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1RCo (RCoRCoArrL a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoRCoArrR a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoRCoInst a0 a1) = case fromShift1RCo @a a0 of Refl -> case fromShift1RCo @a a1 of Refl -> Refl
fromShift1RCo (RCoField _ _ a2 a3 a4 a5) = case fromShift1Tys @a a2 of Refl -> case fromShift1RArgs @a a3 of Refl -> case fromShift1Es @a a4 of Refl -> case fromShift1RCo @a a5 of Refl -> Refl
fromShift1RCo (RCoSizeArr a0 a1) = case fromShift1Co @a a0 of Refl -> case fromShift1RCo @a a1 of Refl -> Refl
fromShift1RCo (RCoSizeArrCod a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoUTuple a0 a1) = case fromShift1Tys @a a0 of Refl -> case fromShift1RCos @a a1 of Refl -> Refl
fromShift1RCo (RCoUTupleElem _ a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RCo (RCoUSum a0 a1) = case fromShift1Tys @a a0 of Refl -> case fromShift1RCos @a a1 of Refl -> Refl
fromShift1RCo (RCoUSumElem _ a0) = case fromShift1RCo @a a0 of Refl -> Refl

fromShift1RArg :: forall (a :: Nat). foreach (t :: RArg) -> fromDescRArg (shiftTm4 a (toDescRArg t)) :~: shiftRArg a t
fromShift1RArg (RANom a0) = case fromShift1Co @a a0 of Refl -> Refl
fromShift1RArg (RARep a0) = case fromShift1RCo @a a0 of Refl -> Refl
fromShift1RArg (RAPhant a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1RArg (RASizeOrd a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1RArg (RASizeSub a0) = case fromShift1SizeSub @a a0 of Refl -> Refl

fromShift1SubMultCo :: forall (a :: Nat). foreach (t :: SubMultCo) -> fromDescSubMultCo (shiftTm4 a (toDescSubMultCo t)) :~: shiftSubMultCo a t
fromShift1SubMultCo (SMCoRefl a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SubMultCo (SMCoOne _ a0 a1 h1 h2 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a h1 of Refl -> case fromShift1Ty @a h2 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1Ty @a a3 of Refl -> Refl
fromShift1SubMultCo (SMCoArr _ a0 a1 h1 h2 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a h1 of Refl -> case fromShift1Ty @a h2 of Refl -> case fromShift1SubMultCo @a a2 of Refl -> case fromShift1SubMultCo @a a3 of Refl -> Refl
fromShift1SubMultCo (SMCoAll _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1K @a a1 of Refl -> case fromShift1SubMultCo @(Succ a) a2 of Refl -> Refl
fromShift1SubMultCo (SMCoPi _ _ a1 a2 a3) = case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1SubMultCo @(Succ a) a3 of Refl -> Refl
fromShift1SubMultCo (SMCoTrans a0 a1) = case fromShift1SubMultCo @a a0 of Refl -> case fromShift1SubMultCo @a a1 of Refl -> Refl

fromShift1SizeOrd :: forall (a :: Nat). foreach (t :: SizeOrdEv) -> fromDescSizeOrd (shiftTm4 a (toDescSizeOrd t)) :~: shiftSizeOrd a t
fromShift1SizeOrd (SOrdVar _) = Refl
fromShift1SizeOrd (SOrdCast a0 a1 a2) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> case fromShift1Co @a a2 of Refl -> Refl
fromShift1SizeOrd (SOrdReflLe _ a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdZeroLe a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdUpLt a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdTransLe _ a0 a1) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdTransLt _ a0 a1) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdTransLtLe _ a0 a1) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdTransLeLt _ a0 a1) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdLtToLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdUpMonoLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdUpMonoLt a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdLtUp a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdUpLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdMaxL a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdMaxR a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdMaxLubLe a0 a1) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdMaxLubLt _ a0 a1) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl
fromShift1SizeOrd (SOrdFinInf a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdLeInf a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdExtZeroLe a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdFinMonoLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdFinUnpackLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdFinLt a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdFinUnpackLt a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdExtLtToLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdExtUpLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdExtLtToUpLe a0) = case fromShift1SizeOrd @a a0 of Refl -> Refl
fromShift1SizeOrd (SOrdExtMaxLubLe a0 a1) = case fromShift1SizeOrd @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl

fromShift1SizeSub :: forall (a :: Nat). foreach (t :: SizeSubEv) -> fromDescSizeSub (shiftTm4 a (toDescSizeSub t)) :~: shiftSizeSub a t
fromShift1SizeSub (SSubVar _) = Refl
fromShift1SizeSub (SubCast a0 a1) = case fromShift1SizeSub @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1SizeSub (SubRefl a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1SizeSub (SubTrans a0 a1) = case fromShift1SizeSub @a a0 of Refl -> case fromShift1SizeSub @a a1 of Refl -> Refl
fromShift1SizeSub (SubFun _ a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1SizeSub @a a2 of Refl -> case fromShift1SizeSub @a a3 of Refl -> Refl
fromShift1SizeSub (SubDelay _ a0 a1 a2 a3 a4 a5) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1Ty @a a3 of Refl -> case fromShift1SizeOrd @a a4 of Refl -> case fromShift1SizeSub @(Succ (Succ a)) a5 of Refl -> Refl
fromShift1SizeSub (SubCov _ _ pre post i j ev) = case fromShift1Tys @a pre of Refl -> case fromShift1Tys @a post of Refl -> case fromShift1Ty @a i of Refl -> case fromShift1Ty @a j of Refl -> case fromShift1SizeOrd @a ev of Refl -> Refl
fromShift1SizeSub (SubContra _ _ pre post i j ev) = case fromShift1Tys @a pre of Refl -> case fromShift1Tys @a post of Refl -> case fromShift1Ty @a i of Refl -> case fromShift1Ty @a j of Refl -> case fromShift1SizeOrd @a ev of Refl -> Refl

fromShift1CloseCoSlot :: forall (a :: Nat). foreach (sl :: CloseCoSlot) -> fromDescCloseCoSlot (shiftTm4 a (toDescCloseCoSlot sl)) :~: shiftCloseCoSlot a sl
fromShift1CloseCoSlot CCSlotFresh = Refl
fromShift1CloseCoSlot (CCSlotClose tgt) = case fromShift1CloseCoTarget @a tgt of Refl -> Refl

fromShift1CloseCoSlots :: forall (a :: Nat). foreach (sls :: List CloseCoSlot) -> fromDescCloseCoSlots (shiftTms4 a (toDescCloseCoSlots sls)) :~: shiftCloseCoSlots a sls
fromShift1CloseCoSlots [] = Refl
fromShift1CloseCoSlots (sl : sls) = case fromShift1CloseCoSlot @a sl of Refl -> case fromShift1CloseCoSlots @a sls of Refl -> Refl

fromShift1CloseCoPlans :: forall (a :: Nat). foreach (ps :: List (List CloseCoSlot)) -> fromDescCloseCoPlans (shiftTms4 a (toDescCloseCoPlans ps)) :~: shiftCloseCoPlans a ps
fromShift1CloseCoPlans [] = Refl
fromShift1CloseCoPlans (p : ps) = case fromShift1CloseCoSlots @a p of Refl -> case fromShift1CloseCoPlans @a ps of Refl -> Refl

fromShift1CloseCoTarget :: forall (a :: Nat). foreach (tgt :: CloseCoTarget) -> fromDescCloseCoTarget (shiftTm4 a (toDescCloseCoTarget tgt)) :~: shiftCloseCoTarget a tgt
fromShift1CloseCoTarget (CCTCon _ pre post plans) = case fromShift1Tys @a pre of Refl -> case fromShift1Tys @a post of Refl -> case fromShift1CloseCoPlans @a plans of Refl -> Refl
fromShift1CloseCoTarget (CCTDelay mf fn) = case fromShift1Ty @a mf of Refl -> case fromShift1Ty @a fn of Refl -> Refl
fromShift1CloseCoTarget (CCTArr _ mf mp a0 tgt) = case fromShift1Ty @a mf of Refl -> case fromShift1Ty @a mp of Refl -> case fromShift1Ty @a a0 of Refl -> case fromShift1CloseCoTarget @a tgt of Refl -> Refl

fromShift1E :: forall (a :: Nat). foreach (t :: Expr) -> fromDescE (shiftTm4 a (toDescE t)) :~: shiftE a t
fromShift1E (EVar _) = Refl
fromShift1E (EMatch _) = Refl
fromShift1E EMultOne = Refl
fromShift1E EMultMany = Refl
fromShift1E (EMultMul a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1E ESize0 = Refl
fromShift1E (ESizeUp a0) = case fromShift1E @a a0 of Refl -> Refl
fromShift1E (ESolo a0) = case fromShift1E @a a0 of Refl -> Refl
fromShift1E (ESizeMax a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1E (ESizeFin a0) = case fromShift1E @a a0 of Refl -> Refl
fromShift1E ESizeInfty = Refl
fromShift1E (ELam _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @(Succ a) a2 of Refl -> Refl
fromShift1E (ELamR _ _ a1 a2 a3) = case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1E @(Succ a) a3 of Refl -> Refl
fromShift1E (EIntAdd _ a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1E (EPrimOp1 _ _ a0) = case fromShift1E @a a0 of Refl -> Refl
fromShift1E (EPrimOp2 _ _ a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1E (EUTuple rs ts es) = case fromShift1Tys @a rs of Refl -> case fromShift1Tys @a ts of Refl -> case fromShift1Es @a es of Refl -> Refl
fromShift1E (ECaseUTuple e r arm) = case fromShift1E @a e of Refl -> case fromShift1Ty @a r of Refl -> case fromShift1E @a arm of Refl -> Refl
fromShift1E (EUSum rs ts _ e) = case fromShift1Tys @a rs of Refl -> case fromShift1Tys @a ts of Refl -> case fromShift1E @a e of Refl -> Refl
fromShift1E (ECaseUSum e r alts) = case fromShift1E @a e of Refl -> case fromShift1Ty @a r of Refl -> case fromShift1Es @a alts of Refl -> Refl
fromShift1E (EApp a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1E (ECaseSolo a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1E @a a1 of Refl -> Refl
fromShift1E (ETLam _ a0 a1) = case fromShift1K @a a0 of Refl -> case fromShift1E @(Succ a) a1 of Refl -> Refl
fromShift1E (ETApp a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> Refl
fromShift1E (ECoLam a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @(Succ a) a2 of Refl -> Refl
fromShift1E (ECoLamR a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @(Succ a) a2 of Refl -> Refl
fromShift1E (EPack a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> Refl
fromShift1E (EUnpack a0 a1 a2 a3 a4) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> case fromShift1Ty @a a3 of Refl -> case fromShift1E @(Succ (Succ a)) a4 of Refl -> Refl
fromShift1E (EObservedCase a0 a1 a2 a3 a4) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @a a1 of Refl -> case fromShift1E @a a2 of Refl -> case fromShift1Ty @a a3 of Refl -> case fromShift1Es @(Succ (Succ a)) a4 of Refl -> Refl
fromShift1E (EObservedField a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @a a1 of Refl -> case fromShift1E @a a2 of Refl -> Refl
fromShift1E (EPrivateField a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @a a1 of Refl -> case fromShift1E @a a2 of Refl -> Refl
fromShift1E (EUnpackNested a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1Es @(Succ (Succ a)) a3 of Refl -> Refl
fromShift1E (EUnpackCase a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1Es @(Succ a) a3 of Refl -> Refl
fromShift1E (EUnpackPack a0 a1 a2 a3 a4) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1E @a a3 of Refl -> case fromShift1E @(Succ (Succ a)) a4 of Refl -> Refl
fromShift1E (ECoApp a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1E (ECoAppR a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1RCo @a a1 of Refl -> Refl
fromShift1E (ECast a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl
fromShift1E (ECastR a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1RCo @a a1 of Refl -> Refl
fromShift1E (ESubMult a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1SubMultCo @a a1 of Refl -> Refl
fromShift1E (ESizeOrdLam a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @(Succ a) a1 of Refl -> Refl
fromShift1E (ESizeSubLam a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @(Succ a) a2 of Refl -> Refl
fromShift1E (ESizeOrdApp a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> Refl
fromShift1E (ESizeSubApp a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1SizeSub @a a1 of Refl -> Refl
fromShift1E (EDelay _ a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> Refl
fromShift1E (EForce a0 a1 a2) = case fromShift1Ty @a a0 of Refl -> case fromShift1SizeOrd @a a1 of Refl -> case fromShift1E @a a2 of Refl -> Refl
fromShift1E (ECoerceSize a0 a1) = case fromShift1E @a a0 of Refl -> case fromShift1SizeSub @a a1 of Refl -> Refl
fromShift1E (ECloseCo tgt body) = case fromShift1CloseCoTarget @a tgt of Refl -> case fromShift1E @(Succ a) body of Refl -> Refl
fromShift1E (ECon _ _ a2 _ a4 a5 a6) = case fromShift1Tys @a a2 of Refl -> case fromShift1Tys @a a4 of Refl -> case fromShift1RArgs @a a5 of Refl -> case fromShift1Es @a a6 of Refl -> Refl
fromShift1E (ECaseLit a0 a1 _ a3 a4) = case fromShift1E @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1Es @(Succ a) a3 of Refl -> case fromShift1E @(Succ a) a4 of Refl -> Refl
fromShift1E (ECase a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @a a1 of Refl -> case fromShift1Ty @a a2 of Refl -> case fromShift1Es @a a3 of Refl -> Refl
fromShift1E (ECaseMatch a0 a1 a2 a3) = case fromShift1E @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> case fromShift1E @a a3 of Refl -> Refl
fromShift1E (ECaseR a0 a1 a2 a3 a4 a5) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> case fromShift1Co @a a3 of Refl -> case fromShift1Ty @a a4 of Refl -> case fromShift1Es @a a5 of Refl -> Refl
fromShift1E (ELet a0 a1 a2 a3) = case fromShift1Ty @a a0 of Refl -> case fromShift1Ty @a a1 of Refl -> case fromShift1E @a a2 of Refl -> case fromShift1E @(Succ a) a3 of Refl -> Refl
fromShift1E (EFix a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1E @(Succ a) a1 of Refl -> Refl
fromShift1E (ELit _) = Refl
fromShift1E (ETy a0) = case fromShift1Ty @a a0 of Refl -> Refl
fromShift1E (EAbsurd a0 a1) = case fromShift1Ty @a a0 of Refl -> case fromShift1Co @a a1 of Refl -> Refl

fromShift1Tys :: forall (a :: Nat). foreach (ts :: List Ty) -> fromDescTys (shiftTms4 a (toDescTys ts)) :~: shiftTys a ts
fromShift1Tys [] = Refl
fromShift1Tys (x : xs) = case fromShift1Ty @a x of Refl -> case fromShift1Tys @a xs of Refl -> Refl

fromShift1Cos :: forall (a :: Nat). foreach (ts :: List Co) -> fromDescCos (shiftTms4 a (toDescCos ts)) :~: shiftCos a ts
fromShift1Cos [] = Refl
fromShift1Cos (x : xs) = case fromShift1Co @a x of Refl -> case fromShift1Cos @a xs of Refl -> Refl

fromShift1RCos :: forall (a :: Nat). foreach (ts :: List RCo) -> fromDescRCos (shiftTms4 a (toDescRCos ts)) :~: shiftRCos a ts
fromShift1RCos [] = Refl
fromShift1RCos (x : xs) = case fromShift1RCo @a x of Refl -> case fromShift1RCos @a xs of Refl -> Refl

fromShift1RArgs :: forall (a :: Nat). foreach (ts :: List RArg) -> fromDescRArgs (shiftTms4 a (toDescRArgs ts)) :~: shiftRArgs a ts
fromShift1RArgs [] = Refl
fromShift1RArgs (x : xs) = case fromShift1RArg @a x of Refl -> case fromShift1RArgs @a xs of Refl -> Refl

fromShift1Es :: forall (a :: Nat). foreach (ts :: List Expr) -> fromDescEs (shiftTms4 a (toDescEs ts)) :~: shiftEs a ts
fromShift1Es [] = Refl
fromShift1Es (x : xs) = case fromShift1E @a x of Refl -> case fromShift1Es @a xs of Refl -> Refl

fromShift2K :: forall (a :: Nat) (b :: Nat). foreach (t :: Kind) -> fromDescK (shiftTm4 a (shiftTm4 b (toDescK t))) :~: shiftKind a (shiftKind b t)
fromShift2K (KTy KClassSort a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2K (KTy (KClassVal h0) a0) = case fromShift2Ty @a @b h0 of Refl -> case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2K (KFun a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2K @a @b a1 of Refl -> case fromShift2K @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2K (KCoFun a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2K @(Succ a) @(Succ b) a2 of Refl -> Refl

fromShift2Ty :: forall (a :: Nat) (b :: Nat). foreach (t :: Ty) -> fromDescTy (shiftTm4 a (shiftTm4 b (toDescTy t))) :~: shiftTy a (shiftTy b t)
fromShift2Ty (TVar _) = Refl
fromShift2Ty TSort = Refl
fromShift2Ty (TTypeHead _ a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2Ty TLevity = Refl
fromShift2Ty (TLevVal _) = Refl
fromShift2Ty TRuntimeRep = Refl
fromShift2Ty (TRepBoxed a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2Ty (TRepScalar _) = Refl
fromShift2Ty (TRepTuple a0) = case fromShift2Tys @a @b a0 of Refl -> Refl
fromShift2Ty (TRepSum a0) = case fromShift2Tys @a @b a0 of Refl -> Refl
fromShift2Ty (TStatePrim a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2Ty (TUnboxedTuple a0 a1) = case fromShift2Tys @a @b a0 of Refl -> case fromShift2Tys @a @b a1 of Refl -> Refl
fromShift2Ty (TUnboxedSum a0 a1) = case fromShift2Tys @a @b a0 of Refl -> case fromShift2Tys @a @b a1 of Refl -> Refl
fromShift2Ty TMatchability = Refl
fromShift2Ty TMultiplicity = Refl
fromShift2Ty TMultOne = Refl
fromShift2Ty TMultMany = Refl
fromShift2Ty (TMultMul a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2Ty TSize = Refl
fromShift2Ty TExtSize = Refl
fromShift2Ty TSize0 = Refl
fromShift2Ty (TSizeUp a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2Ty (TSolo a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2Ty (TSizeMax a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2Ty (TSizeFin a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2Ty TSizeInfty = Refl
fromShift2Ty (TSizeLt _ a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2Ty (TSizeLe _ a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2Ty (TSizeSub a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2Ty (TDelayed _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> Refl
fromShift2Ty (TSizeArr a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2Ty (THidden a0) = case fromShift2E @a @b a0 of Refl -> Refl
fromShift2Ty (TArr _ a0 a1 h1 h2 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b h1 of Refl -> case fromShift2Ty @a @b h2 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2Ty @a @b a3 of Refl -> Refl
fromShift2Ty (TAll _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2K @a @b a1 of Refl -> case fromShift2Ty @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Ty (TExists _ a1 a2) = case fromShift2K @a @b a1 of Refl -> case fromShift2Ty @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Ty (TPi _ _ a1 a2 a3) = case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2Ty @(Succ a) @(Succ b) a3 of Refl -> Refl
fromShift2Ty (TCoArr k0 k1 a0 a1 a2) = case fromShift2K @a @b k0 of Refl -> case fromShift2K @a @b k1 of Refl -> case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Ty (TCoArrR a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Ty (TCon _) = Refl
fromShift2Ty (TFam _ a1) = case fromShift2Tys @a @b a1 of Refl -> Refl
fromShift2Ty (TPrim _) = Refl
fromShift2Ty (TApp a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2Ty (TCast a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2KCo @a @b a1 of Refl -> Refl
fromShift2Ty (TCApp a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Ty (TPro _ _ a2 a3) = case fromShift2Tys @a @b a2 of Refl -> case fromShift2Tys @a @b a3 of Refl -> Refl
fromShift2Ty (TTm a0) = case fromShift2E @a @b a0 of Refl -> Refl

fromShift2Co :: forall (a :: Nat) (b :: Nat). foreach (t :: Co) -> fromDescCo (shiftTm4 a (shiftTm4 b (toDescCo t))) :~: shiftCo a (shiftCo b t)
fromShift2Co (CoVar _) = Refl
fromShift2Co (CoRefl a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2Co (CoSym a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoTrans a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoCon _ a1) = case fromShift2Cos @a @b a1 of Refl -> Refl
fromShift2Co (CoFamily _ _ a2 a3) = case fromShift2Tys @a @b a2 of Refl -> case fromShift2Tys @a @b a3 of Refl -> Refl
fromShift2Co (CoFamilyCong _ a1) = case fromShift2Cos @a @b a1 of Refl -> Refl
fromShift2Co (CoApp a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoAppE a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoCApp a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> Refl
fromShift2Co (CoAppL a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoAppR a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoPro _ _ a2 a3) = case fromShift2Tys @a @b a2 of Refl -> case fromShift2Cos @a @b a3 of Refl -> Refl
fromShift2Co (CoStep a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2Co (CoNth _ a1) = case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoCall a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2Cos @a @b a1 of Refl -> Refl
fromShift2Co (CoFunExt _ f g p) = case fromShift2Ty @a @b f of Refl -> case fromShift2Ty @a @b g of Refl -> case fromShift2E @a @b p of Refl -> Refl
fromShift2Co (CoCase a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> case fromShift2Cos @a @b a3 of Refl -> Refl
fromShift2Co (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> case fromShift2Co @a @b a3 of Refl -> case fromShift2Co @a @b a4 of Refl -> case fromShift2Co @a @b a5 of Refl -> case fromShift2Cos @a @b a6 of Refl -> Refl
fromShift2Co (CoFieldR _ _ a2 a3 a4 a5) = case fromShift2Tys @a @b a2 of Refl -> case fromShift2RArgs @a @b a3 of Refl -> case fromShift2Es @a @b a4 of Refl -> case fromShift2RCo @a @b a5 of Refl -> Refl
fromShift2Co (CoCoArrL a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2Co (CoCoArrR a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2Co (CoKindDom a0) = case fromShift2KCo @a @b a0 of Refl -> Refl
fromShift2Co (CoMultMul a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoSelMult a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSelMultR a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeUp a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeUpDom a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeMax a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoSizeFin a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeFinDom a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeLt _ a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoSizeLe _ a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoSizeOrdL a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeOrdR a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeSub a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoSizeSubL a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeSubR a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoDelayed _ a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoDelayedSize a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2Co (CoDelayedFn a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeArr a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoSizeArrDom a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2Co (CoSizeArrCod a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoArr _ a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> case fromShift2Co @a @b a3 of Refl -> Refl
fromShift2Co (CoAll _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2K @a @b a1 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Co (CoAllD _ a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2KCo @a @b a1 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Co (CoExists _ a1) = case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoPi _ _ _ a2 a3 a4) = case fromShift2Ty @a @b a2 of Refl -> case fromShift2Ty @a @b a3 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a4 of Refl -> Refl
fromShift2Co (CoPiD _ _ _ a2 a3 a4) = case fromShift2Co @a @b a2 of Refl -> case fromShift2Co @a @b a3 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a4 of Refl -> Refl
fromShift2Co (CoCoArr a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Co (CoPiDom a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoDom a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoCod a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoInst a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoInstR a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoCoInst a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> Refl
fromShift2Co (CoGRefl a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2Co (CoGReflFun a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2KCo @a @b a1 of Refl -> Refl
fromShift2Co (CoLam _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Co (CoLamR _ _ _ a2 a3 a4) = case fromShift2Ty @a @b a2 of Refl -> case fromShift2Co @a @b a3 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a4 of Refl -> Refl
fromShift2Co (CoTLam _ a0 a1) = case fromShift2KCo @a @b a0 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a1 of Refl -> Refl
fromShift2Co (CoCoLam a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2Co (CoFix a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a1 of Refl -> Refl
fromShift2Co (CoLet a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> case fromShift2Co @(Succ a) @(Succ b) a3 of Refl -> Refl
fromShift2Co (CoTypeHead _ a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoTypeHeadRep a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoRepBoxed a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoRepBoxedLev a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoRepTuple a0) = case fromShift2Cos @a @b a0 of Refl -> Refl
fromShift2Co (CoRepTupleNth _ a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoRepSum a0) = case fromShift2Cos @a @b a0 of Refl -> Refl
fromShift2Co (CoRepSumNth _ a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoStatePrim a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoStatePrimDom a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoUTuple a0 a1) = case fromShift2Cos @a @b a0 of Refl -> case fromShift2Cos @a @b a1 of Refl -> Refl
fromShift2Co (CoUTupleRepNth _ a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoUTupleElemNth _ a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoUSum a0 a1) = case fromShift2Cos @a @b a0 of Refl -> case fromShift2Cos @a @b a1 of Refl -> Refl
fromShift2Co (CoUSumRepNth _ a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoUSumElemNth _ a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2Co (CoAbsurd a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> Refl

fromShift2KCo :: forall (a :: Nat) (b :: Nat). foreach (t :: KCo) -> fromDescKCo (shiftTm4 a (shiftTm4 b (toDescKCo t))) :~: shiftKCo a (shiftKCo b t)
fromShift2KCo (KCoRefl a0) = case fromShift2K @a @b a0 of Refl -> Refl
fromShift2KCo (KCoSym a0) = case fromShift2KCo @a @b a0 of Refl -> Refl
fromShift2KCo (KCoTrans a0 a1) = case fromShift2KCo @a @b a0 of Refl -> case fromShift2KCo @a @b a1 of Refl -> Refl
fromShift2KCo (KCoTy a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2KCo (KCoFunK a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2KCo @a @b a1 of Refl -> case fromShift2KCo @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2KCo (KCoCoFun a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2KCo @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2KCo (KCoAllDom a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2KCo (KCoKind a0) = case fromShift2Co @a @b a0 of Refl -> Refl

fromShift2RCo :: forall (a :: Nat) (b :: Nat). foreach (t :: RCo) -> fromDescRCo (shiftTm4 a (shiftTm4 b (toDescRCo t))) :~: shiftRCo a (shiftRCo b t)
fromShift2RCo (RCoVar _) = Refl
fromShift2RCo (RCoRefl a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2RCo (RCoReplay a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> case fromShift2E @a @b a3 of Refl -> Refl
fromShift2RCo (RCoPackPush a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> case fromShift2RCo @a @b a3 of Refl -> Refl
fromShift2RCo (RCoSym a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoTrans a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2RCo @a @b a1 of Refl -> Refl
fromShift2RCo (RCoSub a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2RCo (RCoNew _ a1) = case fromShift2Tys @a @b a1 of Refl -> Refl
fromShift2RCo (RCoArr _ a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2RCo @a @b a2 of Refl -> case fromShift2RCo @a @b a3 of Refl -> Refl
fromShift2RCo (RCoAll _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2K @a @b a1 of Refl -> case fromShift2RCo @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2RCo (RCoAllD _ a0 a1 a2) = case fromShift2Co @a @b a0 of Refl -> case fromShift2KCo @a @b a1 of Refl -> case fromShift2RCo @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2RCo (RCoExists _ a1) = case fromShift2RCo @a @b a1 of Refl -> Refl
fromShift2RCo (RCoPi _ _ _ a2 a3 a4) = case fromShift2Ty @a @b a2 of Refl -> case fromShift2Ty @a @b a3 of Refl -> case fromShift2RCo @(Succ a) @(Succ b) a4 of Refl -> Refl
fromShift2RCo (RCoPiD _ _ _ a2 a3 a4) = case fromShift2Co @a @b a2 of Refl -> case fromShift2Co @a @b a3 of Refl -> case fromShift2RCo @(Succ a) @(Succ b) a4 of Refl -> Refl
fromShift2RCo (RCoCon _ a1) = case fromShift2RArgs @a @b a1 of Refl -> Refl
fromShift2RCo (RCoApp a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2RCo (RCoDom a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoSoloField a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoCod a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoInst a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2RCo (RCoInstK a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2RCo (RCoInstArr a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2RCo (RCoFunDom a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoFunInst a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2RCo (RCoPiDom a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoInstR a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2RCo (RCoCoInst a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2RCo (RCoRCoArrL a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoRCoArrR a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoRCoInst a0 a1) = case fromShift2RCo @a @b a0 of Refl -> case fromShift2RCo @a @b a1 of Refl -> Refl
fromShift2RCo (RCoField _ _ a2 a3 a4 a5) = case fromShift2Tys @a @b a2 of Refl -> case fromShift2RArgs @a @b a3 of Refl -> case fromShift2Es @a @b a4 of Refl -> case fromShift2RCo @a @b a5 of Refl -> Refl
fromShift2RCo (RCoSizeArr a0 a1) = case fromShift2Co @a @b a0 of Refl -> case fromShift2RCo @a @b a1 of Refl -> Refl
fromShift2RCo (RCoSizeArrCod a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoUTuple a0 a1) = case fromShift2Tys @a @b a0 of Refl -> case fromShift2RCos @a @b a1 of Refl -> Refl
fromShift2RCo (RCoUTupleElem _ a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RCo (RCoUSum a0 a1) = case fromShift2Tys @a @b a0 of Refl -> case fromShift2RCos @a @b a1 of Refl -> Refl
fromShift2RCo (RCoUSumElem _ a0) = case fromShift2RCo @a @b a0 of Refl -> Refl

fromShift2RArg :: forall (a :: Nat) (b :: Nat). foreach (t :: RArg) -> fromDescRArg (shiftTm4 a (shiftTm4 b (toDescRArg t))) :~: shiftRArg a (shiftRArg b t)
fromShift2RArg (RANom a0) = case fromShift2Co @a @b a0 of Refl -> Refl
fromShift2RArg (RARep a0) = case fromShift2RCo @a @b a0 of Refl -> Refl
fromShift2RArg (RAPhant a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2RArg (RASizeOrd a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2RArg (RASizeSub a0) = case fromShift2SizeSub @a @b a0 of Refl -> Refl

fromShift2SubMultCo :: forall (a :: Nat) (b :: Nat). foreach (t :: SubMultCo) -> fromDescSubMultCo (shiftTm4 a (shiftTm4 b (toDescSubMultCo t))) :~: shiftSubMultCo a (shiftSubMultCo b t)
fromShift2SubMultCo (SMCoRefl a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SubMultCo (SMCoOne _ a0 a1 h1 h2 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b h1 of Refl -> case fromShift2Ty @a @b h2 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2Ty @a @b a3 of Refl -> Refl
fromShift2SubMultCo (SMCoArr _ a0 a1 h1 h2 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b h1 of Refl -> case fromShift2Ty @a @b h2 of Refl -> case fromShift2SubMultCo @a @b a2 of Refl -> case fromShift2SubMultCo @a @b a3 of Refl -> Refl
fromShift2SubMultCo (SMCoAll _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2K @a @b a1 of Refl -> case fromShift2SubMultCo @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2SubMultCo (SMCoPi _ _ a1 a2 a3) = case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2SubMultCo @(Succ a) @(Succ b) a3 of Refl -> Refl
fromShift2SubMultCo (SMCoTrans a0 a1) = case fromShift2SubMultCo @a @b a0 of Refl -> case fromShift2SubMultCo @a @b a1 of Refl -> Refl

fromShift2SizeOrd :: forall (a :: Nat) (b :: Nat). foreach (t :: SizeOrdEv) -> fromDescSizeOrd (shiftTm4 a (shiftTm4 b (toDescSizeOrd t))) :~: shiftSizeOrd a (shiftSizeOrd b t)
fromShift2SizeOrd (SOrdVar _) = Refl
fromShift2SizeOrd (SOrdCast a0 a1 a2) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> case fromShift2Co @a @b a2 of Refl -> Refl
fromShift2SizeOrd (SOrdReflLe _ a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdZeroLe a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdUpLt a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdTransLe _ a0 a1) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdTransLt _ a0 a1) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdTransLtLe _ a0 a1) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdTransLeLt _ a0 a1) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdLtToLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdUpMonoLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdUpMonoLt a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdLtUp a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdUpLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdMaxL a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdMaxR a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdMaxLubLe a0 a1) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdMaxLubLt _ a0 a1) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl
fromShift2SizeOrd (SOrdFinInf a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdLeInf a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdExtZeroLe a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdFinMonoLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdFinUnpackLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdFinLt a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdFinUnpackLt a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdExtLtToLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdExtUpLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdExtLtToUpLe a0) = case fromShift2SizeOrd @a @b a0 of Refl -> Refl
fromShift2SizeOrd (SOrdExtMaxLubLe a0 a1) = case fromShift2SizeOrd @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl

fromShift2SizeSub :: forall (a :: Nat) (b :: Nat). foreach (t :: SizeSubEv) -> fromDescSizeSub (shiftTm4 a (shiftTm4 b (toDescSizeSub t))) :~: shiftSizeSub a (shiftSizeSub b t)
fromShift2SizeSub (SSubVar _) = Refl
fromShift2SizeSub (SubCast a0 a1) = case fromShift2SizeSub @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2SizeSub (SubRefl a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2SizeSub (SubTrans a0 a1) = case fromShift2SizeSub @a @b a0 of Refl -> case fromShift2SizeSub @a @b a1 of Refl -> Refl
fromShift2SizeSub (SubFun _ a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2SizeSub @a @b a2 of Refl -> case fromShift2SizeSub @a @b a3 of Refl -> Refl
fromShift2SizeSub (SubDelay _ a0 a1 a2 a3 a4 a5) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2Ty @a @b a3 of Refl -> case fromShift2SizeOrd @a @b a4 of Refl -> case fromShift2SizeSub @(Succ (Succ a)) @(Succ (Succ b)) a5 of Refl -> Refl
fromShift2SizeSub (SubCov _ _ pre post i j ev) = case fromShift2Tys @a @b pre of Refl -> case fromShift2Tys @a @b post of Refl -> case fromShift2Ty @a @b i of Refl -> case fromShift2Ty @a @b j of Refl -> case fromShift2SizeOrd @a @b ev of Refl -> Refl
fromShift2SizeSub (SubContra _ _ pre post i j ev) = case fromShift2Tys @a @b pre of Refl -> case fromShift2Tys @a @b post of Refl -> case fromShift2Ty @a @b i of Refl -> case fromShift2Ty @a @b j of Refl -> case fromShift2SizeOrd @a @b ev of Refl -> Refl

fromShift2CloseCoSlot :: forall (a :: Nat) (b :: Nat). foreach (sl :: CloseCoSlot) -> fromDescCloseCoSlot (shiftTm4 a (shiftTm4 b (toDescCloseCoSlot sl))) :~: shiftCloseCoSlot a (shiftCloseCoSlot b sl)
fromShift2CloseCoSlot CCSlotFresh = Refl
fromShift2CloseCoSlot (CCSlotClose tgt) = case fromShift2CloseCoTarget @a @b tgt of Refl -> Refl

fromShift2CloseCoSlots :: forall (a :: Nat) (b :: Nat). foreach (sls :: List CloseCoSlot) -> fromDescCloseCoSlots (shiftTms4 a (shiftTms4 b (toDescCloseCoSlots sls))) :~: shiftCloseCoSlots a (shiftCloseCoSlots b sls)
fromShift2CloseCoSlots [] = Refl
fromShift2CloseCoSlots (sl : sls) = case fromShift2CloseCoSlot @a @b sl of Refl -> case fromShift2CloseCoSlots @a @b sls of Refl -> Refl

fromShift2CloseCoPlans :: forall (a :: Nat) (b :: Nat). foreach (ps :: List (List CloseCoSlot)) -> fromDescCloseCoPlans (shiftTms4 a (shiftTms4 b (toDescCloseCoPlans ps))) :~: shiftCloseCoPlans a (shiftCloseCoPlans b ps)
fromShift2CloseCoPlans [] = Refl
fromShift2CloseCoPlans (p : ps) = case fromShift2CloseCoSlots @a @b p of Refl -> case fromShift2CloseCoPlans @a @b ps of Refl -> Refl

fromShift2CloseCoTarget :: forall (a :: Nat) (b :: Nat). foreach (tgt :: CloseCoTarget) -> fromDescCloseCoTarget (shiftTm4 a (shiftTm4 b (toDescCloseCoTarget tgt))) :~: shiftCloseCoTarget a (shiftCloseCoTarget b tgt)
fromShift2CloseCoTarget (CCTCon _ pre post plans) = case fromShift2Tys @a @b pre of Refl -> case fromShift2Tys @a @b post of Refl -> case fromShift2CloseCoPlans @a @b plans of Refl -> Refl
fromShift2CloseCoTarget (CCTDelay mf fn) = case fromShift2Ty @a @b mf of Refl -> case fromShift2Ty @a @b fn of Refl -> Refl
fromShift2CloseCoTarget (CCTArr _ mf mp a0 tgt) = case fromShift2Ty @a @b mf of Refl -> case fromShift2Ty @a @b mp of Refl -> case fromShift2Ty @a @b a0 of Refl -> case fromShift2CloseCoTarget @a @b tgt of Refl -> Refl

fromShift2E :: forall (a :: Nat) (b :: Nat). foreach (t :: Expr) -> fromDescE (shiftTm4 a (shiftTm4 b (toDescE t))) :~: shiftE a (shiftE b t)
fromShift2E (EVar _) = Refl
fromShift2E (EMatch _) = Refl
fromShift2E EMultOne = Refl
fromShift2E EMultMany = Refl
fromShift2E (EMultMul a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2E ESize0 = Refl
fromShift2E (ESizeUp a0) = case fromShift2E @a @b a0 of Refl -> Refl
fromShift2E (ESolo a0) = case fromShift2E @a @b a0 of Refl -> Refl
fromShift2E (ESizeMax a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2E (ESizeFin a0) = case fromShift2E @a @b a0 of Refl -> Refl
fromShift2E ESizeInfty = Refl
fromShift2E (ELam _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2E (ELamR _ _ a1 a2 a3) = case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2E @(Succ a) @(Succ b) a3 of Refl -> Refl
fromShift2E (EIntAdd _ a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2E (EPrimOp1 _ _ a0) = case fromShift2E @a @b a0 of Refl -> Refl
fromShift2E (EPrimOp2 _ _ a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2E (EUTuple rs ts es) = case fromShift2Tys @a @b rs of Refl -> case fromShift2Tys @a @b ts of Refl -> case fromShift2Es @a @b es of Refl -> Refl
fromShift2E (ECaseUTuple e r arm) = case fromShift2E @a @b e of Refl -> case fromShift2Ty @a @b r of Refl -> case fromShift2E @a @b arm of Refl -> Refl
fromShift2E (EUSum rs ts _ e) = case fromShift2Tys @a @b rs of Refl -> case fromShift2Tys @a @b ts of Refl -> case fromShift2E @a @b e of Refl -> Refl
fromShift2E (ECaseUSum e r alts) = case fromShift2E @a @b e of Refl -> case fromShift2Ty @a @b r of Refl -> case fromShift2Es @a @b alts of Refl -> Refl
fromShift2E (EApp a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2E (ECaseSolo a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> Refl
fromShift2E (ETLam _ a0 a1) = case fromShift2K @a @b a0 of Refl -> case fromShift2E @(Succ a) @(Succ b) a1 of Refl -> Refl
fromShift2E (ETApp a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> Refl
fromShift2E (ECoLam a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2E (ECoLamR a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2E (EPack a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> Refl
fromShift2E (EUnpack a0 a1 a2 a3 a4) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> case fromShift2Ty @a @b a3 of Refl -> case fromShift2E @(Succ (Succ a)) @(Succ (Succ b)) a4 of Refl -> Refl
fromShift2E (EObservedCase a0 a1 a2 a3 a4) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> case fromShift2Ty @a @b a3 of Refl -> case fromShift2Es @(Succ (Succ a)) @(Succ (Succ b)) a4 of Refl -> Refl
fromShift2E (EObservedField a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> Refl
fromShift2E (EPrivateField a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> Refl
fromShift2E (EUnpackNested a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2Es @(Succ (Succ a)) @(Succ (Succ b)) a3 of Refl -> Refl
fromShift2E (EUnpackCase a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2Es @(Succ a) @(Succ b) a3 of Refl -> Refl
fromShift2E (EUnpackPack a0 a1 a2 a3 a4) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2E @a @b a3 of Refl -> case fromShift2E @(Succ (Succ a)) @(Succ (Succ b)) a4 of Refl -> Refl
fromShift2E (ECoApp a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2E (ECoAppR a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2RCo @a @b a1 of Refl -> Refl
fromShift2E (ECast a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl
fromShift2E (ECastR a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2RCo @a @b a1 of Refl -> Refl
fromShift2E (ESubMult a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2SubMultCo @a @b a1 of Refl -> Refl
fromShift2E (ESizeOrdLam a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @(Succ a) @(Succ b) a1 of Refl -> Refl
fromShift2E (ESizeSubLam a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @(Succ a) @(Succ b) a2 of Refl -> Refl
fromShift2E (ESizeOrdApp a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> Refl
fromShift2E (ESizeSubApp a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2SizeSub @a @b a1 of Refl -> Refl
fromShift2E (EDelay _ a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> Refl
fromShift2E (EForce a0 a1 a2) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2SizeOrd @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> Refl
fromShift2E (ECoerceSize a0 a1) = case fromShift2E @a @b a0 of Refl -> case fromShift2SizeSub @a @b a1 of Refl -> Refl
fromShift2E (ECloseCo tgt body) = case fromShift2CloseCoTarget @a @b tgt of Refl -> case fromShift2E @(Succ a) @(Succ b) body of Refl -> Refl
fromShift2E (ECon _ _ a2 _ a4 a5 a6) = case fromShift2Tys @a @b a2 of Refl -> case fromShift2Tys @a @b a4 of Refl -> case fromShift2RArgs @a @b a5 of Refl -> case fromShift2Es @a @b a6 of Refl -> Refl
fromShift2E (ECaseLit a0 a1 _ a3 a4) = case fromShift2E @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2Es @(Succ a) @(Succ b) a3 of Refl -> case fromShift2E @(Succ a) @(Succ b) a4 of Refl -> Refl
fromShift2E (ECase a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @a @b a1 of Refl -> case fromShift2Ty @a @b a2 of Refl -> case fromShift2Es @a @b a3 of Refl -> Refl
fromShift2E (ECaseMatch a0 a1 a2 a3) = case fromShift2E @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> case fromShift2E @a @b a3 of Refl -> Refl
fromShift2E (ECaseR a0 a1 a2 a3 a4 a5) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> case fromShift2Co @a @b a3 of Refl -> case fromShift2Ty @a @b a4 of Refl -> case fromShift2Es @a @b a5 of Refl -> Refl
fromShift2E (ELet a0 a1 a2 a3) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Ty @a @b a1 of Refl -> case fromShift2E @a @b a2 of Refl -> case fromShift2E @(Succ a) @(Succ b) a3 of Refl -> Refl
fromShift2E (EFix a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2E @(Succ a) @(Succ b) a1 of Refl -> Refl
fromShift2E (ELit _) = Refl
fromShift2E (ETy a0) = case fromShift2Ty @a @b a0 of Refl -> Refl
fromShift2E (EAbsurd a0 a1) = case fromShift2Ty @a @b a0 of Refl -> case fromShift2Co @a @b a1 of Refl -> Refl

fromShift2Tys :: forall (a :: Nat) (b :: Nat). foreach (ts :: List Ty) -> fromDescTys (shiftTms4 a (shiftTms4 b (toDescTys ts))) :~: shiftTys a (shiftTys b ts)
fromShift2Tys [] = Refl
fromShift2Tys (x : xs) = case fromShift2Ty @a @b x of Refl -> case fromShift2Tys @a @b xs of Refl -> Refl

fromShift2Cos :: forall (a :: Nat) (b :: Nat). foreach (ts :: List Co) -> fromDescCos (shiftTms4 a (shiftTms4 b (toDescCos ts))) :~: shiftCos a (shiftCos b ts)
fromShift2Cos [] = Refl
fromShift2Cos (x : xs) = case fromShift2Co @a @b x of Refl -> case fromShift2Cos @a @b xs of Refl -> Refl

fromShift2RCos :: forall (a :: Nat) (b :: Nat). foreach (ts :: List RCo) -> fromDescRCos (shiftTms4 a (shiftTms4 b (toDescRCos ts))) :~: shiftRCos a (shiftRCos b ts)
fromShift2RCos [] = Refl
fromShift2RCos (x : xs) = case fromShift2RCo @a @b x of Refl -> case fromShift2RCos @a @b xs of Refl -> Refl

fromShift2RArgs :: forall (a :: Nat) (b :: Nat). foreach (ts :: List RArg) -> fromDescRArgs (shiftTms4 a (shiftTms4 b (toDescRArgs ts))) :~: shiftRArgs a (shiftRArgs b ts)
fromShift2RArgs [] = Refl
fromShift2RArgs (x : xs) = case fromShift2RArg @a @b x of Refl -> case fromShift2RArgs @a @b xs of Refl -> Refl

fromShift2Es :: forall (a :: Nat) (b :: Nat). foreach (ts :: List Expr) -> fromDescEs (shiftTms4 a (shiftTms4 b (toDescEs ts))) :~: shiftEs a (shiftEs b ts)
fromShift2Es [] = Refl
fromShift2Es (x : xs) = case fromShift2E @a @b x of Refl -> case fromShift2Es @a @b xs of Refl -> Refl

toSubstVarTyWith :: foreach (s :: Repl) (r :: Repl4 SynTag) (m :: Maybe Nat) -> toDescRepl s :~: r -> toDescTy (substVar s m) :~: substVar4 VTy r m
toSubstVarTyWith _ _ (Just _) _ = Refl
toSubstVarTyWith (Repl _ (RANom _) _) _ Nothing Refl = Refl
toSubstVarTyWith (Repl _ (RARep _) _) _ Nothing Refl = Refl
toSubstVarTyWith (Repl _ (RAPhant _ _) _) _ Nothing Refl = Refl
toSubstVarTyWith (Repl _ (RASizeOrd _) _) _ Nothing Refl = Refl
toSubstVarTyWith (Repl _ (RASizeSub _) _) _ Nothing Refl = Refl

toSubstVarCoWith :: foreach (s :: Repl) (r :: Repl4 SynTag) (m :: Maybe Nat) -> toDescRepl s :~: r -> toDescCo (substCoVar s m) :~: substVar4 VCo r m
toSubstVarCoWith _ _ (Just _) _ = Refl
toSubstVarCoWith (Repl _ (RANom _) _) _ Nothing Refl = Refl
toSubstVarCoWith (Repl _ (RARep _) _) _ Nothing Refl = Refl
toSubstVarCoWith (Repl _ (RAPhant _ _) _) _ Nothing Refl = Refl
toSubstVarCoWith (Repl _ (RASizeOrd _) _) _ Nothing Refl = Refl
toSubstVarCoWith (Repl _ (RASizeSub _) _) _ Nothing Refl = Refl

toSubstVarRCoWith :: foreach (s :: Repl) (r :: Repl4 SynTag) (m :: Maybe Nat) -> toDescRepl s :~: r -> toDescRCo (substRCoVar s m) :~: substVar4 VRCo r m
toSubstVarRCoWith _ _ (Just _) _ = Refl
toSubstVarRCoWith (Repl _ (RANom _) _) _ Nothing Refl = Refl
toSubstVarRCoWith (Repl _ (RARep _) _) _ Nothing Refl = Refl
toSubstVarRCoWith (Repl _ (RAPhant _ _) _) _ Nothing Refl = Refl
toSubstVarRCoWith (Repl _ (RASizeOrd _) _) _ Nothing Refl = Refl
toSubstVarRCoWith (Repl _ (RASizeSub _) _) _ Nothing Refl = Refl

toSubstVarEWith :: foreach (s :: Repl) (r :: Repl4 SynTag) (m :: Maybe Nat) -> toDescRepl s :~: r -> toDescE (substEVar s m) :~: substVar4 VEx r m
toSubstVarEWith _ _ (Just _) _ = Refl
toSubstVarEWith (Repl _ (RANom _) _) _ Nothing Refl = Refl
toSubstVarEWith (Repl _ (RARep _) _) _ Nothing Refl = Refl
toSubstVarEWith (Repl _ (RAPhant _ _) _) _ Nothing Refl = Refl
toSubstVarEWith (Repl _ (RASizeOrd _) _) _ Nothing Refl = Refl
toSubstVarEWith (Repl _ (RASizeSub _) _) _ Nothing Refl = Refl

toSubstVarSizeOrdWith :: foreach (s :: Repl) (r :: Repl4 SynTag) (m :: Maybe Nat) -> toDescRepl s :~: r -> toDescSizeOrd (substSizeOrdVar s m) :~: substVar4 VSizeOrd r m
toSubstVarSizeOrdWith _ _ (Just _) _ = Refl
toSubstVarSizeOrdWith (Repl _ (RANom _) _) _ Nothing Refl = Refl
toSubstVarSizeOrdWith (Repl _ (RARep _) _) _ Nothing Refl = Refl
toSubstVarSizeOrdWith (Repl _ (RAPhant _ _) _) _ Nothing Refl = Refl
toSubstVarSizeOrdWith (Repl _ (RASizeOrd _) _) _ Nothing Refl = Refl
toSubstVarSizeOrdWith (Repl _ (RASizeSub _) _) _ Nothing Refl = Refl

toSubstVarSizeSubWith :: foreach (s :: Repl) (r :: Repl4 SynTag) (m :: Maybe Nat) -> toDescRepl s :~: r -> toDescSizeSub (substSizeSubVar s m) :~: substVar4 VSizeSub r m
toSubstVarSizeSubWith _ _ (Just _) _ = Refl
toSubstVarSizeSubWith (Repl _ (RANom _) _) _ Nothing Refl = Refl
toSubstVarSizeSubWith (Repl _ (RARep _) _) _ Nothing Refl = Refl
toSubstVarSizeSubWith (Repl _ (RAPhant _ _) _) _ Nothing Refl = Refl
toSubstVarSizeSubWith (Repl _ (RASizeOrd _) _) _ Nothing Refl = Refl
toSubstVarSizeSubWith (Repl _ (RASizeSub _) _) _ Nothing Refl = Refl

-- | Shift a deferred replacement-translation proof under one binder.
toShiftReplWith :: foreach (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> toDescRepl (shiftRepl Zero s) :~: shiftRepl4 Zero r
toShiftReplWith s _ Refl = toShiftRepl Zero s

-- | 'toDescK' commutes with 'substKind' (lazy in binder shifts).
toSubstKWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: Kind) -> toDescK (substKind c s t) :~: substTm4 c r (toDescK t)
toSubstKWith c s r eqS (KTy KClassSort a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstKWith c s r eqS (KTy (KClassVal h0) a0) = case toSubstTyWith c s r eqS h0 of Refl -> case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstKWith c s r eqS (KFun a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstKWith c s r eqS a1 of Refl -> case toSubstKWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstKWith c s r eqS (KCoFun a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstKWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl

-- | 'toDescTy' commutes with 'substTy' (lazy in binder shifts).
toSubstTyWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: Ty) -> toDescTy (substTy c s t) :~: substTm4 c r (toDescTy t)
toSubstTyWith c s r eqS (TVar x) = toSubstVarTyWith s r (thick c x) eqS
toSubstTyWith _ _ _ _ TSort = Refl
toSubstTyWith c s r eqS (TTypeHead _ a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstTyWith _ _ _ _ TLevity = Refl
toSubstTyWith _ _ _ _ (TLevVal _) = Refl
toSubstTyWith _ _ _ _ TRuntimeRep = Refl
toSubstTyWith c s r eqS (TRepBoxed a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstTyWith _ _ _ _ (TRepScalar _) = Refl
toSubstTyWith c s r eqS (TRepTuple a0) = case toSubstTysWith c s r eqS a0 of Refl -> Refl
toSubstTyWith c s r eqS (TRepSum a0) = case toSubstTysWith c s r eqS a0 of Refl -> Refl
toSubstTyWith c s r eqS (TStatePrim a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstTyWith c s r eqS (TUnboxedTuple a0 a1) = case toSubstTysWith c s r eqS a0 of Refl -> case toSubstTysWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TUnboxedSum a0 a1) = case toSubstTysWith c s r eqS a0 of Refl -> case toSubstTysWith c s r eqS a1 of Refl -> Refl
toSubstTyWith _ _ _ _ TMatchability = Refl
toSubstTyWith _ _ _ _ TMultiplicity = Refl
toSubstTyWith _ _ _ _ TMultOne = Refl
toSubstTyWith _ _ _ _ TMultMany = Refl
toSubstTyWith c s r eqS (TMultMul a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstTyWith _ _ _ _ TSize = Refl
toSubstTyWith _ _ _ _ TExtSize = Refl
toSubstTyWith _ _ _ _ TSize0 = Refl
toSubstTyWith c s r eqS (TSizeUp a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstTyWith c s r eqS (TSolo a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstTyWith c s r eqS (TSizeMax a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TSizeFin a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstTyWith _ _ _ _ TSizeInfty = Refl
toSubstTyWith c s r eqS (TSizeLt _ a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TSizeLe _ a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TSizeSub a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TDelayed _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> Refl
toSubstTyWith c s r eqS (TSizeArr a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (THidden a0) = case toSubstEWith c s r eqS a0 of Refl -> Refl
toSubstTyWith c s r eqS (TArr _ a0 a1 h1 h2 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS h1 of Refl -> case toSubstTyWith c s r eqS h2 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstTyWith c s r eqS a3 of Refl -> Refl
toSubstTyWith c s r eqS (TAll _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstKWith c s r eqS a1 of Refl -> case toSubstTyWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstTyWith c s r eqS (TExists _ a1 a2) = case toSubstKWith c s r eqS a1 of Refl -> case toSubstTyWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstTyWith c s r eqS (TPi _ _ a1 a2 a3) = case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstTyWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a3 of Refl -> Refl
toSubstTyWith c s r eqS (TCoArr k0 k1 a0 a1 a2) = case toSubstKWith c s r eqS k0 of Refl -> case toSubstKWith c s r eqS k1 of Refl -> case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstTyWith c s r eqS (TCoArrR a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstTyWith _ _ _ _ (TCon _) = Refl
toSubstTyWith c s r eqS (TFam _ a1) = case toSubstTysWith c s r eqS a1 of Refl -> Refl
toSubstTyWith _ _ _ _ (TPrim _) = Refl
toSubstTyWith c s r eqS (TApp a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TCast a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstKCoWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TCApp a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstTyWith c s r eqS (TPro _ _ a2 a3) = case toSubstTysWith c s r eqS a2 of Refl -> case toSubstTysWith c s r eqS a3 of Refl -> Refl
toSubstTyWith c s r eqS (TTm a0) = case toSubstEWith c s r eqS a0 of Refl -> Refl

-- | 'toDescCo' commutes with 'substCo' (lazy in binder shifts).
toSubstCoWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: Co) -> toDescCo (substCo c s t) :~: substTm4 c r (toDescCo t)
toSubstCoWith c s r eqS (CoVar x) = toSubstVarCoWith s r (thick c x) eqS
toSubstCoWith c s r eqS (CoRefl a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSym a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoTrans a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoCon _ a1) = case toSubstCosWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoFamily _ _ a2 a3) = case toSubstTysWith c s r eqS a2 of Refl -> case toSubstTysWith c s r eqS a3 of Refl -> Refl
toSubstCoWith c s r eqS (CoFamilyCong _ a1) = case toSubstCosWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoApp a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoAppE a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoCApp a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> Refl
toSubstCoWith c s r eqS (CoAppL a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoAppR a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoPro _ _ a2 a3) = case toSubstTysWith c s r eqS a2 of Refl -> case toSubstCosWith c s r eqS a3 of Refl -> Refl
toSubstCoWith c s r eqS (CoStep a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoNth _ a1) = case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoCall a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstCosWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoFunExt _ f g p) = case toSubstTyWith c s r eqS f of Refl -> case toSubstTyWith c s r eqS g of Refl -> case toSubstEWith c s r eqS p of Refl -> Refl
toSubstCoWith c s r eqS (CoCase a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> case toSubstCosWith c s r eqS a3 of Refl -> Refl
toSubstCoWith c s r eqS (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> case toSubstCoWith c s r eqS a3 of Refl -> case toSubstCoWith c s r eqS a4 of Refl -> case toSubstCoWith c s r eqS a5 of Refl -> case toSubstCosWith c s r eqS a6 of Refl -> Refl
toSubstCoWith c s r eqS (CoFieldR _ _ a2 a3 a4 a5) = case toSubstTysWith c s r eqS a2 of Refl -> case toSubstRArgsWith c s r eqS a3 of Refl -> case toSubstEsWith c s r eqS a4 of Refl -> case toSubstRCoWith c s r eqS a5 of Refl -> Refl
toSubstCoWith c s r eqS (CoCoArrL a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoCoArrR a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoKindDom a0) = case toSubstKCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoMultMul a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoSelMult a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSelMultR a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeUp a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeUpDom a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeMax a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeFin a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeFinDom a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeLt _ a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeLe _ a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeOrdL a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeOrdR a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeSub a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeSubL a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeSubR a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoDelayed _ a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoDelayedSize a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoDelayedFn a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeArr a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeArrDom a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoSizeArrCod a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoArr _ a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> case toSubstCoWith c s r eqS a3 of Refl -> Refl
toSubstCoWith c s r eqS (CoAll _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstKWith c s r eqS a1 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstCoWith c s r eqS (CoAllD _ a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstKCoWith c s r eqS a1 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstCoWith c s r eqS (CoExists _ a1) = case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoPi _ _ _ a2 a3 a4) = case toSubstTyWith c s r eqS a2 of Refl -> case toSubstTyWith c s r eqS a3 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a4 of Refl -> Refl
toSubstCoWith c s r eqS (CoPiD _ _ _ a2 a3 a4) = case toSubstCoWith c s r eqS a2 of Refl -> case toSubstCoWith c s r eqS a3 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a4 of Refl -> Refl
toSubstCoWith c s r eqS (CoCoArr a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstCoWith c s r eqS (CoPiDom a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoDom a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoCod a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoInst a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoInstR a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoCoInst a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> Refl
toSubstCoWith c s r eqS (CoGRefl a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoGReflFun a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstKCoWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoLam _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstCoWith c s r eqS (CoLamR _ _ _ a2 a3 a4) = case toSubstTyWith c s r eqS a2 of Refl -> case toSubstCoWith c s r eqS a3 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a4 of Refl -> Refl
toSubstCoWith c s r eqS (CoTLam _ a0 a1) = case toSubstKCoWith c s r eqS a0 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoCoLam a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstCoWith c s r eqS (CoFix a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoLet a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> case toSubstCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a3 of Refl -> Refl
toSubstCoWith c s r eqS (CoTypeHead _ a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoTypeHeadRep a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoRepBoxed a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoRepBoxedLev a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoRepTuple a0) = case toSubstCosWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoRepTupleNth _ a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoRepSum a0) = case toSubstCosWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoRepSumNth _ a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoStatePrim a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoStatePrimDom a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoUTuple a0 a1) = case toSubstCosWith c s r eqS a0 of Refl -> case toSubstCosWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoUTupleRepNth _ a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoUTupleElemNth _ a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoUSum a0 a1) = case toSubstCosWith c s r eqS a0 of Refl -> case toSubstCosWith c s r eqS a1 of Refl -> Refl
toSubstCoWith c s r eqS (CoUSumRepNth _ a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoUSumElemNth _ a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstCoWith c s r eqS (CoAbsurd a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> Refl

-- | 'toDescKCo' commutes with 'substKCo' (lazy in binder shifts).
toSubstKCoWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: KCo) -> toDescKCo (substKCo c s t) :~: substTm4 c r (toDescKCo t)
toSubstKCoWith c s r eqS (KCoRefl a0) = case toSubstKWith c s r eqS a0 of Refl -> Refl
toSubstKCoWith c s r eqS (KCoSym a0) = case toSubstKCoWith c s r eqS a0 of Refl -> Refl
toSubstKCoWith c s r eqS (KCoTrans a0 a1) = case toSubstKCoWith c s r eqS a0 of Refl -> case toSubstKCoWith c s r eqS a1 of Refl -> Refl
toSubstKCoWith c s r eqS (KCoTy a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstKCoWith c s r eqS (KCoFunK a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstKCoWith c s r eqS a1 of Refl -> case toSubstKCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstKCoWith c s r eqS (KCoCoFun a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstKCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstKCoWith c s r eqS (KCoAllDom a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstKCoWith c s r eqS (KCoKind a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl

-- | 'toDescRCo' commutes with 'substRCo' (lazy in binder shifts).
toSubstRCoWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: RCo) -> toDescRCo (substRCo c s t) :~: substTm4 c r (toDescRCo t)
toSubstRCoWith c s r eqS (RCoVar x) = toSubstVarRCoWith s r (thick c x) eqS
toSubstRCoWith c s r eqS (RCoRefl a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoReplay a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> case toSubstEWith c s r eqS a3 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoPackPush a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> case toSubstRCoWith c s r eqS a3 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoSym a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoTrans a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstRCoWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoSub a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoNew _ a1) = case toSubstTysWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoArr _ a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstRCoWith c s r eqS a2 of Refl -> case toSubstRCoWith c s r eqS a3 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoAll _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstKWith c s r eqS a1 of Refl -> case toSubstRCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoAllD _ a0 a1 a2) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstKCoWith c s r eqS a1 of Refl -> case toSubstRCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoExists _ a1) = case toSubstRCoWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoPi _ _ _ a2 a3 a4) = case toSubstTyWith c s r eqS a2 of Refl -> case toSubstTyWith c s r eqS a3 of Refl -> case toSubstRCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a4 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoPiD _ _ _ a2 a3 a4) = case toSubstCoWith c s r eqS a2 of Refl -> case toSubstCoWith c s r eqS a3 of Refl -> case toSubstRCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a4 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoCon _ a1) = case toSubstRArgsWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoApp a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoDom a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoSoloField a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoCod a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoInst a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoInstK a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoInstArr a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoFunDom a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoFunInst a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoPiDom a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoInstR a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoCoInst a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoRCoArrL a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoRCoArrR a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoRCoInst a0 a1) = case toSubstRCoWith c s r eqS a0 of Refl -> case toSubstRCoWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoField _ _ a2 a3 a4 a5) = case toSubstTysWith c s r eqS a2 of Refl -> case toSubstRArgsWith c s r eqS a3 of Refl -> case toSubstEsWith c s r eqS a4 of Refl -> case toSubstRCoWith c s r eqS a5 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoSizeArr a0 a1) = case toSubstCoWith c s r eqS a0 of Refl -> case toSubstRCoWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoSizeArrCod a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoUTuple a0 a1) = case toSubstTysWith c s r eqS a0 of Refl -> case toSubstRCosWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoUTupleElem _ a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoUSum a0 a1) = case toSubstTysWith c s r eqS a0 of Refl -> case toSubstRCosWith c s r eqS a1 of Refl -> Refl
toSubstRCoWith c s r eqS (RCoUSumElem _ a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl

-- | 'toDescRArg' commutes with 'substRArg' (lazy in binder shifts).
toSubstRArgWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: RArg) -> toDescRArg (substRArg c s t) :~: substTm4 c r (toDescRArg t)
toSubstRArgWith c s r eqS (RANom a0) = case toSubstCoWith c s r eqS a0 of Refl -> Refl
toSubstRArgWith c s r eqS (RARep a0) = case toSubstRCoWith c s r eqS a0 of Refl -> Refl
toSubstRArgWith c s r eqS (RAPhant a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstRArgWith c s r eqS (RASizeOrd a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstRArgWith c s r eqS (RASizeSub a0) = case toSubstSizeSubWith c s r eqS a0 of Refl -> Refl

-- | 'toDescSubMultCo' commutes with 'substSubMultCo' (lazy in binder shifts).
toSubstSubMultCoWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: SubMultCo) -> toDescSubMultCo (substSubMultCo c s t) :~: substTm4 c r (toDescSubMultCo t)
toSubstSubMultCoWith c s r eqS (SMCoRefl a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSubMultCoWith c s r eqS (SMCoOne _ a0 a1 h1 h2 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS h1 of Refl -> case toSubstTyWith c s r eqS h2 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstTyWith c s r eqS a3 of Refl -> Refl
toSubstSubMultCoWith c s r eqS (SMCoArr _ a0 a1 h1 h2 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS h1 of Refl -> case toSubstTyWith c s r eqS h2 of Refl -> case toSubstSubMultCoWith c s r eqS a2 of Refl -> case toSubstSubMultCoWith c s r eqS a3 of Refl -> Refl
toSubstSubMultCoWith c s r eqS (SMCoAll _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstKWith c s r eqS a1 of Refl -> case toSubstSubMultCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstSubMultCoWith c s r eqS (SMCoPi _ _ a1 a2 a3) = case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstSubMultCoWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a3 of Refl -> Refl
toSubstSubMultCoWith c s r eqS (SMCoTrans a0 a1) = case toSubstSubMultCoWith c s r eqS a0 of Refl -> case toSubstSubMultCoWith c s r eqS a1 of Refl -> Refl

-- | 'toDescSizeOrd' commutes with 'substSizeOrd' (lazy in binder shifts).
toSubstSizeOrdWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: SizeOrdEv) -> toDescSizeOrd (substSizeOrd c s t) :~: substTm4 c r (toDescSizeOrd t)
toSubstSizeOrdWith c s r eqS (SOrdVar x) = toSubstVarSizeOrdWith s r (thick c x) eqS
toSubstSizeOrdWith c s r eqS (SOrdCast a0 a1 a2) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> case toSubstCoWith c s r eqS a2 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdReflLe _ a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdZeroLe a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdUpLt a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdTransLe _ a0 a1) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdTransLt _ a0 a1) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdTransLtLe _ a0 a1) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdTransLeLt _ a0 a1) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdLtToLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdUpMonoLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdUpMonoLt a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdLtUp a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdUpLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdMaxL a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdMaxR a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdMaxLubLe a0 a1) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdMaxLubLt _ a0 a1) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdFinInf a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdLeInf a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdExtZeroLe a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdFinMonoLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdFinUnpackLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdFinLt a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdFinUnpackLt a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdExtLtToLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdExtUpLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdExtLtToUpLe a0) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> Refl
toSubstSizeOrdWith c s r eqS (SOrdExtMaxLubLe a0 a1) = case toSubstSizeOrdWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl

-- | 'toDescSizeSub' commutes with 'substSizeSub' (lazy in binder shifts).
toSubstSizeSubWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: SizeSubEv) -> toDescSizeSub (substSizeSub c s t) :~: substTm4 c r (toDescSizeSub t)
toSubstSizeSubWith c s r eqS (SSubVar x) = toSubstVarSizeSubWith s r (thick c x) eqS
toSubstSizeSubWith c s r eqS (SubCast a0 a1) = case toSubstSizeSubWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstSizeSubWith c s r eqS (SubRefl a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstSizeSubWith c s r eqS (SubTrans a0 a1) = case toSubstSizeSubWith c s r eqS a0 of Refl -> case toSubstSizeSubWith c s r eqS a1 of Refl -> Refl
toSubstSizeSubWith c s r eqS (SubFun _ a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstSizeSubWith c s r eqS a2 of Refl -> case toSubstSizeSubWith c s r eqS a3 of Refl -> Refl
toSubstSizeSubWith c s r eqS (SubDelay _ a0 a1 a2 a3 a4 a5) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstTyWith c s r eqS a3 of Refl -> case toSubstSizeOrdWith c s r eqS a4 of Refl -> case toSubstSizeSubWith (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl4 Zero (shiftRepl4 Zero r)) (toShiftReplWith (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS)) a5 of Refl -> Refl
toSubstSizeSubWith c s r eqS (SubCov _ _ pre post i j ev) = case toSubstTysWith c s r eqS pre of Refl -> case toSubstTysWith c s r eqS post of Refl -> case toSubstTyWith c s r eqS i of Refl -> case toSubstTyWith c s r eqS j of Refl -> case toSubstSizeOrdWith c s r eqS ev of Refl -> Refl
toSubstSizeSubWith c s r eqS (SubContra _ _ pre post i j ev) = case toSubstTysWith c s r eqS pre of Refl -> case toSubstTysWith c s r eqS post of Refl -> case toSubstTyWith c s r eqS i of Refl -> case toSubstTyWith c s r eqS j of Refl -> case toSubstSizeOrdWith c s r eqS ev of Refl -> Refl

toSubstCloseCoSlotWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (sl :: CloseCoSlot) -> toDescCloseCoSlot (substCloseCoSlot c s sl) :~: substTm4 c r (toDescCloseCoSlot sl)
toSubstCloseCoSlotWith _ _ _ _ CCSlotFresh = Refl
toSubstCloseCoSlotWith c s r eqS (CCSlotClose tgt) = case toSubstCloseCoTargetWith c s r eqS tgt of Refl -> Refl

toSubstCloseCoSlotsWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (sls :: List CloseCoSlot) -> toDescCloseCoSlots (substCloseCoSlots c s sls) :~: substTms4 c r (toDescCloseCoSlots sls)
toSubstCloseCoSlotsWith _ _ _ _ [] = Refl
toSubstCloseCoSlotsWith c s r eqS (sl : sls) = case toSubstCloseCoSlotWith c s r eqS sl of Refl -> case toSubstCloseCoSlotsWith c s r eqS sls of Refl -> Refl

toSubstCloseCoPlansWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (ps :: List (List CloseCoSlot)) -> toDescCloseCoPlans (substCloseCoPlans c s ps) :~: substTms4 c r (toDescCloseCoPlans ps)
toSubstCloseCoPlansWith _ _ _ _ [] = Refl
toSubstCloseCoPlansWith c s r eqS (p : ps) = case toSubstCloseCoSlotsWith c s r eqS p of Refl -> case toSubstCloseCoPlansWith c s r eqS ps of Refl -> Refl

toSubstCloseCoTargetWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (tgt :: CloseCoTarget) -> toDescCloseCoTarget (substCloseCoTarget c s tgt) :~: substTm4 c r (toDescCloseCoTarget tgt)
toSubstCloseCoTargetWith c s r eqS (CCTCon _ pre post plans) = case toSubstTysWith c s r eqS pre of Refl -> case toSubstTysWith c s r eqS post of Refl -> case toSubstCloseCoPlansWith c s r eqS plans of Refl -> Refl
toSubstCloseCoTargetWith c s r eqS (CCTDelay mf fn) = case toSubstTyWith c s r eqS mf of Refl -> case toSubstTyWith c s r eqS fn of Refl -> Refl
toSubstCloseCoTargetWith c s r eqS (CCTArr _ mf mp a tgt) = case toSubstTyWith c s r eqS mf of Refl -> case toSubstTyWith c s r eqS mp of Refl -> case toSubstTyWith c s r eqS a of Refl -> case toSubstCloseCoTargetWith c s r eqS tgt of Refl -> Refl

-- | 'toDescE' commutes with 'substE' (lazy in binder shifts).
toSubstEWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (t :: Expr) -> toDescE (substE c s t) :~: substTm4 c r (toDescE t)
toSubstEWith c s r eqS (EVar x) = toSubstVarEWith s r (thick c x) eqS
toSubstEWith _ _ _ _ (EMatch _) = Refl
toSubstEWith _ _ _ _ EMultOne = Refl
toSubstEWith _ _ _ _ EMultMany = Refl
toSubstEWith c s r eqS (EMultMul a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstEWith _ _ _ _ ESize0 = Refl
toSubstEWith c s r eqS (ESizeUp a0) = case toSubstEWith c s r eqS a0 of Refl -> Refl
toSubstEWith c s r eqS (ESolo a0) = case toSubstEWith c s r eqS a0 of Refl -> Refl
toSubstEWith c s r eqS (ESizeMax a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ESizeFin a0) = case toSubstEWith c s r eqS a0 of Refl -> Refl
toSubstEWith _ _ _ _ ESizeInfty = Refl
toSubstEWith c s r eqS (ELam _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstEWith c s r eqS (ELamR _ _ a1 a2 a3) = case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a3 of Refl -> Refl
toSubstEWith c s r eqS (EIntAdd _ a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (EPrimOp1 _ _ a0) = case toSubstEWith c s r eqS a0 of Refl -> Refl
toSubstEWith c s r eqS (EPrimOp2 _ _ a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (EUTuple rs ts es) = case toSubstTysWith c s r eqS rs of Refl -> case toSubstTysWith c s r eqS ts of Refl -> case toSubstEsWith c s r eqS es of Refl -> Refl
toSubstEWith c s r eqS (ECaseUTuple e r0 arm) = case toSubstEWith c s r eqS e of Refl -> case toSubstTyWith c s r eqS r0 of Refl -> case toSubstEWith c s r eqS arm of Refl -> Refl
toSubstEWith c s r eqS (EUSum rs ts _ e) = case toSubstTysWith c s r eqS rs of Refl -> case toSubstTysWith c s r eqS ts of Refl -> case toSubstEWith c s r eqS e of Refl -> Refl
toSubstEWith c s r eqS (ECaseUSum e r0 alts) = case toSubstEWith c s r eqS e of Refl -> case toSubstTyWith c s r eqS r0 of Refl -> case toSubstEsWith c s r eqS alts of Refl -> Refl
toSubstEWith c s r eqS (EApp a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ECaseSolo a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ETLam _ a0 a1) = case toSubstKWith c s r eqS a0 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a1 of Refl -> Refl
toSubstEWith c s r eqS (ETApp a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ECoLam a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstEWith c s r eqS (ECoLamR a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstEWith c s r eqS (EPack a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> Refl
toSubstEWith c s r eqS (EUnpack a0 a1 a2 a3 a4) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> case toSubstTyWith c s r eqS a3 of Refl -> case toSubstEWith (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl4 Zero (shiftRepl4 Zero r)) (toShiftReplWith (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS)) a4 of Refl -> Refl
toSubstEWith c s r eqS (EObservedCase a0 a1 a2 a3 a4) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> case toSubstTyWith c s r eqS a3 of Refl -> case toSubstEsWith (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl4 Zero (shiftRepl4 Zero r)) (toShiftReplWith (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS)) a4 of Refl -> Refl
toSubstEWith c s r eqS (EObservedField a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> Refl
toSubstEWith c s r eqS (EPrivateField a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> Refl
toSubstEWith c s r eqS (EUnpackNested a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstEsWith (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl4 Zero (shiftRepl4 Zero r)) (toShiftReplWith (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS)) a3 of Refl -> Refl
toSubstEWith c s r eqS (EUnpackCase a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstEsWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a3 of Refl -> Refl
toSubstEWith c s r eqS (EUnpackPack a0 a1 a2 a3 a4) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstEWith c s r eqS a3 of Refl -> case toSubstEWith (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl4 Zero (shiftRepl4 Zero r)) (toShiftReplWith (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS)) a4 of Refl -> Refl
toSubstEWith c s r eqS (ECoApp a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ECoAppR a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstRCoWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ECast a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ECastR a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstRCoWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ESubMult a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstSubMultCoWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ESizeOrdLam a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a1 of Refl -> Refl
toSubstEWith c s r eqS (ESizeSubLam a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a2 of Refl -> Refl
toSubstEWith c s r eqS (ESizeOrdApp a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ESizeSubApp a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstSizeSubWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (EDelay _ a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> Refl
toSubstEWith c s r eqS (EForce a0 a1 a2) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstSizeOrdWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> Refl
toSubstEWith c s r eqS (ECoerceSize a0 a1) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstSizeSubWith c s r eqS a1 of Refl -> Refl
toSubstEWith c s r eqS (ECloseCo tgt body) = case toSubstCloseCoTargetWith c s r eqS tgt of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) body of Refl -> Refl
toSubstEWith c s r eqS (ECon _ _ a2 _ a4 a5 a6) = case toSubstTysWith c s r eqS a2 of Refl -> case toSubstTysWith c s r eqS a4 of Refl -> case toSubstRArgsWith c s r eqS a5 of Refl -> case toSubstEsWith c s r eqS a6 of Refl -> Refl
toSubstEWith c s r eqS (ECaseLit a0 a1 _ a3 a4) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEsWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a3 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a4 of Refl -> Refl
toSubstEWith c s r eqS (ECase a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith c s r eqS a1 of Refl -> case toSubstTyWith c s r eqS a2 of Refl -> case toSubstEsWith c s r eqS a3 of Refl -> Refl
toSubstEWith c s r eqS (ECaseMatch a0 a1 a2 a3) = case toSubstEWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> case toSubstEWith c s r eqS a3 of Refl -> Refl
toSubstEWith c s r eqS (ECaseR a0 a1 a2 a3 a4 a5) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> case toSubstCoWith c s r eqS a3 of Refl -> case toSubstTyWith c s r eqS a4 of Refl -> case toSubstEsWith c s r eqS a5 of Refl -> Refl
toSubstEWith c s r eqS (ELet a0 a1 a2 a3) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstTyWith c s r eqS a1 of Refl -> case toSubstEWith c s r eqS a2 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a3 of Refl -> Refl
toSubstEWith c s r eqS (EFix a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstEWith (Succ c) (shiftRepl Zero s) (shiftRepl4 Zero r) (toShiftReplWith s r eqS) a1 of Refl -> Refl
toSubstEWith _ _ _ _ (ELit _) = Refl
toSubstEWith c s r eqS (ETy a0) = case toSubstTyWith c s r eqS a0 of Refl -> Refl
toSubstEWith c s r eqS (EAbsurd a0 a1) = case toSubstTyWith c s r eqS a0 of Refl -> case toSubstCoWith c s r eqS a1 of Refl -> Refl

toSubstTysWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (ts :: List Ty) -> toDescTys (substTys c s ts) :~: substTms4 c r (toDescTys ts)
toSubstTysWith _ _ _ _ [] = Refl
toSubstTysWith c s r eqS (x : xs) = case toSubstTyWith c s r eqS x of Refl -> case toSubstTysWith c s r eqS xs of Refl -> Refl

toSubstCosWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (ts :: List Co) -> toDescCos (substCos c s ts) :~: substTms4 c r (toDescCos ts)
toSubstCosWith _ _ _ _ [] = Refl
toSubstCosWith c s r eqS (x : xs) = case toSubstCoWith c s r eqS x of Refl -> case toSubstCosWith c s r eqS xs of Refl -> Refl

toSubstRCosWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (ts :: List RCo) -> toDescRCos (substRCos c s ts) :~: substTms4 c r (toDescRCos ts)
toSubstRCosWith _ _ _ _ [] = Refl
toSubstRCosWith c s r eqS (x : xs) = case toSubstRCoWith c s r eqS x of Refl -> case toSubstRCosWith c s r eqS xs of Refl -> Refl

toSubstRArgsWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (ts :: List RArg) -> toDescRArgs (substRArgs c s ts) :~: substTms4 c r (toDescRArgs ts)
toSubstRArgsWith _ _ _ _ [] = Refl
toSubstRArgsWith c s r eqS (x : xs) = case toSubstRArgWith c s r eqS x of Refl -> case toSubstRArgsWith c s r eqS xs of Refl -> Refl

toSubstEsWith :: foreach (c :: Nat) (s :: Repl) (r :: Repl4 SynTag) -> toDescRepl s :~: r -> foreach (ts :: List Expr) -> toDescEs (substEs c s ts) :~: substTms4 c r (toDescEs ts)
toSubstEsWith _ _ _ _ [] = Refl
toSubstEsWith c s r eqS (x : xs) = case toSubstEWith c s r eqS x of Refl -> case toSubstEsWith c s r eqS xs of Refl -> Refl

-- | 'toDescK' commutes with 'substKind'.
toSubstK :: foreach (c :: Nat) (s :: Repl) (t :: Kind) -> toDescK (substKind c s t) :~: substTm4 c (toDescRepl s) (toDescK t)
toSubstK c s t = toSubstKWith c s (toDescRepl s) Refl t

-- | 'toDescTy' commutes with 'substTy'.
toSubstTy :: foreach (c :: Nat) (s :: Repl) (t :: Ty) -> toDescTy (substTy c s t) :~: substTm4 c (toDescRepl s) (toDescTy t)
toSubstTy c s t = toSubstTyWith c s (toDescRepl s) Refl t

-- | 'toDescCo' commutes with 'substCo'.
toSubstCo :: foreach (c :: Nat) (s :: Repl) (t :: Co) -> toDescCo (substCo c s t) :~: substTm4 c (toDescRepl s) (toDescCo t)
toSubstCo c s t = toSubstCoWith c s (toDescRepl s) Refl t

-- | 'toDescKCo' commutes with 'substKCo'.
toSubstKCo :: foreach (c :: Nat) (s :: Repl) (t :: KCo) -> toDescKCo (substKCo c s t) :~: substTm4 c (toDescRepl s) (toDescKCo t)
toSubstKCo c s t = toSubstKCoWith c s (toDescRepl s) Refl t

-- | 'toDescRCo' commutes with 'substRCo'.
toSubstRCo :: foreach (c :: Nat) (s :: Repl) (t :: RCo) -> toDescRCo (substRCo c s t) :~: substTm4 c (toDescRepl s) (toDescRCo t)
toSubstRCo c s t = toSubstRCoWith c s (toDescRepl s) Refl t

-- | 'toDescRArg' commutes with 'substRArg'.
toSubstRArg :: foreach (c :: Nat) (s :: Repl) (t :: RArg) -> toDescRArg (substRArg c s t) :~: substTm4 c (toDescRepl s) (toDescRArg t)
toSubstRArg c s t = toSubstRArgWith c s (toDescRepl s) Refl t

-- | 'toDescSubMultCo' commutes with 'substSubMultCo'.
toSubstSubMultCo :: foreach (c :: Nat) (s :: Repl) (t :: SubMultCo) -> toDescSubMultCo (substSubMultCo c s t) :~: substTm4 c (toDescRepl s) (toDescSubMultCo t)
toSubstSubMultCo c s t = toSubstSubMultCoWith c s (toDescRepl s) Refl t

-- | 'toDescSizeOrd' commutes with 'substSizeOrd'.
toSubstSizeOrd :: foreach (c :: Nat) (s :: Repl) (t :: SizeOrdEv) -> toDescSizeOrd (substSizeOrd c s t) :~: substTm4 c (toDescRepl s) (toDescSizeOrd t)
toSubstSizeOrd c s t = toSubstSizeOrdWith c s (toDescRepl s) Refl t

-- | 'toDescSizeSub' commutes with 'substSizeSub'.
toSubstSizeSub :: foreach (c :: Nat) (s :: Repl) (t :: SizeSubEv) -> toDescSizeSub (substSizeSub c s t) :~: substTm4 c (toDescRepl s) (toDescSizeSub t)
toSubstSizeSub c s t = toSubstSizeSubWith c s (toDescRepl s) Refl t

-- | 'toDescCloseCoTarget' commutes with 'substCloseCoTarget'.
toSubstCloseCoTarget :: foreach (c :: Nat) (s :: Repl) (tgt :: CloseCoTarget) -> toDescCloseCoTarget (substCloseCoTarget c s tgt) :~: substTm4 c (toDescRepl s) (toDescCloseCoTarget tgt)
toSubstCloseCoTarget c s tgt = toSubstCloseCoTargetWith c s (toDescRepl s) Refl tgt

-- | 'toDescE' commutes with 'substE'.
toSubstE :: foreach (c :: Nat) (s :: Repl) (t :: Expr) -> toDescE (substE c s t) :~: substTm4 c (toDescRepl s) (toDescE t)
toSubstE c s t = toSubstEWith c s (toDescRepl s) Refl t

toSubstTys :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> toDescTys (substTys c s ts) :~: substTms4 c (toDescRepl s) (toDescTys ts)
toSubstTys c s ts = toSubstTysWith c s (toDescRepl s) Refl ts

toSubstCos :: foreach (c :: Nat) (s :: Repl) (ts :: List Co) -> toDescCos (substCos c s ts) :~: substTms4 c (toDescRepl s) (toDescCos ts)
toSubstCos c s ts = toSubstCosWith c s (toDescRepl s) Refl ts

toSubstRCos :: foreach (c :: Nat) (s :: Repl) (ts :: List RCo) -> toDescRCos (substRCos c s ts) :~: substTms4 c (toDescRepl s) (toDescRCos ts)
toSubstRCos c s ts = toSubstRCosWith c s (toDescRepl s) Refl ts

toSubstRArgs :: foreach (c :: Nat) (s :: Repl) (ts :: List RArg) -> toDescRArgs (substRArgs c s ts) :~: substTms4 c (toDescRepl s) (toDescRArgs ts)
toSubstRArgs c s ts = toSubstRArgsWith c s (toDescRepl s) Refl ts

toSubstEs :: foreach (c :: Nat) (s :: Repl) (ts :: List Expr) -> toDescEs (substEs c s ts) :~: substTms4 c (toDescRepl s) (toDescEs ts)
toSubstEs c s ts = toSubstEsWith c s (toDescRepl s) Refl ts

-- | 'toDescRepl' commutes with 'substRepl'.
toSubstRepl :: foreach (c :: Nat) (s :: Repl) (r :: Repl) -> toDescRepl (substRepl c s r) :~: substRepl4 c (toDescRepl s) (toDescRepl r)
toSubstRepl c s (Repl t (RANom k) e) = case toSubstTy c s t of
    Refl -> case toSubstCo c s k of
        Refl -> case toSubstE c s e of Refl -> Refl
toSubstRepl c s (Repl t (RARep r) e) = case toSubstTy c s t of
    Refl -> case toSubstRCo c s r of
        Refl -> case toSubstE c s e of Refl -> Refl
toSubstRepl c s (Repl t (RAPhant _ _) e) = case toSubstTy c s t of
    Refl -> case toSubstE c s e of Refl -> Refl
toSubstRepl c s (Repl t (RASizeOrd ev) e) = case toSubstTy c s t of
    Refl -> case toSubstSizeOrd c s ev of
        Refl -> case toSubstE c s e of Refl -> Refl
toSubstRepl c s (Repl t (RASizeSub ev) e) = case toSubstTy c s t of
    Refl -> case toSubstSizeSub c s ev of
        Refl -> case toSubstE c s e of Refl -> Refl

fromSubstFreshK :: forall (c :: Nat) (s :: Repl). foreach (t :: Kind) -> FreshTm4 c (toDescK t) -> fromDescK (substTm4 c DummyRepl4 (toDescK t)) :~: substKind c s t
fromSubstFreshK (KTy KClassSort a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshK (KTy (KClassVal h0) a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s h0 p0 of Refl -> case fromSubstFreshTy @c @s a0 p1 of Refl -> Refl
fromSubstFreshK (KFun a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshK @c @s a1 p1 of Refl -> case fromSubstFreshK @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshK (KCoFun a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshK @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl

fromSubstFreshTy :: forall (c :: Nat) (s :: Repl). foreach (t :: Ty) -> FreshTm4 c (toDescTy t) -> fromDescTy (substTm4 c DummyRepl4 (toDescTy t)) :~: substTy c s t
fromSubstFreshTy (TVar _) (FrVar4 n) = case neqThick4 n of Thicked4 Refl -> Refl
fromSubstFreshTy TSort (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TTypeHead _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy TLevity (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TLevVal _) (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy TRuntimeRep (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TRepBoxed a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy (TRepScalar _) (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TRepTuple a0) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsNil4))) = case fromSubstFreshTys @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy (TRepSum a0) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsNil4))) = case fromSubstFreshTys @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy (TStatePrim a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy (TUnboxedTuple a0 a1) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsNil4)))) = case fromSubstFreshTys @c @s a0 p0 of Refl -> case fromSubstFreshTys @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TUnboxedSum a0 a1) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsNil4)))) = case fromSubstFreshTys @c @s a0 p0 of Refl -> case fromSubstFreshTys @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy TMatchability (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy TMultiplicity (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy TMultOne (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy TMultMany (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TMultMul a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy TSize (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy TExtSize (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy TSize0 (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TSizeUp a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy (TSolo a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy (TSizeMax a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TSizeFin a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy TSizeInfty (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TSizeLt _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TSizeLe _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TSizeSub a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TDelayed _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> Refl
fromSubstFreshTy (TSizeArr a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (THidden a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshE @c @s a0 p0 of Refl -> Refl
fromSubstFreshTy (TArr _ a0 a1 h1 h2 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 ph1) (FrArgsCons4 (FrOne4 ph2) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s h1 ph1 of Refl -> case fromSubstFreshTy @c @s h2 ph2 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshTy @c @s a3 p3 of Refl -> Refl
fromSubstFreshTy (TAll _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshK @c @s a1 p1 of Refl -> case fromSubstFreshTy @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshTy (TExists _ a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4)))) = case fromSubstFreshK @c @s a1 p1 of Refl -> case fromSubstFreshTy @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshTy (TPi _ _ a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrOne4 p3)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshTy @(Succ c) @(shiftRepl Zero s) a3 p3 of Refl -> Refl
fromSubstFreshTy (TCoArr k0 k1 a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 pk0) (FrArgsCons4 (FrOne4 pk1) (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))))) = case fromSubstFreshK @c @s k0 pk0 of Refl -> case fromSubstFreshK @c @s k1 pk1 of Refl -> case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshTy (TCoArrR a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshTy (TCon _) (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TFam _ a1) (FrCon4 (FrArgsCons4 (FrMany4 p1) (FrArgsNil4))) = case fromSubstFreshTys @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TPrim _) (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshTy (TApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TCast a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshKCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TCApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshTy (TPro _ _ a2 a3) (FrCon4 (FrArgsCons4 (FrMany4 p2) (FrArgsCons4 (FrMany4 p3) (FrArgsNil4)))) = case fromSubstFreshTys @c @s a2 p2 of Refl -> case fromSubstFreshTys @c @s a3 p3 of Refl -> Refl
fromSubstFreshTy (TTm a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshE @c @s a0 p0 of Refl -> Refl

fromSubstFreshCo :: forall (c :: Nat) (s :: Repl). foreach (t :: Co) -> FreshTm4 c (toDescCo t) -> fromDescCo (substTm4 c DummyRepl4 (toDescCo t)) :~: substCo c s t
fromSubstFreshCo (CoVar _) (FrVar4 n) = case neqThick4 n of Thicked4 Refl -> Refl
fromSubstFreshCo (CoRefl a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSym a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoTrans a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoCon _ a1) (FrCon4 (FrArgsCons4 (FrMany4 p1) (FrArgsNil4))) = case fromSubstFreshCos @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoFamily _ _ a2 a3) (FrCon4 (FrArgsCons4 (FrMany4 p2) (FrArgsCons4 (FrMany4 p3) (FrArgsNil4)))) = case fromSubstFreshTys @c @s a2 p2 of Refl -> case fromSubstFreshTys @c @s a3 p3 of Refl -> Refl
fromSubstFreshCo (CoFamilyCong _ a1) (FrCon4 (FrArgsCons4 (FrMany4 p1) (FrArgsNil4))) = case fromSubstFreshCos @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoAppE a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoCApp a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> Refl
fromSubstFreshCo (CoAppL a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoAppR a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoPro _ _ a2 a3) (FrCon4 (FrArgsCons4 (FrMany4 p2) (FrArgsCons4 (FrMany4 p3) (FrArgsNil4)))) = case fromSubstFreshTys @c @s a2 p2 of Refl -> case fromSubstFreshCos @c @s a3 p3 of Refl -> Refl
fromSubstFreshCo (CoStep a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoNth _ a1) (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsNil4))) = case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoCall a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshCos @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoFunExt _ f g p) (FrCon4 (FrArgsCons4 (FrOne4 df) (FrArgsCons4 (FrOne4 dg) (FrArgsCons4 (FrOne4 dp) FrArgsNil4)))) = case fromSubstFreshTy @c @s f df of Refl -> case fromSubstFreshTy @c @s g dg of Refl -> case fromSubstFreshE @c @s p dp of Refl -> Refl
fromSubstFreshCo (CoCase a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrMany4 p3) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> case fromSubstFreshCos @c @s a3 p3 of Refl -> Refl
fromSubstFreshCo (CoCaseR a0 a1 a2 a3 a4 a5 a6) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrOne4 p4) (FrArgsCons4 (FrOne4 p5) (FrArgsCons4 (FrMany4 p6) (FrArgsNil4))))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> case fromSubstFreshCo @c @s a3 p3 of Refl -> case fromSubstFreshCo @c @s a4 p4 of Refl -> case fromSubstFreshCo @c @s a5 p5 of Refl -> case fromSubstFreshCos @c @s a6 p6 of Refl -> Refl
fromSubstFreshCo (CoFieldR _ _ a2 a3 a4 a5) (FrCon4 (FrArgsCons4 (FrMany4 p2) (FrArgsCons4 (FrMany4 p3) (FrArgsCons4 (FrMany4 p4) (FrArgsCons4 (FrOne4 p5) (FrArgsNil4)))))) = case fromSubstFreshTys @c @s a2 p2 of Refl -> case fromSubstFreshRArgs @c @s a3 p3 of Refl -> case fromSubstFreshEs @c @s a4 p4 of Refl -> case fromSubstFreshRCo @c @s a5 p5 of Refl -> Refl
fromSubstFreshCo (CoCoArrL a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoCoArrR a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoKindDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshKCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoMultMul a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoSelMult a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSelMultR a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeUp a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeUpDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeMax a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoSizeFin a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeFinDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeLt _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoSizeLe _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoSizeOrdL a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeOrdR a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeSub a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoSizeSubL a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeSubR a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoDelayed _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoDelayedSize a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoDelayedFn a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeArr a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoSizeArrDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoSizeArrCod a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoArr _ a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> case fromSubstFreshCo @c @s a3 p3 of Refl -> Refl
fromSubstFreshCo (CoAll _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshK @c @s a1 p1 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshCo (CoAllD _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshKCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshCo (CoExists _ a1) (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsNil4))) = case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoPi _ _ _ a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrOne4 p4)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshTy @c @s a3 p3 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a4 p4 of Refl -> Refl
fromSubstFreshCo (CoPiD _ _ _ a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrOne4 p4)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a2 p2 of Refl -> case fromSubstFreshCo @c @s a3 p3 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a4 p4 of Refl -> Refl
fromSubstFreshCo (CoCoArr a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshCo (CoPiDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoCod a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoInst a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoInstR a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoCoInst a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> Refl
fromSubstFreshCo (CoGRefl a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoGReflFun a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshKCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoLam _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshCo (CoLamR _ _ _ a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrOne4 p4)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshCo @c @s a3 p3 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a4 p4 of Refl -> Refl
fromSubstFreshCo (CoTLam _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) (FrArgsNil4)))) = case fromSubstFreshKCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a1 p1 of Refl -> Refl
fromSubstFreshCo (CoCoLam a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshCo (CoFix a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a1 p1 of Refl -> Refl
fromSubstFreshCo (CoLet a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrOne4 p3)) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> case fromSubstFreshCo @(Succ c) @(shiftRepl Zero s) a3 p3 of Refl -> Refl
fromSubstFreshCo (CoTypeHead _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoTypeHeadRep a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoRepBoxed a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoRepBoxedLev a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoRepTuple a0) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsNil4))) = case fromSubstFreshCos @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoRepTupleNth _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoRepSum a0) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsNil4))) = case fromSubstFreshCos @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoRepSumNth _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoStatePrim a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoStatePrimDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoUTuple a0 a1) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsNil4)))) = case fromSubstFreshCos @c @s a0 p0 of Refl -> case fromSubstFreshCos @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoUTupleRepNth _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoUTupleElemNth _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoUSum a0 a1) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsNil4)))) = case fromSubstFreshCos @c @s a0 p0 of Refl -> case fromSubstFreshCos @c @s a1 p1 of Refl -> Refl
fromSubstFreshCo (CoUSumRepNth _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoUSumElemNth _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshCo (CoAbsurd a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> Refl

fromSubstFreshKCo :: forall (c :: Nat) (s :: Repl). foreach (t :: KCo) -> FreshTm4 c (toDescKCo t) -> fromDescKCo (substTm4 c DummyRepl4 (toDescKCo t)) :~: substKCo c s t
fromSubstFreshKCo (KCoRefl a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshK @c @s a0 p0 of Refl -> Refl
fromSubstFreshKCo (KCoSym a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshKCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshKCo (KCoTrans a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshKCo @c @s a0 p0 of Refl -> case fromSubstFreshKCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshKCo (KCoTy a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshKCo (KCoFunK a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshKCo @c @s a1 p1 of Refl -> case fromSubstFreshKCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshKCo (KCoCoFun a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshKCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshKCo (KCoAllDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshKCo (KCoKind a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl

fromSubstFreshRCo :: forall (c :: Nat) (s :: Repl). foreach (t :: RCo) -> FreshTm4 c (toDescRCo t) -> fromDescRCo (substTm4 c DummyRepl4 (toDescRCo t)) :~: substRCo c s t
fromSubstFreshRCo (RCoVar _) (FrVar4 n) = case neqThick4 n of Thicked4 Refl -> Refl
fromSubstFreshRCo (RCoRefl a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoReplay a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> case fromSubstFreshE @c @s a3 p3 of Refl -> Refl
fromSubstFreshRCo (RCoPackPush a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> case fromSubstFreshRCo @c @s a3 p3 of Refl -> Refl
fromSubstFreshRCo (RCoSym a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoTrans a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshRCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoSub a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoNew _ a1) (FrCon4 (FrArgsCons4 (FrMany4 p1) (FrArgsNil4))) = case fromSubstFreshTys @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoArr _ a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshRCo @c @s a2 p2 of Refl -> case fromSubstFreshRCo @c @s a3 p3 of Refl -> Refl
fromSubstFreshRCo (RCoAll _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshK @c @s a1 p1 of Refl -> case fromSubstFreshRCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshRCo (RCoAllD _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshKCo @c @s a1 p1 of Refl -> case fromSubstFreshRCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshRCo (RCoExists _ a1) (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoPi _ _ _ a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrOne4 p4)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshTy @c @s a3 p3 of Refl -> case fromSubstFreshRCo @(Succ c) @(shiftRepl Zero s) a4 p4 of Refl -> Refl
fromSubstFreshRCo (RCoPiD _ _ _ a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrOne4 p4)) (FrArgsNil4))))) = case fromSubstFreshCo @c @s a2 p2 of Refl -> case fromSubstFreshCo @c @s a3 p3 of Refl -> case fromSubstFreshRCo @(Succ c) @(shiftRepl Zero s) a4 p4 of Refl -> Refl
fromSubstFreshRCo (RCoCon _ a1) (FrCon4 (FrArgsCons4 (FrMany4 p1) (FrArgsNil4))) = case fromSubstFreshRArgs @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoSoloField a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoCod a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoInst a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoInstK a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoInstArr a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoFunDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoFunInst a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoPiDom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoInstR a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoCoInst a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoRCoArrL a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoRCoArrR a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoRCoInst a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> case fromSubstFreshRCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoField _ _ a2 a3 a4 a5) (FrCon4 (FrArgsCons4 (FrMany4 p2) (FrArgsCons4 (FrMany4 p3) (FrArgsCons4 (FrMany4 p4) (FrArgsCons4 (FrOne4 p5) (FrArgsNil4)))))) = case fromSubstFreshTys @c @s a2 p2 of Refl -> case fromSubstFreshRArgs @c @s a3 p3 of Refl -> case fromSubstFreshEs @c @s a4 p4 of Refl -> case fromSubstFreshRCo @c @s a5 p5 of Refl -> Refl
fromSubstFreshRCo (RCoSizeArr a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> case fromSubstFreshRCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoSizeArrCod a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoUTuple a0 a1) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsNil4)))) = case fromSubstFreshTys @c @s a0 p0 of Refl -> case fromSubstFreshRCos @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoUTupleElem _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRCo (RCoUSum a0 a1) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsNil4)))) = case fromSubstFreshTys @c @s a0 p0 of Refl -> case fromSubstFreshRCos @c @s a1 p1 of Refl -> Refl
fromSubstFreshRCo (RCoUSumElem _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl

fromSubstFreshRArg :: forall (c :: Nat) (s :: Repl). foreach (t :: RArg) -> FreshTm4 c (toDescRArg t) -> fromDescRArg (substTm4 c DummyRepl4 (toDescRArg t)) :~: substRArg c s t
fromSubstFreshRArg (RANom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRArg (RARep a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshRCo @c @s a0 p0 of Refl -> Refl
fromSubstFreshRArg (RAPhant a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshRArg (RASizeOrd a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshRArg (RASizeSub a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeSub @c @s a0 p0 of Refl -> Refl

fromSubstFreshSubMultCo :: forall (c :: Nat) (s :: Repl). foreach (t :: SubMultCo) -> FreshTm4 c (toDescSubMultCo t) -> fromDescSubMultCo (substTm4 c DummyRepl4 (toDescSubMultCo t)) :~: substSubMultCo c s t
fromSubstFreshSubMultCo (SMCoRefl a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSubMultCo (SMCoOne _ a0 a1 h1 h2 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 ph1) (FrArgsCons4 (FrOne4 ph2) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s h1 ph1 of Refl -> case fromSubstFreshTy @c @s h2 ph2 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshTy @c @s a3 p3 of Refl -> Refl
fromSubstFreshSubMultCo (SMCoArr _ a0 a1 h1 h2 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 ph1) (FrArgsCons4 (FrOne4 ph2) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s h1 ph1 of Refl -> case fromSubstFreshTy @c @s h2 ph2 of Refl -> case fromSubstFreshSubMultCo @c @s a2 p2 of Refl -> case fromSubstFreshSubMultCo @c @s a3 p3 of Refl -> Refl
fromSubstFreshSubMultCo (SMCoAll _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshK @c @s a1 p1 of Refl -> case fromSubstFreshSubMultCo @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshSubMultCo (SMCoPi _ _ a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrOne4 p3)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshSubMultCo @(Succ c) @(shiftRepl Zero s) a3 p3 of Refl -> Refl
fromSubstFreshSubMultCo (SMCoTrans a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSubMultCo @c @s a0 p0 of Refl -> case fromSubstFreshSubMultCo @c @s a1 p1 of Refl -> Refl

fromSubstFreshSizeOrd :: forall (c :: Nat) (s :: Repl). foreach (t :: SizeOrdEv) -> FreshTm4 c (toDescSizeOrd t) -> fromDescSizeOrd (substTm4 c DummyRepl4 (toDescSizeOrd t)) :~: substSizeOrd c s t
fromSubstFreshSizeOrd (SOrdVar _) (FrVar4 n) = case neqThick4 n of Thicked4 Refl -> Refl
fromSubstFreshSizeOrd (SOrdCast a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> case fromSubstFreshCo @c @s a2 p2 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdReflLe _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdZeroLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdUpLt a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdTransLe _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdTransLt _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdTransLtLe _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdTransLeLt _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdLtToLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdUpMonoLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdUpMonoLt a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdLtUp a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdUpLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdMaxL a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdMaxR a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdMaxLubLe a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdMaxLubLt _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdFinInf a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdLeInf a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdExtZeroLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdFinMonoLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdFinUnpackLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdFinLt a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdFinUnpackLt a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdExtLtToLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdExtUpLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdExtLtToUpLe a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeOrd (SOrdExtMaxLubLe a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeOrd @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl

fromSubstFreshSizeSub :: forall (c :: Nat) (s :: Repl). foreach (t :: SizeSubEv) -> FreshTm4 c (toDescSizeSub t) -> fromDescSizeSub (substTm4 c DummyRepl4 (toDescSizeSub t)) :~: substSizeSub c s t
fromSubstFreshSizeSub (SSubVar _) (FrVar4 n) = case neqThick4 n of Thicked4 Refl -> Refl
fromSubstFreshSizeSub (SubCast a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeSub @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeSub (SubRefl a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshSizeSub (SubTrans a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshSizeSub @c @s a0 p0 of Refl -> case fromSubstFreshSizeSub @c @s a1 p1 of Refl -> Refl
fromSubstFreshSizeSub (SubFun _ a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshSizeSub @c @s a2 p2 of Refl -> case fromSubstFreshSizeSub @c @s a3 p3 of Refl -> Refl
fromSubstFreshSizeSub (SubDelay _ a0 a1 a2 a3 a4 a5) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrOne4 p4) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrOne4 p5))) (FrArgsNil4)))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshTy @c @s a3 p3 of Refl -> case fromSubstFreshSizeOrd @c @s a4 p4 of Refl -> case fromSubstFreshSizeSub @(Succ (Succ c)) @(shiftRepl Zero (shiftRepl Zero s)) a5 p5 of Refl -> Refl
fromSubstFreshSizeSub (SubCov _ _ pre post i j ev) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrOne4 p4) FrArgsNil4)))))) = case fromSubstFreshTys @c @s pre p0 of Refl -> case fromSubstFreshTys @c @s post p1 of Refl -> case fromSubstFreshTy @c @s i p2 of Refl -> case fromSubstFreshTy @c @s j p3 of Refl -> case fromSubstFreshSizeOrd @c @s ev p4 of Refl -> Refl
fromSubstFreshSizeSub (SubContra _ _ pre post i j ev) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrOne4 p4) FrArgsNil4)))))) = case fromSubstFreshTys @c @s pre p0 of Refl -> case fromSubstFreshTys @c @s post p1 of Refl -> case fromSubstFreshTy @c @s i p2 of Refl -> case fromSubstFreshTy @c @s j p3 of Refl -> case fromSubstFreshSizeOrd @c @s ev p4 of Refl -> Refl

fromSubstFreshCloseCoSlot :: forall (c :: Nat) (s :: Repl). foreach (sl :: CloseCoSlot) -> FreshTm4 c (toDescCloseCoSlot sl) -> fromDescCloseCoSlot (substTm4 c DummyRepl4 (toDescCloseCoSlot sl)) :~: substCloseCoSlot c s sl
fromSubstFreshCloseCoSlot CCSlotFresh (FrCon4 FrArgsNil4) = Refl
fromSubstFreshCloseCoSlot (CCSlotClose tgt) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4)) = case fromSubstFreshCloseCoTarget @c @s tgt p0 of Refl -> Refl

fromSubstFreshCloseCoSlots :: forall (c :: Nat) (s :: Repl). foreach (sls :: List CloseCoSlot) -> FreshTms4 c (toDescCloseCoSlots sls) -> fromDescCloseCoSlots (substTms4 c DummyRepl4 (toDescCloseCoSlots sls)) :~: substCloseCoSlots c s sls
fromSubstFreshCloseCoSlots [] FrTmsNil4 = Refl
fromSubstFreshCloseCoSlots (sl : sls) (FrTmsCons4 p q) = case fromSubstFreshCloseCoSlot @c @s sl p of Refl -> case fromSubstFreshCloseCoSlots @c @s sls q of Refl -> Refl

fromSubstFreshCloseCoPlans :: forall (c :: Nat) (s :: Repl). foreach (ps :: List (List CloseCoSlot)) -> FreshTms4 c (toDescCloseCoPlans ps) -> fromDescCloseCoPlans (substTms4 c DummyRepl4 (toDescCloseCoPlans ps)) :~: substCloseCoPlans c s ps
fromSubstFreshCloseCoPlans [] FrTmsNil4 = Refl
fromSubstFreshCloseCoPlans (p : ps) (FrTmsCons4 (FrCon4 (FrArgsCons4 (FrMany4 p0) FrArgsNil4)) q) = case fromSubstFreshCloseCoSlots @c @s p p0 of Refl -> case fromSubstFreshCloseCoPlans @c @s ps q of Refl -> Refl

fromSubstFreshCloseCoTarget :: forall (c :: Nat) (s :: Repl). foreach (tgt :: CloseCoTarget) -> FreshTm4 c (toDescCloseCoTarget tgt) -> fromDescCloseCoTarget (substTm4 c DummyRepl4 (toDescCloseCoTarget tgt)) :~: substCloseCoTarget c s tgt
fromSubstFreshCloseCoTarget (CCTCon _ pre post plans) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsCons4 (FrMany4 p2) FrArgsNil4)))) = case fromSubstFreshTys @c @s pre p0 of Refl -> case fromSubstFreshTys @c @s post p1 of Refl -> case fromSubstFreshCloseCoPlans @c @s plans p2 of Refl -> Refl
fromSubstFreshCloseCoTarget (CCTDelay mf fn) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) = case fromSubstFreshTy @c @s mf p0 of Refl -> case fromSubstFreshTy @c @s fn p1 of Refl -> Refl
fromSubstFreshCloseCoTarget (CCTArr _ mf mp a tgt) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) FrArgsNil4))))) = case fromSubstFreshTy @c @s mf p0 of Refl -> case fromSubstFreshTy @c @s mp p1 of Refl -> case fromSubstFreshTy @c @s a p2 of Refl -> case fromSubstFreshCloseCoTarget @c @s tgt p3 of Refl -> Refl

fromSubstFreshE :: forall (c :: Nat) (s :: Repl). foreach (t :: Expr) -> FreshTm4 c (toDescE t) -> fromDescE (substTm4 c DummyRepl4 (toDescE t)) :~: substE c s t
fromSubstFreshE (EVar _) (FrVar4 n) = case neqThick4 n of Thicked4 Refl -> Refl
fromSubstFreshE (EMatch _) (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshE EMultOne (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshE EMultMany (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshE (EMultMul a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshE ESize0 (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshE (ESizeUp a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshE @c @s a0 p0 of Refl -> Refl
fromSubstFreshE (ESolo a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshE @c @s a0 p0 of Refl -> Refl
fromSubstFreshE (ESizeMax a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ESizeFin a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshE @c @s a0 p0 of Refl -> Refl
fromSubstFreshE ESizeInfty (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshE (ELam _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshE (ELamR _ _ a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrOne4 p3)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a3 p3 of Refl -> Refl
fromSubstFreshE (EIntAdd _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (EPrimOp1 _ _ a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshE @c @s a0 p0 of Refl -> Refl
fromSubstFreshE (EPrimOp2 _ _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (EUTuple rs ts es) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsCons4 (FrMany4 p2) (FrArgsNil4))))) = case fromSubstFreshTys @c @s rs p0 of Refl -> case fromSubstFreshTys @c @s ts p1 of Refl -> case fromSubstFreshEs @c @s es p2 of Refl -> Refl
fromSubstFreshE (ECaseUTuple e r arm) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshE @c @s e p0 of Refl -> case fromSubstFreshTy @c @s r p1 of Refl -> case fromSubstFreshE @c @s arm p2 of Refl -> Refl
fromSubstFreshE (EUSum rs ts _ e) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshTys @c @s rs p0 of Refl -> case fromSubstFreshTys @c @s ts p1 of Refl -> case fromSubstFreshE @c @s e p2 of Refl -> Refl
fromSubstFreshE (ECaseUSum e r alts) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrMany4 p2) (FrArgsNil4))))) = case fromSubstFreshE @c @s e p0 of Refl -> case fromSubstFreshTy @c @s r p1 of Refl -> case fromSubstFreshEs @c @s alts p2 of Refl -> Refl
fromSubstFreshE (EApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ECaseSolo a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ETLam _ a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) (FrArgsNil4)))) = case fromSubstFreshK @c @s a0 p0 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a1 p1 of Refl -> Refl
fromSubstFreshE (ETApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ECoLam a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshE (ECoLamR a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshE (EPack a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> Refl
fromSubstFreshE (EUnpack a0 a1 a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrOne4 p4))) (FrArgsNil4))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> case fromSubstFreshTy @c @s a3 p3 of Refl -> case fromSubstFreshE @(Succ (Succ c)) @(shiftRepl Zero (shiftRepl Zero s)) a4 p4 of Refl -> Refl
fromSubstFreshE (EObservedCase a0 a1 a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrMany4 p4))) (FrArgsNil4))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> case fromSubstFreshTy @c @s a3 p3 of Refl -> case fromSubstFreshEs @(Succ (Succ c)) @(shiftRepl Zero (shiftRepl Zero s)) a4 p4 of Refl -> Refl
fromSubstFreshE (EObservedField a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> Refl
fromSubstFreshE (EPrivateField a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> Refl
fromSubstFreshE (EUnpackNested a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrMany4 p3))) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshEs @(Succ (Succ c)) @(shiftRepl Zero (shiftRepl Zero s)) a3 p3 of Refl -> Refl
fromSubstFreshE (EUnpackCase a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrMany4 p3)) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshEs @(Succ c) @(shiftRepl Zero s) a3 p3 of Refl -> Refl
fromSubstFreshE (EUnpackPack a0 a1 a2 a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrOne4 p4))) (FrArgsNil4))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshE @c @s a3 p3 of Refl -> case fromSubstFreshE @(Succ (Succ c)) @(shiftRepl Zero (shiftRepl Zero s)) a4 p4 of Refl -> Refl
fromSubstFreshE (ECoApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ECoAppR a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshRCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ECast a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ECastR a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshRCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ESubMult a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshSubMultCo @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ESizeOrdLam a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a1 p1 of Refl -> Refl
fromSubstFreshE (ESizeSubLam a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a2 p2 of Refl -> Refl
fromSubstFreshE (ESizeOrdApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ESizeSubApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshSizeSub @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (EDelay _ a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> Refl
fromSubstFreshE (EForce a0 a1 a2) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsNil4))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshSizeOrd @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> Refl
fromSubstFreshE (ECoerceSize a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshSizeSub @c @s a1 p1 of Refl -> Refl
fromSubstFreshE (ECloseCo tgt body) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) FrArgsNil4))) = case fromSubstFreshCloseCoTarget @c @s tgt p0 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) body p1 of Refl -> Refl
fromSubstFreshE (ECon _ _ a2 _ a4 a5 a6) (FrCon4 (FrArgsCons4 (FrMany4 p2) (FrArgsCons4 (FrMany4 p4) (FrArgsCons4 (FrMany4 p5) (FrArgsCons4 (FrMany4 p6) (FrArgsNil4)))))) = case fromSubstFreshTys @c @s a2 p2 of Refl -> case fromSubstFreshTys @c @s a4 p4 of Refl -> case fromSubstFreshRArgs @c @s a5 p5 of Refl -> case fromSubstFreshEs @c @s a6 p6 of Refl -> Refl
fromSubstFreshE (ECaseLit a0 a1 _ a3 a4) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrMany4 p3)) (FrArgsCons4 (FrUnder4 (FrOne4 p4)) (FrArgsNil4)))))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshEs @(Succ c) @(shiftRepl Zero s) a3 p3 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a4 p4 of Refl -> Refl
fromSubstFreshE (ECase a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrMany4 p3) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @c @s a1 p1 of Refl -> case fromSubstFreshTy @c @s a2 p2 of Refl -> case fromSubstFreshEs @c @s a3 p3 of Refl -> Refl
fromSubstFreshE (ECaseMatch a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsNil4)))))) = case fromSubstFreshE @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> case fromSubstFreshE @c @s a3 p3 of Refl -> Refl
fromSubstFreshE (ECaseR a0 a1 a2 a3 a4 a5) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrOne4 p4) (FrArgsCons4 (FrMany4 p5) (FrArgsNil4)))))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> case fromSubstFreshCo @c @s a3 p3 of Refl -> case fromSubstFreshTy @c @s a4 p4 of Refl -> case fromSubstFreshEs @c @s a5 p5 of Refl -> Refl
fromSubstFreshE (ELet a0 a1 a2 a3) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrOne4 p3)) (FrArgsNil4)))))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshTy @c @s a1 p1 of Refl -> case fromSubstFreshE @c @s a2 p2 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a3 p3 of Refl -> Refl
fromSubstFreshE (EFix a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshE @(Succ c) @(shiftRepl Zero s) a1 p1 of Refl -> Refl
fromSubstFreshE (ELit _) (FrCon4 (FrArgsNil4)) = Refl
fromSubstFreshE (ETy a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsNil4))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> Refl
fromSubstFreshE (EAbsurd a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsNil4)))) = case fromSubstFreshTy @c @s a0 p0 of Refl -> case fromSubstFreshCo @c @s a1 p1 of Refl -> Refl

fromSubstFreshTys :: forall (c :: Nat) (s :: Repl). foreach (ts :: List Ty) -> FreshTms4 c (toDescTys ts) -> fromDescTys (substTms4 c DummyRepl4 (toDescTys ts)) :~: substTys c s ts
fromSubstFreshTys [] FrTmsNil4 = Refl
fromSubstFreshTys (x : xs) (FrTmsCons4 p q) = case fromSubstFreshTy @c @s x p of Refl -> case fromSubstFreshTys @c @s xs q of Refl -> Refl

fromSubstFreshCos :: forall (c :: Nat) (s :: Repl). foreach (ts :: List Co) -> FreshTms4 c (toDescCos ts) -> fromDescCos (substTms4 c DummyRepl4 (toDescCos ts)) :~: substCos c s ts
fromSubstFreshCos [] FrTmsNil4 = Refl
fromSubstFreshCos (x : xs) (FrTmsCons4 p q) = case fromSubstFreshCo @c @s x p of Refl -> case fromSubstFreshCos @c @s xs q of Refl -> Refl

fromSubstFreshRCos :: forall (c :: Nat) (s :: Repl). foreach (ts :: List RCo) -> FreshTms4 c (toDescRCos ts) -> fromDescRCos (substTms4 c DummyRepl4 (toDescRCos ts)) :~: substRCos c s ts
fromSubstFreshRCos [] FrTmsNil4 = Refl
fromSubstFreshRCos (x : xs) (FrTmsCons4 p q) = case fromSubstFreshRCo @c @s x p of Refl -> case fromSubstFreshRCos @c @s xs q of Refl -> Refl

fromSubstFreshRArgs :: forall (c :: Nat) (s :: Repl). foreach (ts :: List RArg) -> FreshTms4 c (toDescRArgs ts) -> fromDescRArgs (substTms4 c DummyRepl4 (toDescRArgs ts)) :~: substRArgs c s ts
fromSubstFreshRArgs [] FrTmsNil4 = Refl
fromSubstFreshRArgs (x : xs) (FrTmsCons4 p q) = case fromSubstFreshRArg @c @s x p of Refl -> case fromSubstFreshRArgs @c @s xs q of Refl -> Refl

fromSubstFreshEs :: forall (c :: Nat) (s :: Repl). foreach (ts :: List Expr) -> FreshTms4 c (toDescEs ts) -> fromDescEs (substTms4 c DummyRepl4 (toDescEs ts)) :~: substEs c s ts
fromSubstFreshEs [] FrTmsNil4 = Refl
fromSubstFreshEs (x : xs) (FrTmsCons4 p q) = case fromSubstFreshE @c @s x p of Refl -> case fromSubstFreshEs @c @s xs q of Refl -> Refl

toSubstParamsDK :: foreach (d :: Nat) (ts :: List Arg) (t :: Kind) -> toDescK (substParamsKindD d ts t) :~: substParamsTm4 d ts (toDescK t)
toSubstParamsDK d ts (KTy KClassSort a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDK d ts (KTy (KClassVal h0) a0) = case toSubstParamsDTy d ts h0 of Refl -> case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDK d ts (KFun a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDK d ts a1 of Refl -> case toSubstParamsDK (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDK d ts (KCoFun a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDK (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl

toSubstParamsDTy :: foreach (d :: Nat) (ts :: List Arg) (t :: Ty) -> toDescTy (substParamsD d ts t) :~: substParamsTm4 d ts (toDescTy t)
toSubstParamsDTy _ _ (TVar _) = Refl
toSubstParamsDTy _ _ TSort = Refl
toSubstParamsDTy d ts (TTypeHead _ a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDTy _ _ TLevity = Refl
toSubstParamsDTy _ _ (TLevVal _) = Refl
toSubstParamsDTy _ _ TRuntimeRep = Refl
toSubstParamsDTy d ts (TRepBoxed a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDTy _ _ (TRepScalar _) = Refl
toSubstParamsDTy d ts (TRepTuple a0) = case toSubstParamsDTys d ts a0 of Refl -> Refl
toSubstParamsDTy d ts (TRepSum a0) = case toSubstParamsDTys d ts a0 of Refl -> Refl
toSubstParamsDTy d ts (TStatePrim a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDTy d ts (TUnboxedTuple a0 a1) = case toSubstParamsDTys d ts a0 of Refl -> case toSubstParamsDTys d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TUnboxedSum a0 a1) = case toSubstParamsDTys d ts a0 of Refl -> case toSubstParamsDTys d ts a1 of Refl -> Refl
toSubstParamsDTy _ _ TMatchability = Refl
toSubstParamsDTy _ _ TMultiplicity = Refl
toSubstParamsDTy _ _ TMultOne = Refl
toSubstParamsDTy _ _ TMultMany = Refl
toSubstParamsDTy d ts (TMultMul a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDTy _ _ TSize = Refl
toSubstParamsDTy _ _ TExtSize = Refl
toSubstParamsDTy _ _ TSize0 = Refl
toSubstParamsDTy d ts (TSizeUp a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDTy d ts (TSolo a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDTy d ts (TSizeMax a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TSizeFin a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDTy _ _ TSizeInfty = Refl
toSubstParamsDTy d ts (TSizeLt _ a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TSizeLe _ a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TSizeSub a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TDelayed _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> Refl
toSubstParamsDTy d ts (TSizeArr a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (THidden a0) = case toSubstParamsDE d ts a0 of Refl -> Refl
toSubstParamsDTy d ts (TArr _ a0 a1 h1 h2 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts h1 of Refl -> case toSubstParamsDTy d ts h2 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDTy d ts a3 of Refl -> Refl
toSubstParamsDTy d ts (TAll _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDK d ts a1 of Refl -> case toSubstParamsDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDTy d ts (TExists _ a1 a2) = case toSubstParamsDK d ts a1 of Refl -> case toSubstParamsDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDTy d ts (TPi _ _ a1 a2 a3) = case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of Refl -> Refl
toSubstParamsDTy d ts (TCoArr k0 k1 a0 a1 a2) = case toSubstParamsDK d ts k0 of Refl -> case toSubstParamsDK d ts k1 of Refl -> case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDTy d ts (TCoArrR a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDTy _ _ (TCon _) = Refl
toSubstParamsDTy d ts (TFam _ a1) = case toSubstParamsDTys d ts a1 of Refl -> Refl
toSubstParamsDTy _ _ (TPrim _) = Refl
toSubstParamsDTy d ts (TApp a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TCast a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDKCo d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TCApp a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDTy d ts (TPro _ _ a2 a3) = case toSubstParamsDTys d ts a2 of Refl -> case toSubstParamsDTys d ts a3 of Refl -> Refl
toSubstParamsDTy d ts (TTm a0) = case toSubstParamsDE d ts a0 of Refl -> Refl

toSubstParamsDCo :: foreach (d :: Nat) (ts :: List Arg) (t :: Co) -> toDescCo (substParamsCoD d ts t) :~: substParamsTm4 d ts (toDescCo t)
toSubstParamsDCo _ _ (CoVar _) = Refl
toSubstParamsDCo d ts (CoRefl a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSym a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoTrans a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoCon _ a1) = case toSubstParamsDCos d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoFamily _ _ a2 a3) = case toSubstParamsDTys d ts a2 of Refl -> case toSubstParamsDTys d ts a3 of Refl -> Refl
toSubstParamsDCo d ts (CoFamilyCong _ a1) = case toSubstParamsDCos d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoApp a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoAppE a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoCApp a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> Refl
toSubstParamsDCo d ts (CoAppL a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoAppR a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoPro _ _ a2 a3) = case toSubstParamsDTys d ts a2 of Refl -> case toSubstParamsDCos d ts a3 of Refl -> Refl
toSubstParamsDCo d ts (CoStep a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoNth _ a1) = case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoCall a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDCos d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoFunExt _ f g p) = case toSubstParamsDTy d ts f of Refl -> case toSubstParamsDTy d ts g of Refl -> case toSubstParamsDE d ts p of Refl -> Refl
toSubstParamsDCo d ts (CoCase a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> case toSubstParamsDCos d ts a3 of Refl -> Refl
toSubstParamsDCo d ts (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> case toSubstParamsDCo d ts a3 of Refl -> case toSubstParamsDCo d ts a4 of Refl -> case toSubstParamsDCo d ts a5 of Refl -> case toSubstParamsDCos d ts a6 of Refl -> Refl
toSubstParamsDCo d ts (CoFieldR _ _ a2 a3 a4 a5) = case toSubstParamsDTys d ts a2 of Refl -> case toSubstParamsDRArgs d ts a3 of Refl -> case toSubstParamsDEs d ts a4 of Refl -> case toSubstParamsDRCo d ts a5 of Refl -> Refl
toSubstParamsDCo d ts (CoCoArrL a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoCoArrR a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoKindDom a0) = case toSubstParamsDKCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoMultMul a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoSelMult a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSelMultR a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeUp a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeUpDom a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeMax a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeFin a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeFinDom a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeLt _ a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeLe _ a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeOrdL a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeOrdR a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeSub a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeSubL a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeSubR a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoDelayed _ a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoDelayedSize a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoDelayedFn a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeArr a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeArrDom a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoSizeArrCod a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoArr _ a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> case toSubstParamsDCo d ts a3 of Refl -> Refl
toSubstParamsDCo d ts (CoAll _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDK d ts a1 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDCo d ts (CoAllD _ a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDKCo d ts a1 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDCo d ts (CoExists _ a1) = case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoPi _ _ _ a2 a3 a4) = case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDTy d ts a3 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of Refl -> Refl
toSubstParamsDCo d ts (CoPiD _ _ _ a2 a3 a4) = case toSubstParamsDCo d ts a2 of Refl -> case toSubstParamsDCo d ts a3 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of Refl -> Refl
toSubstParamsDCo d ts (CoCoArr a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDCo d ts (CoPiDom a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoDom a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoCod a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoInst a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoInstR a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoCoInst a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> Refl
toSubstParamsDCo d ts (CoGRefl a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoGReflFun a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDKCo d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoLam _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDCo d ts (CoLamR _ _ _ a2 a3 a4) = case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDCo d ts a3 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of Refl -> Refl
toSubstParamsDCo d ts (CoTLam _ a0 a1) = case toSubstParamsDKCo d ts a0 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of Refl -> Refl
toSubstParamsDCo d ts (CoCoLam a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDCo d ts (CoFix a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of Refl -> Refl
toSubstParamsDCo d ts (CoLet a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> case toSubstParamsDCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of Refl -> Refl
toSubstParamsDCo d ts (CoTypeHead _ a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoTypeHeadRep a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoRepBoxed a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoRepBoxedLev a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoRepTuple a0) = case toSubstParamsDCos d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoRepTupleNth _ a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoRepSum a0) = case toSubstParamsDCos d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoRepSumNth _ a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoStatePrim a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoStatePrimDom a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoUTuple a0 a1) = case toSubstParamsDCos d ts a0 of Refl -> case toSubstParamsDCos d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoUTupleRepNth _ a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoUTupleElemNth _ a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoUSum a0 a1) = case toSubstParamsDCos d ts a0 of Refl -> case toSubstParamsDCos d ts a1 of Refl -> Refl
toSubstParamsDCo d ts (CoUSumRepNth _ a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoUSumElemNth _ a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDCo d ts (CoAbsurd a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> Refl

toSubstParamsDKCo :: foreach (d :: Nat) (ts :: List Arg) (t :: KCo) -> toDescKCo (substParamsKCoD d ts t) :~: substParamsTm4 d ts (toDescKCo t)
toSubstParamsDKCo d ts (KCoRefl a0) = case toSubstParamsDK d ts a0 of Refl -> Refl
toSubstParamsDKCo d ts (KCoSym a0) = case toSubstParamsDKCo d ts a0 of Refl -> Refl
toSubstParamsDKCo d ts (KCoTrans a0 a1) = case toSubstParamsDKCo d ts a0 of Refl -> case toSubstParamsDKCo d ts a1 of Refl -> Refl
toSubstParamsDKCo d ts (KCoTy a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDKCo d ts (KCoFunK a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDKCo d ts a1 of Refl -> case toSubstParamsDKCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDKCo d ts (KCoCoFun a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDKCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDKCo d ts (KCoAllDom a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDKCo d ts (KCoKind a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl

toSubstParamsDRCo :: foreach (d :: Nat) (ts :: List Arg) (t :: RCo) -> toDescRCo (substParamsRCoD d ts t) :~: substParamsTm4 d ts (toDescRCo t)
toSubstParamsDRCo _ _ (RCoVar _) = Refl
toSubstParamsDRCo d ts (RCoRefl a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoReplay a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> case toSubstParamsDE d ts a3 of Refl -> Refl
toSubstParamsDRCo d ts (RCoPackPush a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> case toSubstParamsDRCo d ts a3 of Refl -> Refl
toSubstParamsDRCo d ts (RCoSym a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoTrans a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDRCo d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoSub a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoNew _ a1) = case toSubstParamsDTys d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoArr _ a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDRCo d ts a2 of Refl -> case toSubstParamsDRCo d ts a3 of Refl -> Refl
toSubstParamsDRCo d ts (RCoAll _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDK d ts a1 of Refl -> case toSubstParamsDRCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDRCo d ts (RCoAllD _ a0 a1 a2) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDKCo d ts a1 of Refl -> case toSubstParamsDRCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDRCo d ts (RCoExists _ a1) = case toSubstParamsDRCo d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoPi _ _ _ a2 a3 a4) = case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDTy d ts a3 of Refl -> case toSubstParamsDRCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of Refl -> Refl
toSubstParamsDRCo d ts (RCoPiD _ _ _ a2 a3 a4) = case toSubstParamsDCo d ts a2 of Refl -> case toSubstParamsDCo d ts a3 of Refl -> case toSubstParamsDRCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of Refl -> Refl
toSubstParamsDRCo d ts (RCoCon _ a1) = case toSubstParamsDRArgs d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoApp a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoDom a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoSoloField a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoCod a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoInst a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoInstK a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoInstArr a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoFunDom a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoFunInst a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoPiDom a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoInstR a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoCoInst a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoRCoArrL a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoRCoArrR a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoRCoInst a0 a1) = case toSubstParamsDRCo d ts a0 of Refl -> case toSubstParamsDRCo d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoField _ _ a2 a3 a4 a5) = case toSubstParamsDTys d ts a2 of Refl -> case toSubstParamsDRArgs d ts a3 of Refl -> case toSubstParamsDEs d ts a4 of Refl -> case toSubstParamsDRCo d ts a5 of Refl -> Refl
toSubstParamsDRCo d ts (RCoSizeArr a0 a1) = case toSubstParamsDCo d ts a0 of Refl -> case toSubstParamsDRCo d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoSizeArrCod a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoUTuple a0 a1) = case toSubstParamsDTys d ts a0 of Refl -> case toSubstParamsDRCos d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoUTupleElem _ a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRCo d ts (RCoUSum a0 a1) = case toSubstParamsDTys d ts a0 of Refl -> case toSubstParamsDRCos d ts a1 of Refl -> Refl
toSubstParamsDRCo d ts (RCoUSumElem _ a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl

toSubstParamsDRArg :: foreach (d :: Nat) (ts :: List Arg) (t :: RArg) -> toDescRArg (substParamsRArgD d ts t) :~: substParamsTm4 d ts (toDescRArg t)
toSubstParamsDRArg d ts (RANom a0) = case toSubstParamsDCo d ts a0 of Refl -> Refl
toSubstParamsDRArg d ts (RARep a0) = case toSubstParamsDRCo d ts a0 of Refl -> Refl
toSubstParamsDRArg d ts (RAPhant a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDRArg d ts (RASizeOrd a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDRArg d ts (RASizeSub a0) = case toSubstParamsDSizeSub d ts a0 of Refl -> Refl

toSubstParamsDSubMultCo :: foreach (d :: Nat) (ts :: List Arg) (t :: SubMultCo) -> toDescSubMultCo (substParamsSubMultCoD d ts t) :~: substParamsTm4 d ts (toDescSubMultCo t)
toSubstParamsDSubMultCo d ts (SMCoRefl a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSubMultCo d ts (SMCoOne _ a0 a1 h1 h2 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts h1 of Refl -> case toSubstParamsDTy d ts h2 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDTy d ts a3 of Refl -> Refl
toSubstParamsDSubMultCo d ts (SMCoArr _ a0 a1 h1 h2 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts h1 of Refl -> case toSubstParamsDTy d ts h2 of Refl -> case toSubstParamsDSubMultCo d ts a2 of Refl -> case toSubstParamsDSubMultCo d ts a3 of Refl -> Refl
toSubstParamsDSubMultCo d ts (SMCoAll _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDK d ts a1 of Refl -> case toSubstParamsDSubMultCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDSubMultCo d ts (SMCoPi _ _ a1 a2 a3) = case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDSubMultCo (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of Refl -> Refl
toSubstParamsDSubMultCo d ts (SMCoTrans a0 a1) = case toSubstParamsDSubMultCo d ts a0 of Refl -> case toSubstParamsDSubMultCo d ts a1 of Refl -> Refl

toSubstParamsDSizeOrd :: foreach (d :: Nat) (ts :: List Arg) (t :: SizeOrdEv) -> toDescSizeOrd (substParamsSizeOrdD d ts t) :~: substParamsTm4 d ts (toDescSizeOrd t)
toSubstParamsDSizeOrd _ _ (SOrdVar _) = Refl
toSubstParamsDSizeOrd d ts (SOrdCast a0 a1 a2) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> case toSubstParamsDCo d ts a2 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdReflLe _ a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdZeroLe a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdUpLt a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdTransLe _ a0 a1) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdTransLt _ a0 a1) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdTransLtLe _ a0 a1) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdTransLeLt _ a0 a1) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdLtToLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdUpMonoLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdUpMonoLt a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdLtUp a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdUpLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdMaxL a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdMaxR a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdMaxLubLe a0 a1) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdMaxLubLt _ a0 a1) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdFinInf a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdLeInf a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdExtZeroLe a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdFinMonoLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdFinUnpackLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdFinLt a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdFinUnpackLt a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdExtLtToLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdExtUpLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdExtLtToUpLe a0) = case toSubstParamsDSizeOrd d ts a0 of Refl -> Refl
toSubstParamsDSizeOrd d ts (SOrdExtMaxLubLe a0 a1) = case toSubstParamsDSizeOrd d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl

toSubstParamsDSizeSub :: foreach (d :: Nat) (ts :: List Arg) (t :: SizeSubEv) -> toDescSizeSub (substParamsSizeSubD d ts t) :~: substParamsTm4 d ts (toDescSizeSub t)
toSubstParamsDSizeSub _ _ (SSubVar _) = Refl
toSubstParamsDSizeSub d ts (SubCast a0 a1) = case toSubstParamsDSizeSub d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDSizeSub d ts (SubRefl a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDSizeSub d ts (SubTrans a0 a1) = case toSubstParamsDSizeSub d ts a0 of Refl -> case toSubstParamsDSizeSub d ts a1 of Refl -> Refl
toSubstParamsDSizeSub d ts (SubFun _ a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDSizeSub d ts a2 of Refl -> case toSubstParamsDSizeSub d ts a3 of Refl -> Refl
toSubstParamsDSizeSub d ts (SubDelay _ a0 a1 a2 a3 a4 a5) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDTy d ts a3 of Refl -> case toSubstParamsDSizeOrd d ts a4 of Refl -> case toSubstParamsDSizeSub (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a5 of Refl -> Refl
toSubstParamsDSizeSub d ts (SubCov _ _ pre post i j ev) = case toSubstParamsDTys d ts pre of Refl -> case toSubstParamsDTys d ts post of Refl -> case toSubstParamsDTy d ts i of Refl -> case toSubstParamsDTy d ts j of Refl -> case toSubstParamsDSizeOrd d ts ev of Refl -> Refl
toSubstParamsDSizeSub d ts (SubContra _ _ pre post i j ev) = case toSubstParamsDTys d ts pre of Refl -> case toSubstParamsDTys d ts post of Refl -> case toSubstParamsDTy d ts i of Refl -> case toSubstParamsDTy d ts j of Refl -> case toSubstParamsDSizeOrd d ts ev of Refl -> Refl

toSubstParamsDCloseCoSlot :: foreach (d :: Nat) (ts :: List Arg) (sl :: CloseCoSlot) -> toDescCloseCoSlot (substParamsCloseCoSlotD d ts sl) :~: substParamsTm4 d ts (toDescCloseCoSlot sl)
toSubstParamsDCloseCoSlot _ _ CCSlotFresh = Refl
toSubstParamsDCloseCoSlot d ts (CCSlotClose tgt) = case toSubstParamsDCloseCoTarget d ts tgt of Refl -> Refl

toSubstParamsDCloseCoSlots :: foreach (d :: Nat) (ts :: List Arg) (sls :: List CloseCoSlot) -> toDescCloseCoSlots (substParamsCloseCoSlotsD d ts sls) :~: substParamsTms4 d ts (toDescCloseCoSlots sls)
toSubstParamsDCloseCoSlots _ _ [] = Refl
toSubstParamsDCloseCoSlots d ts (sl : sls) = case toSubstParamsDCloseCoSlot d ts sl of Refl -> case toSubstParamsDCloseCoSlots d ts sls of Refl -> Refl

toSubstParamsDCloseCoPlans :: foreach (d :: Nat) (ts :: List Arg) (ps :: List (List CloseCoSlot)) -> toDescCloseCoPlans (substParamsCloseCoPlansD d ts ps) :~: substParamsTms4 d ts (toDescCloseCoPlans ps)
toSubstParamsDCloseCoPlans _ _ [] = Refl
toSubstParamsDCloseCoPlans d ts (p : ps) = case toSubstParamsDCloseCoSlots d ts p of Refl -> case toSubstParamsDCloseCoPlans d ts ps of Refl -> Refl

toSubstParamsDCloseCoTarget :: foreach (d :: Nat) (ts :: List Arg) (tgt :: CloseCoTarget) -> toDescCloseCoTarget (substParamsCloseCoTargetD d ts tgt) :~: substParamsTm4 d ts (toDescCloseCoTarget tgt)
toSubstParamsDCloseCoTarget d ts (CCTCon _ pre post plans) = case toSubstParamsDTys d ts pre of Refl -> case toSubstParamsDTys d ts post of Refl -> case toSubstParamsDCloseCoPlans d ts plans of Refl -> Refl
toSubstParamsDCloseCoTarget d ts (CCTDelay mf fn) = case toSubstParamsDTy d ts mf of Refl -> case toSubstParamsDTy d ts fn of Refl -> Refl
toSubstParamsDCloseCoTarget d ts (CCTArr _ mf mp a tgt) = case toSubstParamsDTy d ts mf of Refl -> case toSubstParamsDTy d ts mp of Refl -> case toSubstParamsDTy d ts a of Refl -> case toSubstParamsDCloseCoTarget d ts tgt of Refl -> Refl

toSubstParamsDE :: foreach (d :: Nat) (ts :: List Arg) (t :: Expr) -> toDescE (substParamsED d ts t) :~: substParamsTm4 d ts (toDescE t)
toSubstParamsDE _ _ (EVar _) = Refl
toSubstParamsDE _ _ (EMatch _) = Refl
toSubstParamsDE _ _ EMultOne = Refl
toSubstParamsDE _ _ EMultMany = Refl
toSubstParamsDE d ts (EMultMul a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDE _ _ ESize0 = Refl
toSubstParamsDE d ts (ESizeUp a0) = case toSubstParamsDE d ts a0 of Refl -> Refl
toSubstParamsDE d ts (ESolo a0) = case toSubstParamsDE d ts a0 of Refl -> Refl
toSubstParamsDE d ts (ESizeMax a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ESizeFin a0) = case toSubstParamsDE d ts a0 of Refl -> Refl
toSubstParamsDE _ _ ESizeInfty = Refl
toSubstParamsDE d ts (ELam _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDE d ts (ELamR _ _ a1 a2 a3) = case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of Refl -> Refl
toSubstParamsDE d ts (EIntAdd _ a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDE d ts (EPrimOp1 _ _ a0) = case toSubstParamsDE d ts a0 of Refl -> Refl
toSubstParamsDE d ts (EPrimOp2 _ _ a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDE d ts (EUTuple rs ts0 es) = case toSubstParamsDTys d ts rs of Refl -> case toSubstParamsDTys d ts ts0 of Refl -> case toSubstParamsDEs d ts es of Refl -> Refl
toSubstParamsDE d ts (ECaseUTuple e r arm) = case toSubstParamsDE d ts e of Refl -> case toSubstParamsDTy d ts r of Refl -> case toSubstParamsDE d ts arm of Refl -> Refl
toSubstParamsDE d ts (EUSum rs ts0 _ e) = case toSubstParamsDTys d ts rs of Refl -> case toSubstParamsDTys d ts ts0 of Refl -> case toSubstParamsDE d ts e of Refl -> Refl
toSubstParamsDE d ts (ECaseUSum e r alts) = case toSubstParamsDE d ts e of Refl -> case toSubstParamsDTy d ts r of Refl -> case toSubstParamsDEs d ts alts of Refl -> Refl
toSubstParamsDE d ts (EApp a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ECaseSolo a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ETLam _ a0 a1) = case toSubstParamsDK d ts a0 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of Refl -> Refl
toSubstParamsDE d ts (ETApp a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ECoLam a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDE d ts (ECoLamR a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDE d ts (EPack a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> Refl
toSubstParamsDE d ts (EUnpack a0 a1 a2 a3 a4) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> case toSubstParamsDTy d ts a3 of Refl -> case toSubstParamsDE (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a4 of Refl -> Refl
toSubstParamsDE d ts (EObservedCase a0 a1 a2 a3 a4) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> case toSubstParamsDTy d ts a3 of Refl -> case toSubstParamsDEs (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a4 of Refl -> Refl
toSubstParamsDE d ts (EObservedField a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> Refl
toSubstParamsDE d ts (EPrivateField a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> Refl
toSubstParamsDE d ts (EUnpackNested a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDEs (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a3 of Refl -> Refl
toSubstParamsDE d ts (EUnpackCase a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDEs (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of Refl -> Refl
toSubstParamsDE d ts (EUnpackPack a0 a1 a2 a3 a4) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDE d ts a3 of Refl -> case toSubstParamsDE (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) a4 of Refl -> Refl
toSubstParamsDE d ts (ECoApp a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ECoAppR a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDRCo d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ECast a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ECastR a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDRCo d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ESubMult a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDSubMultCo d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ESizeOrdLam a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of Refl -> Refl
toSubstParamsDE d ts (ESizeSubLam a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a2 of Refl -> Refl
toSubstParamsDE d ts (ESizeOrdApp a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ESizeSubApp a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDSizeSub d ts a1 of Refl -> Refl
toSubstParamsDE d ts (EDelay _ a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> Refl
toSubstParamsDE d ts (EForce a0 a1 a2) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDSizeOrd d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> Refl
toSubstParamsDE d ts (ECoerceSize a0 a1) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDSizeSub d ts a1 of Refl -> Refl
toSubstParamsDE d ts (ECloseCo tgt body) = case toSubstParamsDCloseCoTarget d ts tgt of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) body of Refl -> Refl
toSubstParamsDE d ts (ECon _ _ a2 _ a4 a5 a6) = case toSubstParamsDTys d ts a2 of Refl -> case toSubstParamsDTys d ts a4 of Refl -> case toSubstParamsDRArgs d ts a5 of Refl -> case toSubstParamsDEs d ts a6 of Refl -> Refl
toSubstParamsDE d ts (ECaseLit a0 a1 _ a3 a4) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDEs (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a4 of Refl -> Refl
toSubstParamsDE d ts (ECase a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE d ts a1 of Refl -> case toSubstParamsDTy d ts a2 of Refl -> case toSubstParamsDEs d ts a3 of Refl -> Refl
toSubstParamsDE d ts (ECaseMatch a0 a1 a2 a3) = case toSubstParamsDE d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> case toSubstParamsDE d ts a3 of Refl -> Refl
toSubstParamsDE d ts (ECaseR a0 a1 a2 a3 a4 a5) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> case toSubstParamsDCo d ts a3 of Refl -> case toSubstParamsDTy d ts a4 of Refl -> case toSubstParamsDEs d ts a5 of Refl -> Refl
toSubstParamsDE d ts (ELet a0 a1 a2 a3) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDTy d ts a1 of Refl -> case toSubstParamsDE d ts a2 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a3 of Refl -> Refl
toSubstParamsDE d ts (EFix a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDE (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a1 of Refl -> Refl
toSubstParamsDE _ _ (ELit _) = Refl
toSubstParamsDE d ts (ETy a0) = case toSubstParamsDTy d ts a0 of Refl -> Refl
toSubstParamsDE d ts (EAbsurd a0 a1) = case toSubstParamsDTy d ts a0 of Refl -> case toSubstParamsDCo d ts a1 of Refl -> Refl

toSubstParamsDTys :: foreach (d :: Nat) (ts :: List Arg) (xs :: List Ty) -> toDescTys (substParamsListD d ts xs) :~: substParamsTms4 d ts (toDescTys xs)
toSubstParamsDTys _ _ [] = Refl
toSubstParamsDTys d ts (x : xs) = case toSubstParamsDTy d ts x of Refl -> case toSubstParamsDTys d ts xs of Refl -> Refl

toSubstParamsDCos :: foreach (d :: Nat) (ts :: List Arg) (xs :: List Co) -> toDescCos (substParamsCosD d ts xs) :~: substParamsTms4 d ts (toDescCos xs)
toSubstParamsDCos _ _ [] = Refl
toSubstParamsDCos d ts (x : xs) = case toSubstParamsDCo d ts x of Refl -> case toSubstParamsDCos d ts xs of Refl -> Refl

toSubstParamsDRCos :: foreach (d :: Nat) (ts :: List Arg) (xs :: List RCo) -> toDescRCos (substParamsRCosD d ts xs) :~: substParamsTms4 d ts (toDescRCos xs)
toSubstParamsDRCos _ _ [] = Refl
toSubstParamsDRCos d ts (x : xs) = case toSubstParamsDRCo d ts x of Refl -> case toSubstParamsDRCos d ts xs of Refl -> Refl

toSubstParamsDRArgs :: foreach (d :: Nat) (ts :: List Arg) (xs :: List RArg) -> toDescRArgs (substParamsRArgsD d ts xs) :~: substParamsTms4 d ts (toDescRArgs xs)
toSubstParamsDRArgs _ _ [] = Refl
toSubstParamsDRArgs d ts (x : xs) = case toSubstParamsDRArg d ts x of Refl -> case toSubstParamsDRArgs d ts xs of Refl -> Refl

toSubstParamsDEs :: foreach (d :: Nat) (ts :: List Arg) (xs :: List Expr) -> toDescEs (substParamsEsD d ts xs) :~: substParamsTms4 d ts (toDescEs xs)
toSubstParamsDEs _ _ [] = Refl
toSubstParamsDEs d ts (x : xs) = case toSubstParamsDE d ts x of Refl -> case toSubstParamsDEs d ts xs of Refl -> Refl

toIterSubstK :: foreach (c :: Nat) (ts :: List Arg) (t :: Kind) -> toDescK (iterSubstKind c ts t) :~: iterSubstTm4 c ts (toDescK t)
toIterSubstK _ [] _ = Refl
toIterSubstK c (u : us) t = case toSubstK c (shiftReplN c (argRepl u)) (iterSubstKind (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstK (Succ c) us t of Refl -> Refl

toIterSubstTy :: foreach (c :: Nat) (ts :: List Arg) (t :: Ty) -> toDescTy (iterSubstTy c ts t) :~: iterSubstTm4 c ts (toDescTy t)
toIterSubstTy _ [] _ = Refl
toIterSubstTy c (u : us) t = case toSubstTy c (shiftReplN c (argRepl u)) (iterSubstTy (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstTy (Succ c) us t of Refl -> Refl

toIterSubstCo :: foreach (c :: Nat) (ts :: List Arg) (t :: Co) -> toDescCo (iterSubstCo c ts t) :~: iterSubstTm4 c ts (toDescCo t)
toIterSubstCo _ [] _ = Refl
toIterSubstCo c (u : us) t = case toSubstCo c (shiftReplN c (argRepl u)) (iterSubstCo (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstCo (Succ c) us t of Refl -> Refl

toIterSubstKCo :: foreach (c :: Nat) (ts :: List Arg) (t :: KCo) -> toDescKCo (iterSubstKCo c ts t) :~: iterSubstTm4 c ts (toDescKCo t)
toIterSubstKCo _ [] _ = Refl
toIterSubstKCo c (u : us) t = case toSubstKCo c (shiftReplN c (argRepl u)) (iterSubstKCo (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstKCo (Succ c) us t of Refl -> Refl

toIterSubstRCo :: foreach (c :: Nat) (ts :: List Arg) (t :: RCo) -> toDescRCo (iterSubstRCo c ts t) :~: iterSubstTm4 c ts (toDescRCo t)
toIterSubstRCo _ [] _ = Refl
toIterSubstRCo c (u : us) t = case toSubstRCo c (shiftReplN c (argRepl u)) (iterSubstRCo (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstRCo (Succ c) us t of Refl -> Refl

toIterSubstRArg :: foreach (c :: Nat) (ts :: List Arg) (t :: RArg) -> toDescRArg (iterSubstRArg c ts t) :~: iterSubstTm4 c ts (toDescRArg t)
toIterSubstRArg _ [] _ = Refl
toIterSubstRArg c (u : us) t = case toSubstRArg c (shiftReplN c (argRepl u)) (iterSubstRArg (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstRArg (Succ c) us t of Refl -> Refl

toIterSubstSubMultCo :: foreach (c :: Nat) (ts :: List Arg) (t :: SubMultCo) -> toDescSubMultCo (iterSubstSubMultCo c ts t) :~: iterSubstTm4 c ts (toDescSubMultCo t)
toIterSubstSubMultCo _ [] _ = Refl
toIterSubstSubMultCo c (u : us) t = case toSubstSubMultCo c (shiftReplN c (argRepl u)) (iterSubstSubMultCo (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstSubMultCo (Succ c) us t of Refl -> Refl

toIterSubstSizeOrd :: foreach (c :: Nat) (ts :: List Arg) (t :: SizeOrdEv) -> toDescSizeOrd (iterSubstSizeOrd c ts t) :~: iterSubstTm4 c ts (toDescSizeOrd t)
toIterSubstSizeOrd _ [] _ = Refl
toIterSubstSizeOrd c (u : us) t = case toSubstSizeOrd c (shiftReplN c (argRepl u)) (iterSubstSizeOrd (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstSizeOrd (Succ c) us t of Refl -> Refl

toIterSubstSizeSub :: foreach (c :: Nat) (ts :: List Arg) (t :: SizeSubEv) -> toDescSizeSub (iterSubstSizeSub c ts t) :~: iterSubstTm4 c ts (toDescSizeSub t)
toIterSubstSizeSub _ [] _ = Refl
toIterSubstSizeSub c (u : us) t = case toSubstSizeSub c (shiftReplN c (argRepl u)) (iterSubstSizeSub (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstSizeSub (Succ c) us t of Refl -> Refl

toIterSubstE :: foreach (c :: Nat) (ts :: List Arg) (t :: Expr) -> toDescE (iterSubstE c ts t) :~: iterSubstTm4 c ts (toDescE t)
toIterSubstE _ [] _ = Refl
toIterSubstE c (u : us) t = case toSubstE c (shiftReplN c (argRepl u)) (iterSubstE (Succ c) us t) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstE (Succ c) us t of Refl -> Refl

toIterSubstTys :: foreach (c :: Nat) (ts :: List Arg) (xs :: List Ty) -> toDescTys (iterSubstTys c ts xs) :~: iterSubstTms4 c ts (toDescTys xs)
toIterSubstTys _ [] _ = Refl
toIterSubstTys c (u : us) xs = case toSubstTys c (shiftReplN c (argRepl u)) (iterSubstTys (Succ c) us xs) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstTys (Succ c) us xs of Refl -> Refl

toIterSubstCos :: foreach (c :: Nat) (ts :: List Arg) (xs :: List Co) -> toDescCos (iterSubstCos c ts xs) :~: iterSubstTms4 c ts (toDescCos xs)
toIterSubstCos _ [] _ = Refl
toIterSubstCos c (u : us) xs = case toSubstCos c (shiftReplN c (argRepl u)) (iterSubstCos (Succ c) us xs) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstCos (Succ c) us xs of Refl -> Refl

toIterSubstRCos :: foreach (c :: Nat) (ts :: List Arg) (xs :: List RCo) -> toDescRCos (iterSubstRCos c ts xs) :~: iterSubstTms4 c ts (toDescRCos xs)
toIterSubstRCos _ [] _ = Refl
toIterSubstRCos c (u : us) xs = case toSubstRCos c (shiftReplN c (argRepl u)) (iterSubstRCos (Succ c) us xs) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstRCos (Succ c) us xs of Refl -> Refl

toIterSubstRArgs :: foreach (c :: Nat) (ts :: List Arg) (xs :: List RArg) -> toDescRArgs (iterSubstRArgs c ts xs) :~: iterSubstTms4 c ts (toDescRArgs xs)
toIterSubstRArgs _ [] _ = Refl
toIterSubstRArgs c (u : us) xs = case toSubstRArgs c (shiftReplN c (argRepl u)) (iterSubstRArgs (Succ c) us xs) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstRArgs (Succ c) us xs of Refl -> Refl

toIterSubstEs :: foreach (c :: Nat) (ts :: List Arg) (xs :: List Expr) -> toDescEs (iterSubstEs c ts xs) :~: iterSubstTms4 c ts (toDescEs xs)
toIterSubstEs _ [] _ = Refl
toIterSubstEs c (u : us) xs = case toSubstEs c (shiftReplN c (argRepl u)) (iterSubstEs (Succ c) us xs) of
    Refl -> case toShiftReplN c (argRepl u) of
        Refl -> case toIterSubstEs (Succ c) us xs of Refl -> Refl
