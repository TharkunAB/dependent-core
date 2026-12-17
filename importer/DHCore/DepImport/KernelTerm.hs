{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Binder shifts, reductions and coercion construction over kernel syntax.
module DHCore.DepImport.KernelTerm (
    betaChain,
    bridgeCastKind,
    bridgeCastTy,
    bridgeCastTyWith,
    bridgeConArgsWith,
    bridgeConCoProofs,
    chainTrans,
    checkedCodomainApplication,
    hasSharedWrapperSpine,
    joinCall,
    joinCallWith,
    joinTys,
    mkFieldSlots,
    nat,
    rebuildAppSpine,
    separateNormalForms,
    shiftByE,
    shiftByTy,
    shiftCoN,
    shiftEN,
    shiftFrameOne,
    shiftTyN,
    splitAppSpine,
    splitCallArgs,
    stepTy,
    whnfCo,
    whnfCoWith,
    wrapAppLams,
) where

import Control.Applicative ((<|>))
import Control.Monad (guard, zipWithM)
import DHCore.Dep.Retained (sameRetVis)
import DHCore.Dep.Sig (slotOrder)
import DHCore.Dep.Step (pushEsOrdR, pushKosOrdR, pushXsOrdR)
import DHCore.Dep.Syntax (Arg (..), CloseCoSlot (..), CloseCoTarget (..), Co (..), ConSpine (..), Expr (..), KCo (..), KTyClass (..), Kind (..), RArg (..), RCo (..), RetVis (..), SizeOrdEv (..), SizeSubEv (..), SlotTag (..), SubMultCo (..), TermMode (..), Ty (..), adjustAllBody, adjustFunBody, castKindVar, instKind, instTm, instTy, kType, kVal, reflect, revTys, shiftArgs, shiftCo, shiftE, shiftEs, shiftKind, shiftRArg, shiftRArgs, shiftRCo, shiftTy, shiftTys, substParamsD, substParamsKindD, tArrLifted, tConApp, tConSpine, unmatchableTy, unreflect)
import DHCore.Dep.Syntax qualified as Syn (tyArgs)
import DHCore.Dep.Typing (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.DepStep (stepExpr)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, listToMaybe)
import Data.Nat.Dependent (Nat (..), natToInt)
import GHC.Arr (Array, listArray, (!))

-- | Upper bound of the statically shared unary 'Nat' cache.
natCacheLimit :: Int
natCacheLimit = 2048

-- | Statically shared 'Nat' spine so index lookups reuse existing 'Succ' cells.
natCache :: Array Int Nat
natCache = listArray (0, natCacheLimit) (iterate Succ Zero)

-- | Convert a non-negative host 'Int' to a shared unary 'Nat'.
nat :: Int -> Nat
nat n
    | n <= 0 = Zero
    | n <= natCacheLimit = natCache ! n
    | otherwise = iterate Succ (natCache ! natCacheLimit) !! (n - natCacheLimit)

-- | Shift an expression by @k@ binders at index zero in one traversal.
shiftEN :: Int -> Expr -> Expr
shiftEN k e
    | k <= 0 = e
    | otherwise = shiftByE k 0 e

-- | Build non-dependent constructor field slots, shifting each field past earlier field binders.
mkFieldSlots :: [Ty] -> [Slot]
mkFieldSlots = zipWith (\i t -> SField TMultMany (shiftTyN i t)) [0 ..]

-- | Shift a type by @k@ binders at index zero in one traversal.
shiftTyN :: Int -> Ty -> Ty
shiftTyN k t
    | k <= 0 = t
    | otherwise = shiftByTy k 0 t

-- | Shift a nominal coercion by @k@ binders at index zero in one traversal.
shiftCoN :: Int -> Co -> Co
shiftCoN k c
    | k <= 0 = c
    | otherwise = shiftByCo k 0 c

-- | Shift a de Bruijn index by @k@ at cutoff @c@, sharing the resulting 'Nat' spine.
shiftVarBy :: Int -> Int -> Nat -> Nat
shiftVarBy k c x =
    let xi = natToInt x
     in if xi < c then nat xi else nat (xi + k)

-- | Shift a kind classifier by @k@ binders at cutoff @c@.
shiftByKTyClass :: Int -> Int -> KTyClass -> KTyClass
shiftByKTyClass _ _ KClassSort = KClassSort
shiftByKTyClass k c (KClassVal h) = KClassVal (shiftByTy k c h)

-- | Shift a kind by @k@ binders at cutoff @c@.
shiftByKind :: Int -> Int -> Kind -> Kind
shiftByKind k c (KTy cls a) = KTy (shiftByKTyClass k c cls) (shiftByTy k c a)
shiftByKind k c (KFun m k1 k2) = KFun (shiftByTy k c m) (shiftByKind k c k1) (shiftByKind k (c + 1) k2)
shiftByKind k c (KCoFun t1 t2 k2) = KCoFun (shiftByTy k c t1) (shiftByTy k c t2) (shiftByKind k (c + 1) k2)

-- | Shift a type by @k@ binders at cutoff @c@.
shiftByTy :: Int -> Int -> Ty -> Ty
shiftByTy _ _ TSort = TSort
shiftByTy k c (TTypeHead s r) = TTypeHead s (shiftByTy k c r)
shiftByTy _ _ TLevity = TLevity
shiftByTy _ _ (TLevVal lv) = TLevVal lv
shiftByTy _ _ TRuntimeRep = TRuntimeRep
shiftByTy k c (TRepBoxed lv) = TRepBoxed (shiftByTy k c lv)
shiftByTy _ _ (TRepScalar sr) = TRepScalar sr
shiftByTy k c (TRepTuple rs) = TRepTuple (map (shiftByTy k c) rs)
shiftByTy k c (TRepSum rs) = TRepSum (map (shiftByTy k c) rs)
shiftByTy k c (TStatePrim s) = TStatePrim (shiftByTy k c s)
shiftByTy k c (TUnboxedTuple rs ts) = TUnboxedTuple (map (shiftByTy k c) rs) (map (shiftByTy k c) ts)
shiftByTy k c (TUnboxedSum rs ts) = TUnboxedSum (map (shiftByTy k c) rs) (map (shiftByTy k c) ts)
shiftByTy _ _ TMatchability = TMatchability
shiftByTy _ _ TMultiplicity = TMultiplicity
shiftByTy _ _ TMultOne = TMultOne
shiftByTy _ _ TMultMany = TMultMany
shiftByTy k c (TMultMul p q) = TMultMul (shiftByTy k c p) (shiftByTy k c q)
shiftByTy _ _ TSize = TSize
shiftByTy _ _ TExtSize = TExtSize
shiftByTy _ _ TSize0 = TSize0
shiftByTy k c (TSizeUp i) = TSizeUp (shiftByTy k c i)
shiftByTy k c (TSizeMax i j) = TSizeMax (shiftByTy k c i) (shiftByTy k c j)
shiftByTy k c (TSizeFin i) = TSizeFin (shiftByTy k c i)
shiftByTy _ _ TSizeInfty = TSizeInfty
shiftByTy k c (TSizeLt s i j) = TSizeLt s (shiftByTy k c i) (shiftByTy k c j)
shiftByTy k c (TSizeLe s i j) = TSizeLe s (shiftByTy k c i) (shiftByTy k c j)
shiftByTy k c (TSizeSub a b) = TSizeSub (shiftByTy k c a) (shiftByTy k c b)
shiftByTy k c (TDelayed s mf i fn) = TDelayed s (shiftByTy k c mf) (shiftByTy k c i) (shiftByTy k c fn)
shiftByTy k c (TSizeArr p b) = TSizeArr (shiftByTy k c p) (shiftByTy k c b)
shiftByTy k c (TVar x) = TVar (shiftVarBy k c x)
shiftByTy k c (TArr tm mf mp h1 h2 a b) = TArr tm (shiftByTy k c mf) (shiftByTy k c mp) (shiftByTy k c h1) (shiftByTy k c h2) (shiftByTy k c a) (shiftByTy k c b)
shiftByTy k c (TAll tm mf ka b) = TAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftByTy k (c + 1) b)
shiftByTy k c (TExists flag ka b) = TExists flag (shiftByKind k c ka) (shiftByTy k (c + 1) b)
shiftByTy k c (TPi tm vis mp a b) = TPi tm vis (shiftByTy k c mp) (shiftByTy k c a) (shiftByTy k (c + 1) b)
shiftByTy k c (TCoArr k1 k2 t1 t2 b) = TCoArr (shiftByKind k c k1) (shiftByKind k c k2) (shiftByTy k c t1) (shiftByTy k c t2) (shiftByTy k (c + 1) b)
shiftByTy k c (TCoArrR t1 t2 b) = TCoArrR (shiftByTy k c t1) (shiftByTy k c t2) (shiftByTy k (c + 1) b)
shiftByTy k c (THidden p) = THidden (shiftByE k c p)
shiftByTy k c (TFam f args) = TFam f (map (shiftByTy k c) args)
shiftByTy _ _ (TCon d) = TCon d
shiftByTy _ _ (TPrim p) = TPrim p
shiftByTy k c (TSolo a) = TSolo (shiftByTy k c a)
shiftByTy k c (TApp f a) = TApp (shiftByTy k c f) (shiftByTy k c a)
shiftByTy k c (TCast t kco) = TCast (shiftByTy k c t) (shiftByKCo k c kco)
shiftByTy k c (TCApp f co) = TCApp (shiftByTy k c f) (shiftByCo k c co)
shiftByTy k c (TPro d i ts fs) = TPro d i (map (shiftByTy k c) ts) (map (shiftByTy k c) fs)
shiftByTy k c (TTm e) = TTm (shiftByE k c e)

-- | Shift a kind coercion by @k@ binders at cutoff @c@.
shiftByKCo :: Int -> Int -> KCo -> KCo
shiftByKCo k c (KCoRefl kind) = KCoRefl (shiftByKind k c kind)
shiftByKCo k c (KCoSym kco) = KCoSym (shiftByKCo k c kco)
shiftByKCo k c (KCoTrans k1 k2) = KCoTrans (shiftByKCo k c k1) (shiftByKCo k c k2)
shiftByKCo k c (KCoTy co) = KCoTy (shiftByCo k c co)
shiftByKCo k c (KCoFunK cm k1 k2) = KCoFunK (shiftByCo k c cm) (shiftByKCo k c k1) (shiftByKCo k (c + 1) k2)
shiftByKCo k c (KCoCoFun e1 e2 kb) = KCoCoFun (shiftByCo k c e1) (shiftByCo k c e2) (shiftByKCo k (c + 1) kb)
shiftByKCo k c (KCoAllDom rco) = KCoAllDom (shiftByRCo k c rco)
shiftByKCo k c (KCoKind co) = KCoKind (shiftByCo k c co)

-- | Shift a nominal coercion by @k@ binders at cutoff @c@.
shiftByCo :: Int -> Int -> Co -> Co
shiftByCo k c (CoVar x) = CoVar (shiftVarBy k c x)
shiftByCo k c (CoRefl t) = CoRefl (shiftByTy k c t)
shiftByCo k c (CoSym co) = CoSym (shiftByCo k c co)
shiftByCo k c (CoTrans c1 c2) = CoTrans (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoFamily f i ts as) = CoFamily f i (map (shiftByTy k c) ts) (map (shiftByTy k c) as)
shiftByCo k c (CoFamilyCong f cs) = CoFamilyCong f (map (shiftByCo k c) cs)
shiftByCo k c (CoCon d ks) = CoCon d (map (shiftByCo k c) ks)
shiftByCo k c (CoApp c1 c2) = CoApp (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoAppE c1 c2) = CoAppE (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoCApp c0 c1 c2) = CoCApp (shiftByCo k c c0) (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoAppL co) = CoAppL (shiftByCo k c co)
shiftByCo k c (CoAppR co) = CoAppR (shiftByCo k c co)
shiftByCo k c (CoPro d i ts ks) = CoPro d i (map (shiftByTy k c) ts) (map (shiftByCo k c) ks)
shiftByCo k c (CoStep e e') = CoStep (shiftByE k c e) (shiftByE k c e')
shiftByCo k c (CoNth n co) = CoNth n (shiftByCo k c co)
shiftByCo k c (CoCaseR q i k1 k2 r s0 ks) = CoCaseR (shiftByTy k c q) (shiftByCo k c i) (shiftByCo k c k1) (shiftByCo k c k2) (shiftByCo k c r) (shiftByCo k c s0) (map (shiftByCo k c) ks)
shiftByCo k c (CoCase q r s0 ks) = CoCase (shiftByTy k c q) (shiftByCo k c r) (shiftByCo k c s0) (map (shiftByCo k c) ks)
shiftByCo k c (CoCall f ks) = CoCall (shiftByE k c f) (map (shiftByCo k c) ks)
shiftByCo k c (CoFunExt d f g p) = CoFunExt d (shiftByTy k c f) (shiftByTy k c g) (shiftByE k c p)
shiftByCo k c (CoFieldR j n xs kos es rco) = CoFieldR j n (map (shiftByTy k c) xs) (map (shiftByRArg k c) kos) (map (shiftByE k c) es) (shiftByRCo k c rco)
shiftByCo k c (CoCoArrL rco) = CoCoArrL (shiftByRCo k c rco)
shiftByCo k c (CoCoArrR rco) = CoCoArrR (shiftByRCo k c rco)
shiftByCo k c (CoKindDom kco) = CoKindDom (shiftByKCo k c kco)
shiftByCo k c (CoMultMul c1 c2) = CoMultMul (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSelMult co) = CoSelMult (shiftByCo k c co)
shiftByCo k c (CoSelMultR rco) = CoSelMultR (shiftByRCo k c rco)
shiftByCo k c (CoSizeUp co) = CoSizeUp (shiftByCo k c co)
shiftByCo k c (CoSizeUpDom co) = CoSizeUpDom (shiftByCo k c co)
shiftByCo k c (CoSizeMax c1 c2) = CoSizeMax (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeFin co) = CoSizeFin (shiftByCo k c co)
shiftByCo k c (CoSizeFinDom co) = CoSizeFinDom (shiftByCo k c co)
shiftByCo k c (CoSizeLt s c1 c2) = CoSizeLt s (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeLe s c1 c2) = CoSizeLe s (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeOrdL co) = CoSizeOrdL (shiftByCo k c co)
shiftByCo k c (CoSizeOrdR co) = CoSizeOrdR (shiftByCo k c co)
shiftByCo k c (CoSizeSub c1 c2) = CoSizeSub (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeSubL co) = CoSizeSubL (shiftByCo k c co)
shiftByCo k c (CoSizeSubR co) = CoSizeSubR (shiftByCo k c co)
shiftByCo k c (CoDelayed s c1 c2) = CoDelayed s (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoDelayedSize r) = CoDelayedSize (shiftByRCo k c r)
shiftByCo k c (CoDelayedFn r) = CoDelayedFn (shiftByRCo k c r)
shiftByCo k c (CoSizeArr c1 c2) = CoSizeArr (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoSizeArrDom r) = CoSizeArrDom (shiftByRCo k c r)
shiftByCo k c (CoSizeArrCod co) = CoSizeArrCod (shiftByCo k c co)
shiftByCo k c (CoArr tm mf cpi c1 c2) = CoArr tm (shiftByTy k c mf) (shiftByCo k c cpi) (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoAll tm mf ka co) = CoAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftByCo k (c + 1) co)
shiftByCo k c (CoAllD tm cm kco co) = CoAllD tm (shiftByCo k c cm) (shiftByKCo k c kco) (shiftByCo k (c + 1) co)
shiftByCo k c (CoExists flag co) = CoExists flag (shiftByCo k c co)
shiftByCo k c (CoPi tm vl vr mp a co) = CoPi tm vl vr (shiftByTy k c mp) (shiftByTy k c a) (shiftByCo k (c + 1) co)
shiftByCo k c (CoPiD tm vl vr cpi c1 c2) = CoPiD tm vl vr (shiftByCo k c cpi) (shiftByCo k c c1) (shiftByCo k (c + 1) c2)
shiftByCo k c (CoCoArr e1 e2 b) = CoCoArr (shiftByCo k c e1) (shiftByCo k c e2) (shiftByCo k (c + 1) b)
shiftByCo k c (CoPiDom co) = CoPiDom (shiftByCo k c co)
shiftByCo k c (CoDom co) = CoDom (shiftByCo k c co)
shiftByCo k c (CoCod co) = CoCod (shiftByCo k c co)
shiftByCo k c (CoInst co arg) = CoInst (shiftByCo k c co) (shiftByCo k c arg)
shiftByCo k c (CoInstR co arg) = CoInstR (shiftByCo k c co) (shiftByCo k c arg)
shiftByCo k c (CoCoInst co c1 c2) = CoCoInst (shiftByCo k c co) (shiftByCo k c c1) (shiftByCo k c c2)
shiftByCo k c (CoGReflFun t kco) = CoGReflFun (shiftByTy k c t) (shiftByKCo k c kco)
shiftByCo k c (CoGRefl t co) = CoGRefl (shiftByTy k c t) (shiftByCo k c co)
shiftByCo k c (CoLam tm mp ca cb) = CoLam tm (shiftByTy k c mp) (shiftByCo k c ca) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoLamR tm vl vr mp ca cb) = CoLamR tm vl vr (shiftByTy k c mp) (shiftByCo k c ca) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoTLam tm kco cb) = CoTLam tm (shiftByKCo k c kco) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoCoLam e1 e2 cb) = CoCoLam (shiftByCo k c e1) (shiftByCo k c e2) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoFix ca cb) = CoFix (shiftByCo k c ca) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoLet mp ca ce cb) = CoLet (shiftByTy k c mp) (shiftByCo k c ca) (shiftByCo k c ce) (shiftByCo k (c + 1) cb)
shiftByCo k c (CoTypeHead s co) = CoTypeHead s (shiftByCo k c co)
shiftByCo k c (CoTypeHeadRep co) = CoTypeHeadRep (shiftByCo k c co)
shiftByCo k c (CoRepBoxed co) = CoRepBoxed (shiftByCo k c co)
shiftByCo k c (CoRepBoxedLev co) = CoRepBoxedLev (shiftByCo k c co)
shiftByCo k c (CoRepTuple cs) = CoRepTuple (map (shiftByCo k c) cs)
shiftByCo k c (CoRepTupleNth n co) = CoRepTupleNth n (shiftByCo k c co)
shiftByCo k c (CoRepSum cs) = CoRepSum (map (shiftByCo k c) cs)
shiftByCo k c (CoRepSumNth n co) = CoRepSumNth n (shiftByCo k c co)
shiftByCo k c (CoStatePrim co) = CoStatePrim (shiftByCo k c co)
shiftByCo k c (CoStatePrimDom co) = CoStatePrimDom (shiftByCo k c co)
shiftByCo k c (CoUTuple crs cts) = CoUTuple (map (shiftByCo k c) crs) (map (shiftByCo k c) cts)
shiftByCo k c (CoUTupleRepNth n co) = CoUTupleRepNth n (shiftByCo k c co)
shiftByCo k c (CoUTupleElemNth n co) = CoUTupleElemNth n (shiftByCo k c co)
shiftByCo k c (CoUSum crs cts) = CoUSum (map (shiftByCo k c) crs) (map (shiftByCo k c) cts)
shiftByCo k c (CoUSumRepNth n co) = CoUSumRepNth n (shiftByCo k c co)
shiftByCo k c (CoUSumElemNth n co) = CoUSumElemNth n (shiftByCo k c co)
shiftByCo k c (CoAbsurd dr c1 c2) = CoAbsurd (shiftByCo k c dr) (shiftByCo k c c1) (shiftByCo k c c2)

-- | Shift a representational coercion by @k@ binders at cutoff @c@.
shiftByRCo :: Int -> Int -> RCo -> RCo
shiftByRCo k c (RCoVar x) = RCoVar (shiftVarBy k c x)
shiftByRCo k c (RCoRefl t) = RCoRefl (shiftByTy k c t)
shiftByRCo k c (RCoSym r) = RCoSym (shiftByRCo k c r)
shiftByRCo k c (RCoTrans r1 r2) = RCoTrans (shiftByRCo k c r1) (shiftByRCo k c r2)
shiftByRCo k c (RCoSub co) = RCoSub (shiftByCo k c co)
shiftByRCo k c (RCoNew d ts) = RCoNew d (map (shiftByTy k c) ts)
shiftByRCo k c (RCoArr tm mf cpi r1 r2) = RCoArr tm (shiftByTy k c mf) (shiftByCo k c cpi) (shiftByRCo k c r1) (shiftByRCo k c r2)
shiftByRCo k c (RCoAll tm mf ka r) = RCoAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftByRCo k (c + 1) r)
shiftByRCo k c (RCoAllD tm cm kco r) = RCoAllD tm (shiftByCo k c cm) (shiftByKCo k c kco) (shiftByRCo k (c + 1) r)
shiftByRCo k c (RCoReplay a b orig cur) = RCoReplay (shiftByTy k c a) (shiftByTy k c b) (shiftByE k c orig) (shiftByE k c cur)
shiftByRCo k c (RCoPackPush l r p co) = RCoPackPush (shiftByTy k c l) (shiftByTy k c r) (shiftByE k c p) (shiftByRCo k c co)
shiftByRCo k c (RCoExists flag r) = RCoExists flag (shiftByRCo k c r)
shiftByRCo k c (RCoPi tm vl vr mp a r) = RCoPi tm vl vr (shiftByTy k c mp) (shiftByTy k c a) (shiftByRCo k (c + 1) r)
shiftByRCo k c (RCoPiD tm vl vr cpi c1 r2) = RCoPiD tm vl vr (shiftByCo k c cpi) (shiftByCo k c c1) (shiftByRCo k (c + 1) r2)
shiftByRCo k c (RCoCon d rargs) = RCoCon d (map (shiftByRArg k c) rargs)
shiftByRCo k c (RCoApp r co) = RCoApp (shiftByRCo k c r) (shiftByCo k c co)
shiftByRCo k c (RCoDom r) = RCoDom (shiftByRCo k c r)
shiftByRCo k c (RCoCod r) = RCoCod (shiftByRCo k c r)
shiftByRCo k c (RCoInst r t) = RCoInst (shiftByRCo k c r) (shiftByTy k c t)
shiftByRCo k c (RCoInstK r t) = RCoInstK (shiftByRCo k c r) (shiftByTy k c t)
shiftByRCo k c (RCoInstArr r t) = RCoInstArr (shiftByRCo k c r) (shiftByTy k c t)
shiftByRCo k c (RCoPiDom r) = RCoPiDom (shiftByRCo k c r)
shiftByRCo k c (RCoFunDom r) = RCoFunDom (shiftByRCo k c r)
shiftByRCo k c (RCoRCoArrL r) = RCoRCoArrL (shiftByRCo k c r)
shiftByRCo k c (RCoRCoArrR r) = RCoRCoArrR (shiftByRCo k c r)
shiftByRCo k c (RCoInstR r e) = RCoInstR (shiftByRCo k c r) (shiftByE k c e)
shiftByRCo k c (RCoFunInst r e) = RCoFunInst (shiftByRCo k c r) (shiftByE k c e)
shiftByRCo k c (RCoCoInst r co) = RCoCoInst (shiftByRCo k c r) (shiftByCo k c co)
shiftByRCo k c (RCoRCoInst r co) = RCoRCoInst (shiftByRCo k c r) (shiftByRCo k c co)
shiftByRCo k c (RCoField j n xs kos es r) = RCoField j n (map (shiftByTy k c) xs) (map (shiftByRArg k c) kos) (map (shiftByE k c) es) (shiftByRCo k c r)
shiftByRCo k c (RCoSizeArr co r) = RCoSizeArr (shiftByCo k c co) (shiftByRCo k c r)
shiftByRCo k c (RCoSizeArrCod r) = RCoSizeArrCod (shiftByRCo k c r)
shiftByRCo k c (RCoUTuple rs rcs) = RCoUTuple (map (shiftByTy k c) rs) (map (shiftByRCo k c) rcs)
shiftByRCo k c (RCoUTupleElem n r) = RCoUTupleElem n (shiftByRCo k c r)
shiftByRCo k c (RCoUSum rs rcs) = RCoUSum (map (shiftByTy k c) rs) (map (shiftByRCo k c) rcs)
shiftByRCo k c (RCoUSumElem n r) = RCoUSumElem n (shiftByRCo k c r)
shiftByRCo k c (RCoSoloField r) = RCoSoloField (shiftByRCo k c r)

-- | Shift a representational argument by @k@ binders at cutoff @c@.
shiftByRArg :: Int -> Int -> RArg -> RArg
shiftByRArg k c (RANom co) = RANom (shiftByCo k c co)
shiftByRArg k c (RARep r) = RARep (shiftByRCo k c r)
shiftByRArg k c (RAPhant t1 t2) = RAPhant (shiftByTy k c t1) (shiftByTy k c t2)
shiftByRArg k c (RASizeOrd ev) = RASizeOrd (shiftBySizeOrdEv k c ev)
shiftByRArg k c (RASizeSub ev) = RASizeSub (shiftBySizeSubEv k c ev)

-- | Shift zero-bit size ordering evidence by @k@ binders at cutoff @c@.
shiftBySizeOrdEv :: Int -> Int -> SizeOrdEv -> SizeOrdEv
shiftBySizeOrdEv k c (SOrdVar x) = SOrdVar (shiftVarBy k c x)
shiftBySizeOrdEv k c (SOrdCast ev c1 c2) = SOrdCast (shiftBySizeOrdEv k c ev) (shiftByCo k c c1) (shiftByCo k c c2)
shiftBySizeOrdEv k c (SOrdReflLe s t) = SOrdReflLe s (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdZeroLe t) = SOrdZeroLe (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdUpLt t) = SOrdUpLt (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdTransLe s e1 e2) = SOrdTransLe s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdTransLt s e1 e2) = SOrdTransLt s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdTransLtLe s e1 e2) = SOrdTransLtLe s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdTransLeLt s e1 e2) = SOrdTransLeLt s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdLtToLe e1) = SOrdLtToLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdUpMonoLe e1) = SOrdUpMonoLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdUpMonoLt e1) = SOrdUpMonoLt (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdLtUp e1) = SOrdLtUp (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdUpLe e1) = SOrdUpLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdMaxL t1 t2) = SOrdMaxL (shiftByTy k c t1) (shiftByTy k c t2)
shiftBySizeOrdEv k c (SOrdMaxR t1 t2) = SOrdMaxR (shiftByTy k c t1) (shiftByTy k c t2)
shiftBySizeOrdEv k c (SOrdMaxLubLe e1 e2) = SOrdMaxLubLe (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdMaxLubLt s e1 e2) = SOrdMaxLubLt s (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)
shiftBySizeOrdEv k c (SOrdFinInf t) = SOrdFinInf (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdLeInf t) = SOrdLeInf (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdExtZeroLe t) = SOrdExtZeroLe (shiftByTy k c t)
shiftBySizeOrdEv k c (SOrdFinMonoLe e1) = SOrdFinMonoLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdFinUnpackLe e1) = SOrdFinUnpackLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdFinLt e1) = SOrdFinLt (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdFinUnpackLt e1) = SOrdFinUnpackLt (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtLtToLe e1) = SOrdExtLtToLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtUpLe e1) = SOrdExtUpLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtLtToUpLe e1) = SOrdExtLtToUpLe (shiftBySizeOrdEv k c e1)
shiftBySizeOrdEv k c (SOrdExtMaxLubLe e1 e2) = SOrdExtMaxLubLe (shiftBySizeOrdEv k c e1) (shiftBySizeOrdEv k c e2)

-- | Shift zero-bit size subtyping evidence by @k@ binders at cutoff @c@.
shiftBySizeSubEv :: Int -> Int -> SizeSubEv -> SizeSubEv
shiftBySizeSubEv k c (SSubVar x) = SSubVar (shiftVarBy k c x)
shiftBySizeSubEv k c (SubCast ev co) = SubCast (shiftBySizeSubEv k c ev) (shiftByCo k c co)
shiftBySizeSubEv k c (SubRefl t) = SubRefl (shiftByTy k c t)
shiftBySizeSubEv k c (SubTrans e1 e2) = SubTrans (shiftBySizeSubEv k c e1) (shiftBySizeSubEv k c e2)
shiftBySizeSubEv k c (SubFun tm mf mp e1 e2) = SubFun tm (shiftByTy k c mf) (shiftByTy k c mp) (shiftBySizeSubEv k c e1) (shiftBySizeSubEv k c e2)
shiftBySizeSubEv k c (SubDelay s i j fn1 fn2 ordEv subEv) =
    SubDelay s (shiftByTy k c i) (shiftByTy k c j) (shiftByTy k c fn1) (shiftByTy k c fn2) (shiftBySizeOrdEv k c ordEv) (shiftBySizeSubEv k (c + 2) subEv)
shiftBySizeSubEv k c (SubCov s d pre post i j ordEv) =
    SubCov s d (map (shiftByTy k c) pre) (map (shiftByTy k c) post) (shiftByTy k c i) (shiftByTy k c j) (shiftBySizeOrdEv k c ordEv)
shiftBySizeSubEv k c (SubContra s d pre post i j ordEv) =
    SubContra s d (map (shiftByTy k c) pre) (map (shiftByTy k c) post) (shiftByTy k c i) (shiftByTy k c j) (shiftBySizeOrdEv k c ordEv)

-- | Shift a coinductive closing slot plan by @k@ binders at cutoff @c@.
shiftByCloseCoSlot :: Int -> Int -> CloseCoSlot -> CloseCoSlot
shiftByCloseCoSlot _ _ CCSlotFresh = CCSlotFresh
shiftByCloseCoSlot k c (CCSlotClose tgt) = CCSlotClose (shiftByCloseCoTarget k c tgt)

-- | Shift a coinductive closing target by @k@ binders at cutoff @c@.
shiftByCloseCoTarget :: Int -> Int -> CloseCoTarget -> CloseCoTarget
shiftByCloseCoTarget k c (CCTCon d pre post plans) =
    CCTCon d (map (shiftByTy k c) pre) (map (shiftByTy k c) post) (map (map (shiftByCloseCoSlot k c)) plans)
shiftByCloseCoTarget k c (CCTDelay mf fn) = CCTDelay (shiftByTy k c mf) (shiftByTy k c fn)
shiftByCloseCoTarget k c (CCTArr tm mf mp a tgt) =
    CCTArr tm (shiftByTy k c mf) (shiftByTy k c mp) (shiftByTy k c a) (shiftByCloseCoTarget k c tgt)

-- | Shift a directed sub-multiplicity witness by @k@ binders at cutoff @c@.
shiftBySubMultCo :: Int -> Int -> SubMultCo -> SubMultCo
shiftBySubMultCo k c (SMCoRefl t) = SMCoRefl (shiftByTy k c t)
shiftBySubMultCo k c (SMCoOne tm mf w ha hb a b) = SMCoOne tm (shiftByTy k c mf) (shiftByTy k c w) (shiftByTy k c ha) (shiftByTy k c hb) (shiftByTy k c a) (shiftByTy k c b)
shiftBySubMultCo k c (SMCoArr tm mf mp ha hb sc1 sc2) = SMCoArr tm (shiftByTy k c mf) (shiftByTy k c mp) (shiftByTy k c ha) (shiftByTy k c hb) (shiftBySubMultCo k c sc1) (shiftBySubMultCo k c sc2)
shiftBySubMultCo k c (SMCoAll tm mf ka sc) = SMCoAll tm (shiftByTy k c mf) (shiftByKind k c ka) (shiftBySubMultCo k (c + 1) sc)
shiftBySubMultCo k c (SMCoPi tm vis mp a sc) = SMCoPi tm vis (shiftByTy k c mp) (shiftByTy k c a) (shiftBySubMultCo k (c + 1) sc)
shiftBySubMultCo k c (SMCoTrans sc1 sc2) = SMCoTrans (shiftBySubMultCo k c sc1) (shiftBySubMultCo k c sc2)

-- | Shift an expression by @k@ binders at cutoff @c@.
shiftByE :: Int -> Int -> Expr -> Expr
shiftByE _ _ (EMatch m) = EMatch m
shiftByE _ _ EMultOne = EMultOne
shiftByE _ _ EMultMany = EMultMany
shiftByE k c (EMultMul e1 e2) = EMultMul (shiftByE k c e1) (shiftByE k c e2)
shiftByE _ _ ESize0 = ESize0
shiftByE k c (ESizeUp e) = ESizeUp (shiftByE k c e)
shiftByE k c (ESizeMax e1 e2) = ESizeMax (shiftByE k c e1) (shiftByE k c e2)
shiftByE k c (ESizeFin e) = ESizeFin (shiftByE k c e)
shiftByE _ _ ESizeInfty = ESizeInfty
shiftByE k c (EVar x) = EVar (shiftVarBy k c x)
shiftByE k c (ELam tm mp a b) = ELam tm (shiftByTy k c mp) (shiftByTy k c a) (shiftByE k (c + 1) b)
shiftByE k c (ELamR tm vis mp a b) = ELamR tm vis (shiftByTy k c mp) (shiftByTy k c a) (shiftByE k (c + 1) b)
shiftByE k c (EApp f e) = EApp (shiftByE k c f) (shiftByE k c e)
shiftByE k c (ETLam tm ka b) = ETLam tm (shiftByKind k c ka) (shiftByE k (c + 1) b)
shiftByE k c (ETApp e t) = ETApp (shiftByE k c e) (shiftByTy k c t)
shiftByE k c (ECoLam t1 t2 b) = ECoLam (shiftByTy k c t1) (shiftByTy k c t2) (shiftByE k (c + 1) b)
shiftByE k c (ECoLamR t1 t2 b) = ECoLamR (shiftByTy k c t1) (shiftByTy k c t2) (shiftByE k (c + 1) b)
shiftByE k c (EPack ty w e) = EPack (shiftByTy k c ty) (shiftByTy k c w) (shiftByE k c e)
shiftByE k c (EUnpack q t p r body) = EUnpack (shiftByTy k c q) (shiftByTy k c t) (shiftByE k c p) (shiftByTy k c r) (shiftByE k (c + 2) body)
shiftByE k c (EObservedField t p q) = EObservedField (shiftByTy k c t) (shiftByE k c p) (shiftByE k c q)
shiftByE k c (EPrivateField t p q) = EPrivateField (shiftByTy k c t) (shiftByE k c p) (shiftByE k c q)
shiftByE k c (EObservedCase t p e r arms) = EObservedCase (shiftByTy k c t) (shiftByE k c p) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k (c + 2)) arms)
shiftByE k c (EUnpackNested t e r arms) = EUnpackNested (shiftByTy k c t) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k (c + 2)) arms)
shiftByE k c (EUnpackCase t e r arms) = EUnpackCase (shiftByTy k c t) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k (c + 1)) arms)
shiftByE k c (EUnpackPack q ty w e body) = EUnpackPack (shiftByTy k c q) (shiftByTy k c ty) (shiftByTy k c w) (shiftByE k c e) (shiftByE k (c + 2) body)
shiftByE k c (ECoApp e co) = ECoApp (shiftByE k c e) (shiftByCo k c co)
shiftByE k c (ECoAppR e co) = ECoAppR (shiftByE k c e) (shiftByRCo k c co)
shiftByE k c (ECast e co) = ECast (shiftByE k c e) (shiftByCo k c co)
shiftByE k c (ECastR e r) = ECastR (shiftByE k c e) (shiftByRCo k c r)
shiftByE k c (ESubMult e sc) = ESubMult (shiftByE k c e) (shiftBySubMultCo k c sc)
shiftByE k c (ESizeOrdLam p b) = ESizeOrdLam (shiftByTy k c p) (shiftByE k (c + 1) b)
shiftByE k c (ESizeSubLam a b body) = ESizeSubLam (shiftByTy k c a) (shiftByTy k c b) (shiftByE k (c + 1) body)
shiftByE k c (ESizeOrdApp f ev) = ESizeOrdApp (shiftByE k c f) (shiftBySizeOrdEv k c ev)
shiftByE k c (ESizeSubApp f ev) = ESizeSubApp (shiftByE k c f) (shiftBySizeSubEv k c ev)
shiftByE k c (EDelay s i fn e) = EDelay s (shiftByTy k c i) (shiftByTy k c fn) (shiftByE k c e)
shiftByE k c (EForce j ev e) = EForce (shiftByTy k c j) (shiftBySizeOrdEv k c ev) (shiftByE k c e)
shiftByE k c (ECoerceSize e ev) = ECoerceSize (shiftByE k c e) (shiftBySizeSubEv k c ev)
shiftByE k c (ECloseCo tgt body) = ECloseCo (shiftByCloseCoTarget k c tgt) (shiftByE k (c + 1) body)
shiftByE k c (ECon d i ts ord xs kos es) = ECon d i (map (shiftByTy k c) ts) ord (map (shiftByTy k c) xs) (map (shiftByRArg k c) kos) (map (shiftByE k c) es)
shiftByE k c (ECaseMatch e r m u) = ECaseMatch (shiftByE k c e) (shiftByTy k c r) (shiftByE k c m) (shiftByE k c u)
shiftByE k c (EIntAdd w a b) = EIntAdd w (shiftByE k c a) (shiftByE k c b)
shiftByE k c (EPrimOp1 w op a) = EPrimOp1 w op (shiftByE k c a)
shiftByE k c (EPrimOp2 w op a b) = EPrimOp2 w op (shiftByE k c a) (shiftByE k c b)
shiftByE k c (EUTuple rs ts es) = EUTuple (map (shiftByTy k c) rs) (map (shiftByTy k c) ts) (map (shiftByE k c) es)
shiftByE k c (ECaseUTuple e r arm) = ECaseUTuple (shiftByE k c e) (shiftByTy k c r) (shiftByE k c arm)
shiftByE k c (EUSum rs ts i e) = EUSum (map (shiftByTy k c) rs) (map (shiftByTy k c) ts) i (shiftByE k c e)
shiftByE k c (ECaseUSum e r arms) = ECaseUSum (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k c) arms)
shiftByE k c (ESolo e) = ESolo (shiftByE k c e)
shiftByE k c (ECaseSolo p arm) = ECaseSolo (shiftByE k c p) (shiftByE k c arm)
shiftByE k c (ECaseLit e r keys alts def) = ECaseLit (shiftByE k c e) (shiftByTy k c r) keys (map (shiftByE k (c + 1)) alts) (shiftByE k (c + 1) def)
shiftByE k c (ECase q e r alts) = ECase (shiftByTy k c q) (shiftByE k c e) (shiftByTy k c r) (map (shiftByE k c) alts)
shiftByE k c (ECaseR q i e co r alts) = ECaseR (shiftByTy k c q) (shiftByTy k c i) (shiftByE k c e) (shiftByCo k c co) (shiftByTy k c r) (map (shiftByE k c) alts)
shiftByE k c (ELet mp a e b) = ELet (shiftByTy k c mp) (shiftByTy k c a) (shiftByE k c e) (shiftByE k (c + 1) b)
shiftByE _ _ (ELit l) = ELit l
shiftByE k c (EFix a e) = EFix (shiftByTy k c a) (shiftByE k (c + 1) e)
shiftByE k c (ETy t) = ETy (shiftByTy k c t)
shiftByE k c (EAbsurd r co) = EAbsurd (shiftByTy k c r) (shiftByCo k c co)

-- | Chain a non-empty list of nominal coercions with 'CoTrans'.
chainTrans :: [Co] -> Co
chainTrans = foldr1 CoTrans

-- | Apply curried 'ELamR Specified' abstractions to arguments in outer scope.
wrapAppLams :: [(Ty, Expr)] -> Expr -> Expr
wrapAppLams [] body = body
wrapAppLams deps body =
    let lam = foldr (\(t, _) acc -> ELamR ModeP Specified TMultMany t acc) body deps
     in foldl EApp lam (map snd deps)

-- | Take @n@ deterministic kernel steps from an expression and return their chain coercion.
betaChain :: Sig -> Expr -> Int -> Maybe (Co, Expr)
betaChain _ e 0 = Just (CoRefl (reflect e), e)
betaChain sig e n = do
    e1 <- stepExpr sig e
    let c1 = CoStep e e1
    if n == 1
        then Just (c1, e1)
        else do
            (c2, e2) <- betaChain sig e1 (n - 1)
            Just (CoTrans c1 c2, e2)

-- | One application frame in a kernel expression spine.
data AppFrame
    = AFApp Expr
    | AFTApp Ty
    | AFCoApp Co
    | AFCoAppR RCo

-- | Split an expression into its head and application frames from left to right.
splitAppSpine :: Expr -> (Expr, [AppFrame])
splitAppSpine = go []
  where
    go acc (EApp f a) = go (AFApp a : acc) f
    go acc (ETApp f t) = go (AFTApp t : acc) f
    go acc (ECoApp f c) = go (AFCoApp c : acc) f
    go acc (ECoAppR f rc) = go (AFCoAppR rc : acc) f
    go acc h = (h, acc)

-- | Rebuild an expression from its head and application frames.
rebuildAppSpine :: Expr -> [AppFrame] -> Expr
rebuildAppSpine = foldl step
  where
    step f (AFApp a) = EApp f a
    step f (AFTApp t) = ETApp f t
    step f (AFCoApp c) = ECoApp f c
    step f (AFCoAppR rc) = ECoAppR f rc

-- | Shift every variable in an application frame up by one.
shiftFrameOne :: AppFrame -> AppFrame
shiftFrameOne (AFApp a) = AFApp (shiftE Zero a)
shiftFrameOne (AFTApp t) = AFTApp (shiftTy Zero t)
shiftFrameOne (AFCoApp c) = AFCoApp (shiftCo Zero c)
shiftFrameOne (AFCoAppR rc) = AFCoAppR (shiftRCo Zero rc)

{- | Whether a stored transparent body has a 'withSharedWrapper' beta-redex
spine whose unfolding via 'stepExpr' would destroy DAG sharing.
-}
hasSharedWrapperSpine :: Expr -> Bool
hasSharedWrapperSpine (EFix _ b) = hasSharedWrapperSpine b
hasSharedWrapperSpine ELet{} = True
hasSharedWrapperSpine e = go False e
  where
    go sawCo (EApp f _) = go sawCo f
    go _ (ECoApp f _) = go True f
    go True ELamR{} = True
    go True ECoLam{} = True
    go _ _ = False

{- | Reduce an expression to weak-head normal form up to @n@ steps, returning
the step chain and resulting expression.
-}
whnfCo :: Sig -> Int -> Expr -> (Maybe Co, Expr)
whnfCo sig fuel expr =
    let (steps, result, _) = whnfCoWith (const Nothing) sig fuel expr
     in (steps, result)

{- | Return the ordinary weak head and the first proof at a head-step prefix.
See Note [Result casts on an application].
-}
whnfCoWith :: (Expr -> Maybe Co) -> Sig -> Int -> Expr -> (Maybe Co, Expr, Maybe Co)
whnfCoWith prove sig = go Nothing
  where
    go steps fuel expr =
        let here = append steps <$> prove expr
         in case if fuel > 0 then stepExpr sig expr else Nothing of
                Nothing -> (steps, expr, here)
                Just next ->
                    let acc = Just (append steps (CoStep expr next))
                        (final, result, later) = go acc (fuel - 1) next
                     in (final, result, here <|> later)
    append Nothing co = co
    append (Just before) co = CoTrans before co

{- Note [Result casts on an application]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A source equation can cast a callback's result at its arrow, then apply
the callback. Its checked endpoint can instead apply the callback and
cast the result. Require the exact callback, argument and result cast.
The arrow's domain and multiplicity must be reflexive.

Instantiate a reflexive dependent telescope with the result-type proof
and the callback cast. Project the equality of applications from its
coercion-arrow result. The ordinary kernel checks every step.

Weak-head reduction can move an arrow cast through a lambda and insert
representational casts. Try the same nominal proof on the earlier
head-step prefixes and the original opposite endpoint. Use the existing
head-step bound and keep its ordinary result for all other comparisons.
-}

-- | Compare the same application through a nominal result-only arrow cast.
checkedCodomainApplication :: Ty -> Ty -> Maybe Co
checkedCodomainApplication
    (TTm (EApp (ECast f arrowCo) x))
    (TTm (ECast (EApp g y) resultCo))
        | f == g
        , x == y
        , unreflect (reflect f) == f = do
            (tm, flag, mult, domain) <- case arrowCo of
                CoArr tm flag (CoRefl mult) (CoRefl domain) c
                    | c == resultCo -> Just (tm, flag, mult, domain)
                CoSym (CoArr tm flag (CoRefl mult) (CoRefl domain) (CoSym c))
                    | c == resultCo -> Just (tm, flag, mult, domain)
                _ -> Nothing
            -- The type and retained argument binders put h at 0 and r at 1.
            -- The coercion-arrow payload adds one more binder.
            let functionType = tArrLifted tm (shiftTy Zero flag) (shiftTy Zero mult) (shiftTy Zero domain) (TVar Zero)
                applied = TTm (EApp (EVar Zero) (shiftEN 2 x))
                marker = TCoArr (kVal (TVar (Succ Zero))) (kVal (TVar (Succ Zero))) applied applied (TVar (Succ (Succ Zero)))
                witness = TAll ModeP unmatchableTy kType (TPi ModeP Specified TMultMany functionType marker)
                result = CoInst (CoRefl witness) resultCo
                fArg = CoGRefl (reflect f) arrowCo
                appCo = CoCoArrL (RCoSub (CoInstR result fArg))
            pure (CoTrans (CoSym appCo) (CoGRefl (reflect (EApp f x)) resultCo))
checkedCodomainApplication _ _ = Nothing

-- | Bridge two identical 'ECon' applications that differ only in nominal 'SEq' coercion arguments or pushed representational casts.
bridgeConCoProofs :: Sig -> Int -> Ty -> Ty -> Maybe Co
bridgeConCoProofs sig proxyD (TTm eL@(ECastR (ECon d1 j1 _ ord1 xs1 kos1 es1) rco)) r@(TTm (ECon d2 j2 ts2 ord2 _ _ _))
    | d1 == d2 && j1 == j2 && ord1 == ord2 =
        let e' =
                ECon
                    d1
                    j1
                    ts2
                    ord1
                    (pushXsOrdR ord1 j1 rco xs1 Zero xs1 kos1 es1)
                    (pushKosOrdR ord1 j1 rco xs1 Zero kos1 es1 kos1 es1)
                    (pushEsOrdR ord1 j1 rco xs1 Zero kos1 es1 kos1 es1)
            stepCo = CoStep eL e'
         in if TTm e' == r
                then Just stepCo
                else CoTrans stepCo <$> bridgeConCoProofs sig proxyD (TTm e') r
bridgeConCoProofs sig proxyD l@(TTm ECon{}) r@(TTm (ECastR ECon{} _)) =
    CoSym <$> bridgeConCoProofs sig proxyD r l
bridgeConCoProofs sig proxyD (TTm (ECon d1 j1 ts1 ord1 xs1 kos1 es1)) (TTm (ECon d2 j2 ts2 ord2 xs2 kos2 es2))
    | d1 == d2
    , j1 == j2
    , ts1 == ts2
    , ord1 == ord2
    , xs1 == xs2
    , es1 == es2
    , kos1 /= kos2
    , length kos1 == length kos2 = do
        (ks, cs) <- case nthNat d1 sig of
            Just (MkDecl ks0 cs0) -> Just (ks0, cs0)
            Just (MkCoDecl ks0 cs0) -> Just (ks0, cs0)
            _ -> Nothing
        guard (length ts1 == length ks)
        MkCon slots <- nthNat j1 cs
        (m, revBinders, revPlan) <- walkSlots 0 (map ArgTy (revTys ts1)) slots xs1 kos1 kos2 es1 [] []
        guard (m > 0)
        let binders = reverse revBinders
            kosAbs =
                [ case item of
                    Left idx -> RANom (CoVar (nat (m - 1 - idx)))
                    Right k -> shiftByRArg m 0 k
                | item <- reverse revPlan
                ]
            tsS = map (shiftByTy m 0) ts1
            xsS = map (shiftByTy m 0) xs1
            esS = map (shiftByE m 0) es1
            resTy = tConApp d1 tsS
            bodyTy = TTm (ECon d1 j1 tsS ord1 xsS kosAbs esS)
            proxyAll = foldr (\(k1, k2, l0, r0, _, _) acc -> TCoArr k1 k2 l0 r0 acc) (tConApp (nat proxyD) [resTy, bodyTy]) binders
        pure (CoNth (Succ Zero) (foldl (\acc (_, _, _, _, cL, cR) -> CoCoInst acc cL cR) (CoRefl proxyAll) binders))
  where
    nthNat Zero (x : _) = Just x
    nthNat (Succ n) (_ : xs) = nthNat n xs
    nthNat _ [] = Nothing
    walkSlots depth _ [] [] [] [] [] revBs revPlan = Just (depth, revBs, revPlan)
    walkSlots depth accEnv (SEx _ : ss) (x : xs) ks1 ks2 es revBs revPlan =
        walkSlots depth (ArgTy (shiftByTy depth 0 x) : accEnv) ss xs ks1 ks2 es revBs revPlan
    walkSlots depth accEnv (SEq k1 k2 (MkEqn l0 r0) : ss) xs (k1'@(RANom c1) : ks1) (RANom c2 : ks2) es revBs revPlan
        | c1 == c2 =
            walkSlots depth (ArgCo (shiftByCo depth 0 c1) : accEnv) ss xs ks1 ks2 es revBs (Right k1' : revPlan)
        | otherwise =
            let k1Inst = substParamsKindD Zero accEnv k1
                k2Inst = substParamsKindD Zero accEnv k2
                lInst = substParamsD Zero accEnv l0
                rInst = substParamsD Zero accEnv r0
                accEnv' = ArgCo (CoVar Zero) : shiftArgs Zero accEnv
             in walkSlots (depth + 1) accEnv' ss xs ks1 ks2 es ((k1Inst, k2Inst, lInst, rInst, c1, c2) : revBs) (Left depth : revPlan)
    walkSlots depth accEnv (SEqR _ : ss) xs (k1@(RARep _) : ks1) (k2@(RARep _) : ks2) es revBs revPlan
        | k1 == k2 = walkSlots depth accEnv ss xs ks1 ks2 es revBs (Right k1 : revPlan)
    walkSlots depth accEnv (SPrimField _ : ss) xs ks1 ks2 (_ : es) revBs revPlan =
        walkSlots depth accEnv ss xs ks1 ks2 es revBs revPlan
    walkSlots depth accEnv (SSizeOrd{} : ss) xs (k1@(RASizeOrd _) : ks1) (k2@(RASizeOrd _) : ks2) es revBs revPlan
        | k1 == k2 = walkSlots depth accEnv ss xs ks1 ks2 es revBs (Right k1 : revPlan)
    walkSlots depth accEnv (SField _ _ : ss) xs ks1 ks2 (e : es) revBs revPlan =
        walkSlots depth (ArgTy (shiftByTy depth 0 (reflect e)) : accEnv) ss xs ks1 ks2 es revBs revPlan
    walkSlots _ _ _ _ _ _ _ _ _ = Nothing
bridgeConCoProofs _ _ _ _ = Nothing

{- | Compare equal call heads before reducing their arguments independently.
All evidence consists of ordinary congruences and checked kernel steps.
-}
joinCall :: Sig -> Ty -> Ty -> Maybe Co
joinCall = joinCallWith Nothing

-- | Variant of 'joinCall' that can also bridge cast-proof and nominal GADT coercion differences.
joinCallWith :: Maybe Int -> Sig -> Ty -> Ty -> Maybe Co
joinCallWith mProxyD sig = go fuel True
  where
    go n leftFirst l r
        | l == r = Just (CoRefl l)
        | n <= 0 = Nothing
        | otherwise = case (l, r) of
            (TPro d j ts fs, TPro d' j' us gs)
                | d == d' && j == j' && ts == us ->
                    CoPro d j ts <$> fields fs gs
            (TTm le, TTm re)
                | (f, xs@(_ : _)) <- spine le []
                , (g, ys) <- spine re []
                , length xs == length ys && f == g ->
                    CoCall f <$> fields (map argTy xs) (map argTy ys)
            (TTm le, TTm re) ->
                let left = Left <$> stepExpr sig le
                    right = Right <$> stepExpr sig re
                 in case if leftFirst then left <|> right else right <|> left of
                        Just (Left e) -> stepLeft le e
                        Just (Right e) -> stepRight re e
                        Nothing -> bridgeCastTy l r <|> (mProxyD >>= \pd -> bridgeConCoProofs sig pd l r)
            (TTm le, _) -> stepExpr sig le >>= stepLeft le
            (_, TTm re) -> stepExpr sig re >>= stepRight re
            _
                | IsConSpine d ts <- tConSpine l
                , IsConSpine j us <- tConSpine r
                , d == j ->
                    CoCon d <$> fields ts us
            _ -> bridgeCastTy l r <|> (mProxyD >>= \pd -> bridgeConCoProofs sig pd l r)
      where
        fields ts us
            | length ts == length us = zipWithM (go (n - 1) True) ts us
            | otherwise = Nothing
        stepLeft e e' = do
            c <- go (n - 1) False (reflect e') r
            pure (prepend (CoStep e e') c)
        stepRight e e' = do
            c <- go (n - 1) True l (reflect e')
            pure (append c (CoSym (CoStep e e')))
    spine (EApp f x) xs = spine f (x : xs)
    spine f xs = (f, xs)
    -- CoCall uses unreflect to reconstruct the argument. An arbitrary raw ETy
    -- or constructor with a noncanonical field must retain its syntax.
    argTy e@ETy{} = TTm e
    argTy e@ECon{} = let t = reflect e in if unreflect t == e then t else TTm e
    argTy e = reflect e
    prepend c (CoRefl _) = c
    prepend c d = CoTrans c d
    append (CoRefl _) d = d
    append c d = CoTrans c d

{- Note [Cast-proof bridging]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's 'mkCastTy' and coercion optimiser simplify cast-proof terms under
coercion-proof irrelevance (for example collapsing @(y |> sym c) |> c@ to @y@,
or rewriting the cast proof on one side of 'R.TransCo'). The kernel compares
types syntactically, so 'bridgeCastTy' reconstructs a checked nominal coercion
between two translated types that agree up to cast proofs:

  * value-kinded casts ('TTm (ECast e c)') via 'stripCastTys' and 'CoGRefl';
  * higher-kinded casts ('TCast h scoped') via 'stripFunCastTys' and 'CoGReflFun';
  * structural congruences through 'TArr', 'TPi' (both equal-domain 'CoPi' and
    varying-domain 'CoPiD' with 'CoPi' fixup), 'TAll', 'TExists', 'TFam'
    ('CoFamilyCong'), 'TPro', 'TCon'/'TApp', 'TTm' calls ('CoCall'), and
    'ECase'/'ECaseR' ('CoCase'/'CoCaseR').

If 'bridgeCastTy' returns 'Nothing' for a cast difference it does not cover,
'trTransCo' and 'trRTransCo' emit the unbridged composition and the kernel
rejects the mismatched endpoints (fail closed).
-}

{- | Bridge two translated types that differ only by cast-proof irrelevance.
See Note [Cast-proof bridging].
-}
bridgeCastTy :: Ty -> Ty -> Maybe Co
bridgeCastTy = bridgeCastTyWith Map.empty

-- | Bridge two translated types with an explicit declaration table for promoted GADT constructors.
bridgeCastTyWith :: Map.Map Int Decl -> Ty -> Ty -> Maybe Co
bridgeCastTyWith decls = go
  where
    go t1 t2
        | t1 == t2 = Just (CoRefl t1)
    go t1 t2
        | not (null cs1) || not (null cs2) = do
            baseCo <- go base1 base2
            let g1 = chainGRefl base1 cs1
                g2 = chainGRefl base2 cs2
            pure (composeBridges (null cs1) (null cs2) (base1 == base2) g1 baseCo g2)
      where
        (base1, cs1) = stripCastTys t1
        (base2, cs2) = stripCastTys t2
    go t1 t2
        | not (null ss1) || not (null ss2) = do
            baseCo <- go base1 base2
            let g1 = chainGReflFun base1 ss1
                g2 = chainGReflFun base2 ss2
            pure (composeBridges (null ss1) (null ss2) (base1 == base2) g1 baseCo g2)
      where
        (base1, ss1) = stripFunCastTys t1
        (base2, ss2) = stripFunCastTys t2
    go (TMultMul p1 q1) (TMultMul p2 q2) =
        CoMultMul <$> go p1 p2 <*> go q1 q2
    go (TArr ModeP m1 mp1 h1a h1b a1 b1) (TArr ModeP m2 mp2 h2a h2b a2 b2)
        | m1 == m2 && h1a == h2a && h1b == h2b = CoArr ModeP m1 <$> go mp1 mp2 <*> go a1 a2 <*> go b1 b2
    go (TPi ModeP vl mp1 a1 b1) (TPi ModeP vr mp2 a2 b2)
        | isJust (sameRetVis vl vr) =
            if mp1 == mp2 && a1 == a2
                then CoPi ModeP vl vr mp1 a1 <$> go b1 b2
                else do
                    cpi <- go mp1 mp2
                    ca <- go a1 a2
                    let b2At1 = instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (shiftCo Zero ca))
                    cb <- go b1 b2At1
                    let cPiD = CoPiD ModeP vl vr cpi ca cb
                        b2After = instTm (shiftTy (Succ Zero) b2At1) (ECast (EVar Zero) (CoSym (shiftCo Zero ca)))
                    cFix <- go b2After b2
                    pure (if b2After == b2 then cPiD else CoTrans cPiD (CoPi ModeP vr vr mp2 a2 cFix))
    go (TAll ModeP m1 k1 b1) (TAll ModeP m2 k2 b2)
        | m1 == m2 && k1 == k2 = CoAll ModeP m1 k1 <$> go b1 b2
        | otherwise = do
            cm <- go m1 m2
            kco <- bridgeCastKindWith decls k1 k2
            let b2At1 = case kco of
                    KCoRefl _ -> b2
                    _ -> instTy (shiftTy (Succ Zero) b2) (castKindVar k2 (KCoSym kco))
            cb <- go b1 b2At1
            let cAll = CoAllD ModeP cm kco cb
                b2After = adjustAllBody k1 kco b2At1
            cFix <- go b2After b2
            pure (if b2After == b2 then cAll else CoTrans cAll (CoAll ModeP m2 k2 cFix))
    go (TExists f1 k1 b1) (TExists f2 k2 b2)
        | f1 == f2 && k1 == k2 = CoExists f1 . CoAll ModeP unmatchableTy k1 <$> go b1 b2
    go (TFam f1 as1) (TFam f2 as2)
        | f1 == f2 && length as1 == length as2 =
            CoFamilyCong f1 <$> zipWithM go as1 as2
    go (TPro d1 i1 ts1 fs1) (TPro d2 i2 ts2 fs2)
        | d1 == d2 && i1 == i2 && ts1 == ts2 && length fs1 == length fs2 =
            CoPro d1 i1 ts1 <$> zipWithM go fs1 fs2
        | d1 == d2 && i1 == i2 && length ts1 == length ts2 && length fs1 == length fs2 = do
            let dIdx = natToInt d1
                jIdx = natToInt i1
                es1 = map unreflect fs1
                es2 = map unreflect fs2
            guard (map reflect es1 == fs1 && map reflect es2 == fs2)
            (ks, slots) <- lookupConDecl decls dIdx jIdx
            guard (all (\case SField _ _ -> True; _ -> False) slots)
            bridgeConParamsAndArgsWith go ks dIdx jIdx slots ts1 [] [] es1 ts2 [] [] es2
    go (TCApp f1 c1) (TCApp f2 c2) =
        CoCApp <$> go f1 f2 <*> pure c1 <*> pure c2
    go t1@(TApp f1 a1) t2@(TApp f2 a2) = case (tConSpine t1, tConSpine t2) of
        (IsConSpine d1 ts1, IsConSpine d2 ts2)
            | d1 == d2 && length ts1 == length ts2 ->
                CoCon d1 <$> zipWithM go ts1 ts2
        _ -> CoApp <$> go f1 f2 <*> go a1 a2
    go (TTm (ECon d1 j1 ts1 ord1 xs1 kos1 es1)) (TTm (ECon d2 j2 ts2 ord2 xs2 kos2 es2))
        | d1 == d2 && j1 == j2 && ord1 == ord2 && length ts1 == length ts2 = do
            let dIdx = natToInt d1
                jIdx = natToInt j1
            (ks, slots) <- lookupConDecl decls dIdx jIdx
            guard (slotOrder slots == ord1 && length ts1 == length ks)
            if ts1 == ts2
                then bridgeConArgsWith go dIdx jIdx ts1 slots xs1 kos1 es1 xs2 kos2 es2
                else bridgeConParamsAndArgsWith go ks dIdx jIdx slots ts1 xs1 kos1 es1 ts2 xs2 kos2 es2
    go (TTm (ECase q1 s1 r1 alts1)) (TTm (ECase q2 s2 r2 alts2))
        | q1 == q2 && length alts1 == length alts2 = do
            let s1t = reflect s1
                s2t = reflect s2
                a1ts = map reflect alts1
                a2ts = map reflect alts2
            guard
                ( unreflect s1t == s1
                    && unreflect s2t == s2
                    && and (zipWith (\t e -> unreflect t == e) a1ts alts1)
                    && and (zipWith (\t e -> unreflect t == e) a2ts alts2)
                )
            CoCase q1 <$> go r1 r2 <*> go s1t s2t <*> zipWithM go a1ts a2ts
    go (TTm (ECaseR q1 i1 s1 k1 r1 alts1)) (TTm (ECaseR q2 i2 s2 k2 r2 alts2))
        | q1 == q2 && length alts1 == length alts2 = do
            let s1t = reflect s1
                s2t = reflect s2
                a1ts = map reflect alts1
                a2ts = map reflect alts2
            guard
                ( unreflect s1t == s1
                    && unreflect s2t == s2
                    && and (zipWith (\t e -> unreflect t == e) a1ts alts1)
                    && and (zipWith (\t e -> unreflect t == e) a2ts alts2)
                )
            CoCaseR q1 <$> go i1 i2 <*> pure k1 <*> pure k2 <*> go r1 r2 <*> go s1t s2t <*> zipWithM go a1ts a2ts
    go (TTm e1) (TTm e2)
        | (h1, as1) <- splitCallArgs e1
        , (h2, as2) <- splitCallArgs e2
        , h1 == h2
        , not (null as1)
        , length as1 == length as2 =
            CoCall h1 <$> zipWithM (\x y -> go (reflect x) (reflect y)) as1 as2
    go (TTm (EApp f1 a1)) (TTm (EApp f2 a2)) = do
        let f1t = reflect f1
            f2t = reflect f2
            a1t = reflect a1
            a2t = reflect a2
        guard (unreflect f1t == f1 && unreflect f2t == f2 && unreflect a1t == a1 && unreflect a2t == a2)
        CoAppE <$> go f1t f2t <*> go a1t a2t
    go _ _ = Nothing

lookupConDecl :: Map.Map Int Decl -> Int -> Int -> Maybe ([Kind], [Slot])
lookupConDecl decls d j = do
    (ks, cs) <- case Map.lookup d decls of
        Just (MkDecl ks cs) -> Just (ks, cs)
        Just (MkCoDecl ks cs) -> Just (ks, cs)
        _ -> Nothing
    MkCon slots <- listToMaybe (drop j cs)
    pure (ks, slots)

-- | Compose stripped prefix, base, and suffix coercions without redundant 'CoRefl' steps.
composeBridges :: Bool -> Bool -> Bool -> Co -> Co -> Co -> Co
composeBridges True False True _ _ g2 = g2
composeBridges True False False _ baseCo g2 = CoTrans baseCo g2
composeBridges False True True g1 _ _ = CoSym g1
composeBridges False True False g1 baseCo _ = CoTrans (CoSym g1) baseCo
composeBridges False False True g1 _ g2 = CoTrans (CoSym g1) g2
composeBridges False False False g1 baseCo g2 = CoTrans (CoSym g1) (CoTrans baseCo g2)
composeBridges True True _ _ baseCo _ = baseCo

-- | Bridge two translated kinds that differ only by cast-proof irrelevance.
bridgeCastKind :: Kind -> Kind -> Maybe KCo
bridgeCastKind = bridgeCastKindWith Map.empty

-- | Bridge two translated kinds using a declaration table for embedded constructor terms.
bridgeCastKindWith :: Map.Map Int Decl -> Kind -> Kind -> Maybe KCo
bridgeCastKindWith decls = go
  where
    go k1 k2
        | k1 == k2 = Just (KCoRefl k1)
    go (KTy KClassSort a1) (KTy KClassSort a2) = KCoTy <$> bridgeCastTyWith decls a1 a2
    go (KTy (KClassVal _) a1) (KTy (KClassVal _) a2) = KCoTy <$> bridgeCastTyWith decls a1 a2
    go (KFun m1 a1 b1) (KFun m2 a2 b2) = do
        cm <- bridgeCastTyWith decls m1 m2
        ka <- go a1 a2
        if a1 == a2
            then KCoFunK cm (KCoRefl a1) <$> go b1 b2
            else do
                let b2At1 = instKind (shiftKind (Succ Zero) b2) (castKindVar a2 (KCoSym ka))
                kb <- go b1 b2At1
                let kFun = KCoFunK cm ka kb
                    b2After = adjustFunBody a1 ka b2At1
                kFix <- go b2After b2
                pure (if b2After == b2 then kFun else KCoTrans kFun (KCoFunK (CoRefl m2) (KCoRefl a2) kFix))
    go _ _ = Nothing

-- | Strip nested higher-kinded 'TCast' layers, returning base and inner-to-outer kind coercions.
stripFunCastTys :: Ty -> (Ty, [KCo])
stripFunCastTys = go []
  where
    go acc (TCast h kco) = go (kco : acc) h
    go acc t = (t, acc)

-- | Chain 'CoGReflFun' over a list of inner-to-outer kind coercions starting at @base@.
chainGReflFun :: Ty -> [KCo] -> Co
chainGReflFun base [] = CoRefl base
chainGReflFun base [kco] = CoGReflFun base kco
chainGReflFun base (kco : kcos) = CoTrans (CoGReflFun base kco) (chainGReflFun (TCast base kco) kcos)

-- | Strip nested nominal casts from a value-kinded kernel type, returning base and inner-to-outer coercions.
stripCastTys :: Ty -> (Ty, [Co])
stripCastTys = go []
  where
    go acc (TTm (ECast e c))
        | let r = reflect e
        , unreflect r == e =
            go (c : acc) r
    go acc t = (t, acc)

-- | Chain 'CoGRefl' over a list of inner-to-outer nominal coercions starting at @base@.
chainGRefl :: Ty -> [Co] -> Co
chainGRefl base [] = CoRefl base
chainGRefl base [c] = CoGRefl base c
chainGRefl base (c : cs) = CoTrans (CoGRefl base c) (chainGRefl (TTm (ECast (unreflect base) c)) cs)

-- | Collect the function head and argument spine of nested 'EApp' nodes.
splitCallArgs :: Expr -> (Expr, [Expr])
splitCallArgs = go []
  where
    go acc (EApp f a) = go (a : acc) f
    go acc e = (e, acc)

{- | Bridge two constructor applications at the same universal parameters by
instantiating a reflexive telescope coercion over the constructor slots.
-}
bridgeConArgsWith ::
    (Ty -> Ty -> Maybe Co) ->
    Int ->
    Int ->
    [Ty] ->
    [Slot] ->
    [Ty] ->
    [RArg] ->
    [Expr] ->
    [Ty] ->
    [RArg] ->
    [Expr] ->
    Maybe Co
bridgeConArgsWith bridgeTy d j ts slots xs1 kos1 es1 xs2 kos2 es2 = do
    tTele <- buildSlotTele 0 d j (slotOrder slots) slots (Syn.tyArgs (revTys ts)) ts [] [] [] kos1 kos2
    instSlotTele bridgeTy slots (CoRefl tTele) xs1 kos1 es1 xs2 kos2 es2

{- | Bridge two constructor applications whose universal parameters also differ
by cast-proof irrelevance, quantifying over parameter kinds before slot binders.
-}
bridgeConParamsAndArgsWith ::
    (Ty -> Ty -> Maybe Co) ->
    [Kind] ->
    Int ->
    Int ->
    [Slot] ->
    [Ty] ->
    [Ty] ->
    [RArg] ->
    [Expr] ->
    [Ty] ->
    [Ty] ->
    [RArg] ->
    [Expr] ->
    Maybe Co
bridgeConParamsAndArgsWith bridgeTy ks d j slots ts1 xs1 kos1 es1 ts2 xs2 kos2 es2 = do
    tTele <- buildParamTele 0 ks [] []
    cAfterParams <- instParams (CoRefl tTele) ts1 ts2
    instSlotTele bridgeTy slots cAfterParams xs1 kos1 es1 xs2 kos2 es2
  where
    buildParamTele depth [] argEnv accTs =
        buildSlotTele depth d j (slotOrder slots) slots argEnv (reverse accTs) [] [] [] kos1 kos2
    buildParamTele depth (k : rest) argEnv accTs =
        TAll ModeP unmatchableTy (substParamsKindD Zero argEnv k)
            <$> buildParamTele
                (depth + 1)
                rest
                (ArgTy (TVar Zero) : shiftArgs Zero argEnv)
                (TVar Zero : shiftTys Zero accTs)

    instParams c [] [] = Just c
    instParams c (t1 : r1) (t2 : r2) = do
        argCo <- bridgeTy t1 t2
        instParams (CoInst c argCo) r1 r2
    instParams _ _ _ = Nothing

buildSlotTele ::
    Int ->
    Int ->
    Int ->
    [SlotTag] ->
    [Slot] ->
    [Arg] ->
    [Ty] ->
    [Ty] ->
    [RArg] ->
    [Expr] ->
    [RArg] ->
    [RArg] ->
    Maybe Ty
buildSlotTele _ d j ord [] _ tsT accXs accKos accEs [] [] =
    let eConTy = reflect (ECon (nat d) (nat j) tsT ord (reverse accXs) (reverse accKos) (reverse accEs))
        conKind = kVal (tConApp (nat d) tsT)
     in Just (TCoArr conKind conKind eConTy eConTy TMatchability)
buildSlotTele depth d j ord (SEx k : ss) argEnv tsT accXs accKos accEs ks1 ks2 =
    TAll ModeP unmatchableTy (substParamsKindD Zero argEnv k)
        <$> buildSlotTele
            (depth + 1)
            d
            j
            ord
            ss
            (ArgTy (TVar Zero) : shiftArgs Zero argEnv)
            (shiftTys Zero tsT)
            (TVar Zero : shiftTys Zero accXs)
            (shiftRArgs Zero accKos)
            (shiftEs Zero accEs)
            ks1
            ks2
buildSlotTele depth d j ord (SEq k1 k2 (MkEqn l rt) : ss) argEnv tsT accXs accKos accEs (RANom _ : ks1) (RANom _ : ks2) =
    TCoArr (substParamsKindD Zero argEnv k1) (substParamsKindD Zero argEnv k2) (substParamsD Zero argEnv l) (substParamsD Zero argEnv rt)
        <$> buildSlotTele
            (depth + 1)
            d
            j
            ord
            ss
            (ArgCo (CoVar Zero) : shiftArgs Zero argEnv)
            (shiftTys Zero tsT)
            (shiftTys Zero accXs)
            (RANom (CoVar Zero) : shiftRArgs Zero accKos)
            (shiftEs Zero accEs)
            ks1
            ks2
buildSlotTele depth d j ord (SEqR _ : ss) argEnv tsT accXs accKos accEs (k1@(RARep _) : ks1) (k2@(RARep _) : ks2)
    | k1 == k2 =
        let k1Shifted = iterate (shiftRArg Zero) k1 !! depth
         in buildSlotTele depth d j ord ss argEnv tsT accXs (k1Shifted : accKos) accEs ks1 ks2
buildSlotTele depth d j ord (SField _ f : ss) argEnv tsT accXs accKos accEs ks1 ks2 =
    TPi ModeP Required TMultMany (substParamsD Zero argEnv f)
        <$> buildSlotTele
            (depth + 1)
            d
            j
            ord
            ss
            (ArgTy (TVar Zero) : shiftArgs Zero argEnv)
            (shiftTys Zero tsT)
            (shiftTys Zero accXs)
            (shiftRArgs Zero accKos)
            (EVar Zero : shiftEs Zero accEs)
            ks1
            ks2
buildSlotTele _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

instSlotTele ::
    (Ty -> Ty -> Maybe Co) ->
    [Slot] ->
    Co ->
    [Ty] ->
    [RArg] ->
    [Expr] ->
    [Ty] ->
    [RArg] ->
    [Expr] ->
    Maybe Co
instSlotTele _ [] c [] [] [] [] [] [] = Just (CoCoArrL (RCoSub c))
instSlotTele bridgeTy (SEx _ : ss) c (x1 : x1s) k1s e1s (x2 : x2s) k2s e2s = do
    argCo <- bridgeTy x1 x2
    instSlotTele bridgeTy ss (CoInst c argCo) x1s k1s e1s x2s k2s e2s
instSlotTele bridgeTy (SEq{} : ss) c x1s (RANom k1 : k1s) e1s x2s (RANom k2 : k2s) e2s =
    instSlotTele bridgeTy ss (CoCoInst c k1 k2) x1s k1s e1s x2s k2s e2s
instSlotTele bridgeTy (SEqR _ : ss) c x1s (RARep r1 : k1s) e1s x2s (RARep r2 : k2s) e2s
    | r1 == r2 = instSlotTele bridgeTy ss c x1s k1s e1s x2s k2s e2s
instSlotTele bridgeTy (SField _ _ : ss) c x1s k1s (e1 : e1s) x2s k2s (e2 : e2s) = do
    let t1 = reflect e1
        t2 = reflect e2
    guard (unreflect t1 == e1 && unreflect t2 == e2)
    argCo <- bridgeTy t1 t2
    instSlotTele bridgeTy ss (CoInstR c argCo) x1s k1s e1s x2s k2s e2s
instSlotTele _ _ _ _ _ _ _ _ _ = Nothing

-- | The most steps that 'joinTys' takes from each side.
fuel :: Int
fuel = 1000

{- | One step of a type at the first position that steps: the expression of
a 'TTm', under the congruences of datatypes, curried applications, and
promoted constructors.
-}
stepTy :: Sig -> Ty -> Maybe (Co, Ty)
stepTy sig t = case t of
    TTm e -> do
        e' <- stepExpr sig e
        pure (CoStep e e', reflect e')
    TApp f a -> case tConSpine t of
        IsConSpine d ts -> do
            (cos, ts') <- stepArgs ts
            pure (CoCon d cos, tConApp d ts')
        _ -> case stepTy sig f of
            Just (c, f') -> Just (CoApp c (CoRefl a), TApp f' a)
            Nothing -> do
                (c, a') <- stepTy sig a
                pure (CoApp (CoRefl f) c, TApp f a')
    TPro d i ts fs -> do
        (cos, fs') <- stepArgs fs
        pure (CoPro d i ts cos, TPro d i ts fs')
    _ -> Nothing
  where
    stepArgs [] = Nothing
    stepArgs (u : us) = case stepTy sig u of
        Just (c, u') -> Just (c : map CoRefl us, u' : us)
        Nothing -> do
            (cs, us') <- stepArgs us
            pure (CoRefl u : cs, u : us')

{- | If two deterministic reduction paths meet, their remaining steps agree.
Distinct normal forms therefore exclude a common reduct. When either path
reaches the search bound, retain the original bounded join search.
-}
separateNormalForms :: Sig -> Ty -> Ty -> Bool
separateNormalForms sig a b = case (normal fuel a, normal fuel b) of
    (Just x, Just y) -> x /= y
    _ -> False
  where
    normal n t = case stepTy sig t of
        Nothing -> Just t
        Just (_, u) | n > 0 -> normal (n - 1) u
        _ -> Nothing

-- | The types that a type reaches, with a coercion from it to each.
reducts :: Sig -> Ty -> [(Ty, Co)]
reducts sig t0 = (t0, CoRefl t0) : go fuel t0 Nothing
  where
    go n t c = case stepTy sig t of
        Just (c1, t1)
            | n > 0 ->
                let c' = maybe c1 (`CoTrans` c1) c
                 in (t1, c') : go (n - 1 :: Int) t1 (Just c')
        _ -> []

{- | A coercion between two types from a common reduct. See Note [Axioms as
reductions].
-}
joinTys :: Sig -> Ty -> Ty -> Maybe Co
joinTys sig t1 t2 =
    let rs1 = reducts sig t1
        rs2 = reducts sig t2
     in case [(c1, c2) | (u, c1) <- rs1, Just c2 <- [lookup u rs2]] of
            (c1, c2) : _
                | c2 == CoRefl t2 -> Just c1
                | c1 == CoRefl t1 -> Just (CoSym c2)
                | otherwise -> Just (CoTrans c1 (CoSym c2))
            [] ->
                case [(c1, b, c2) | (u1, c1) <- reverse rs1, (u2, c2) <- reverse rs2, Just b <- [bridgeCastTy u1 u2]] of
                    (c1, b, c2) : _ ->
                        let left = if c1 == CoRefl t1 then b else CoTrans c1 b
                         in Just (if c2 == CoRefl t2 then left else CoTrans left (CoSym c2))
                    [] -> Nothing
