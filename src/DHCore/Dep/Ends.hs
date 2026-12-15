{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure constructor-push and telescope-application operations used in the
types of the typing and reduction judgments ('DHCore.Dep.Typing').

They live in a separate module because GHC checks the datatypes of a module
before it certifies its functions.
-}
module DHCore.Dep.Ends (
    nthMay (..),
    lookupNthMay (..),
    slotsPushTy (..),
    conPushTy (..),
    kpushParams (..),
    kpushCoNom (..),
    kpushCoRep (..),
    kpushCoSizeOrd (..),
    kpushNextEq (..),
    kpushXs (..),
    kpushKos (..),
    kpushEs (..),
    pushEvidenceRep (..),
    pushXsR (..),
    pushKosR (..),
    pushEsR (..),
    pushXsOrdR (..),
    pushKosOrdR (..),
    pushEsOrdR (..),
    applyEvidence (..),
    applySlots (..),
    applyOrd (..),
    allFreshPlan (..),
    planMatchesArgs (..),
    planMatchesArgsShift (..),
    planMatchesArgsSubst (..),
    pushCloseCoXs (..),
    pushCloseCoKos (..),
    pushCloseCoEs (..),
    VaryingArgSplit (..),
    splitVaryingArg (..),
    splitVaryingArgCombine (..),
    declSizeSortAt (..),
    declSizeSortOf (..),
    kindSizeSort (..),
    liftSizeMonoOrRefl (..),
    liftSizeMonoEv (..),
    pushSizeSubOrd (..),
    pushSizeSubOrRefl (..),
    pushSizeSubSpine (..),
    pushSizeSubSplit (..),
    pushSizeSubSort (..),
    pushSizeSubTy (..),
    pushSizeSubKos (..),
    pushSizeSubFieldExpr (..),
    pushSizeSubEs (..),
) where

import DHCore.Dep.Fresh (freshFlagTy (..), freshFlagTys (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The element at a position of a list, if the list is long enough.
nthMay :: List a -> Nat -> Maybe a
nthMay [] _ = Nothing
nthMay (x : _) Zero = Just x
nthMay (_ : xs) (Succ k) = nthMay xs k

-- | The position of a lookup agrees with 'nthMay'.
lookupNthMay :: Lookup xs k x -> nthMay xs k :~: Just x
lookupNthMay LHere = Refl
lookupNthMay (LThere l) = case lookupNthMay l of
    Refl -> Refl

-- | Telescope type of constructor slots in 'WfSlots' de Bruijn order.
slotsPushTy :: List Slot -> Ty
slotsPushTy [] = TMatchability
slotsPushTy (SEx k : slots) = TAll ModeP (TTm (EMatch Unmatchable)) k (slotsPushTy slots)
slotsPushTy (SEq k1 k2 (MkEqn l rt) : slots) = TCoArr k1 k2 l rt (slotsPushTy slots)
slotsPushTy (SEqR (MkEqn l rt) : slots) =
    TArr
        ModeP
        (TTm (EMatch Unmatchable))
        TMultMany
        (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
        (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
        l
        ( TArr
            ModeP
            (TTm (EMatch Unmatchable))
            TMultMany
            (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
            (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
            rt
            (slotsPushTy slots)
        )
slotsPushTy (SPrimField _ : slots) = slotsPushTy slots
slotsPushTy (SSizeOrd rel s l rt : slots) = TSizeArr (sizeOrdPred rel s l rt) (slotsPushTy slots)
slotsPushTy (SField pi f : slots) = TPi ModeP Specified pi f (slotsPushTy slots)

{- | Closed telescope type of a constructor over its datatype parameters and
slots, used as the seed for Pico's @build_kpush_co@ (thesis, Figure 5.14).
-}
conPushTy :: List Kind -> List Slot -> Ty
conPushTy [] slots = slotsPushTy slots
conPushTy (k : ks) slots = TAll ModeP (TTm (EMatch Unmatchable)) k (conPushTy ks slots)

-- | Instantiate a constructor push coercion across universal parameters.
kpushParams :: List Kind -> Co -> Co -> Nat -> Co
kpushParams [] _ c _ = c
kpushParams (_ : ks) co c i = kpushParams ks co (CoInst c (CoNth i co)) (Succ i)

-- | Transport one equality witness across a nominal 'TCoArr' push coercion.
kpushCoNom :: Co -> RArg -> RArg
kpushCoNom c (RANom ko) = RANom (CoTrans (CoSym (CoCoArrL (RCoSub c))) (CoTrans ko (CoCoArrR (RCoSub c))))
kpushCoNom c (RARep ko) = RARep (RCoTrans (RCoSym (RCoSub (CoCoArrL (RCoSub c)))) (RCoTrans ko (RCoSub (CoCoArrR (RCoSub c)))))
kpushCoNom _ (RAPhant t u) = RAPhant t u
kpushCoNom _ (RASizeOrd ev) = RASizeOrd ev
kpushCoNom _ (RASizeSub ev) = RASizeSub ev

-- | Transport one equality witness across a non-dependent 'SEqR' push coercion.
kpushCoRep :: Co -> RArg -> RArg
kpushCoRep c (RANom ko) = RANom (CoTrans (CoSym (CoDom c)) (CoTrans ko (CoDom (CoCod c))))
kpushCoRep c (RARep ko) = RARep (RCoTrans (RCoSym (RCoSub (CoDom c))) (RCoTrans ko (RCoSub (CoDom (CoCod c)))))
kpushCoRep _ (RAPhant t u) = RAPhant t u
kpushCoRep _ (RASizeOrd ev) = RASizeOrd ev
kpushCoRep _ (RASizeSub ev) = RASizeSub ev

-- | Transport one size ordering witness across a nominal 'TSizeArr' push coercion.
kpushCoSizeOrd :: Co -> RArg -> RArg
kpushCoSizeOrd c (RASizeOrd ev) =
    RASizeOrd (SOrdCast ev (CoSizeOrdL (CoSizeArrDom (RCoSub c))) (CoSizeOrdR (CoSizeArrDom (RCoSub c))))
kpushCoSizeOrd _ other = other

-- | Advance a push coercion across a nominal equality argument.
kpushNextEq :: Co -> RArg -> Co
kpushNextEq c (RANom ko) = CoCoInst c ko (CoTrans (CoSym (CoCoArrL (RCoSub c))) (CoTrans ko (CoCoArrR (RCoSub c))))
kpushNextEq c (RARep _) = c
kpushNextEq c (RAPhant _ _) = c
kpushNextEq c (RASizeOrd _) = c
kpushNextEq c (RASizeSub _) = c

{- | Existential types of a constructor pushed through a nominal cast via
Pico's @build_kpush_co@ and @cast_kpush_arg@ (thesis, Section 5.9, Figure 5.14).
-}
kpushXs :: List Slot -> Co -> List Ty -> List RArg -> List Expr -> List Ty
kpushXs [] _ _ _ _ = []
kpushXs (SEx (KTy KClassSort h) : slots) c (x : xs) kos es = case isLiftedTypeHead h of
    True -> x : kpushXs slots (CoInst c (CoRefl x)) xs kos es
    False -> TCast x (KCoAllDom (RCoSub c)) : kpushXs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushXs (SEx (KTy KClassSort _) : _) _ [] _ _ = []
kpushXs (SEx (KTy (KClassVal _) _) : slots) c (x : xs) kos es =
    TTm (ECast (unreflect x) (CoKindDom (KCoAllDom (RCoSub c))))
        : kpushXs slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es
kpushXs (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = []
kpushXs (SEx (KFun _ _ _) : slots) c (x : xs) kos es =
    TCast x (KCoAllDom (RCoSub c)) : kpushXs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushXs (SEx (KFun _ _ _) : _) _ [] _ _ = []
kpushXs (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es =
    TCast x (KCoAllDom (RCoSub c)) : kpushXs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushXs (SEx (KCoFun _ _ _) : _) _ [] _ _ = []
kpushXs (SEq _ _ _ : slots) c xs (ko : kos) es = kpushXs slots (kpushNextEq c ko) xs kos es
kpushXs (SEq _ _ _ : _) _ _ [] _ = []
kpushXs (SEqR _ : slots) c xs (_ : kos) es = kpushXs slots (CoCod (CoCod c)) xs kos es
kpushXs (SEqR _ : _) _ _ [] _ = []
kpushXs (SPrimField _ : slots) c xs kos (_ : es) = kpushXs slots c xs kos es
kpushXs (SPrimField _ : _) _ _ _ [] = []
kpushXs (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es = kpushXs slots (CoSizeArrCod c) xs kos es
kpushXs (SSizeOrd _ _ _ _ : _) _ _ [] _ = []
kpushXs (SField _ _ : slots) c xs kos (e : es) = kpushXs slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es
kpushXs (SField _ _ : _) _ _ _ [] = []

{- | Equality coercions of a constructor pushed through a nominal cast via
Pico's @build_kpush_co@ and @cast_kpush_arg@ (thesis, Section 5.9, Figure 5.14).
-}
kpushKos :: List Slot -> Co -> List Ty -> List RArg -> List Expr -> List RArg
kpushKos [] _ _ _ _ = []
kpushKos (SEx (KTy KClassSort h) : slots) c (x : xs) kos es = case isLiftedTypeHead h of
    True -> kpushKos slots (CoInst c (CoRefl x)) xs kos es
    False -> kpushKos slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushKos (SEx (KTy KClassSort _) : _) _ [] _ _ = []
kpushKos (SEx (KTy (KClassVal _) _) : slots) c (x : xs) kos es =
    kpushKos slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es
kpushKos (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = []
kpushKos (SEx (KFun _ _ _) : slots) c (x : xs) kos es =
    kpushKos slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushKos (SEx (KFun _ _ _) : _) _ [] _ _ = []
kpushKos (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es =
    kpushKos slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushKos (SEx (KCoFun _ _ _) : _) _ [] _ _ = []
kpushKos (SEq _ _ _ : slots) c xs (ko : kos) es = kpushCoNom c ko : kpushKos slots (kpushNextEq c ko) xs kos es
kpushKos (SEq _ _ _ : _) _ _ [] _ = []
kpushKos (SEqR _ : slots) c xs (ko : kos) es = kpushCoRep c ko : kpushKos slots (CoCod (CoCod c)) xs kos es
kpushKos (SEqR _ : _) _ _ [] _ = []
kpushKos (SPrimField _ : slots) c xs kos (_ : es) = kpushKos slots c xs kos es
kpushKos (SPrimField _ : _) _ _ _ [] = []
kpushKos (SSizeOrd _ _ _ _ : slots) c xs (ko : kos) es = kpushCoSizeOrd c ko : kpushKos slots (CoSizeArrCod c) xs kos es
kpushKos (SSizeOrd _ _ _ _ : _) _ _ [] _ = []
kpushKos (SField _ _ : slots) c xs kos (e : es) = kpushKos slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es
kpushKos (SField _ _ : _) _ _ _ [] = []

{- | Term fields of a constructor pushed through a nominal cast via Pico's
@build_kpush_co@ and @cast_kpush_arg@ (thesis, Section 5.9, Figure 5.14).
-}
kpushEs :: List Slot -> Co -> List Ty -> List RArg -> List Expr -> List Expr
kpushEs [] _ _ _ _ = []
kpushEs (SEx (KTy KClassSort h) : slots) c (x : xs) kos es = case isLiftedTypeHead h of
    True -> kpushEs slots (CoInst c (CoRefl x)) xs kos es
    False -> kpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushEs (SEx (KTy KClassSort _) : _) _ [] _ _ = []
kpushEs (SEx (KTy (KClassVal _) _) : slots) c (x : xs) kos es =
    kpushEs slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es
kpushEs (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = []
kpushEs (SEx (KFun _ _ _) : slots) c (x : xs) kos es =
    kpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushEs (SEx (KFun _ _ _) : _) _ [] _ _ = []
kpushEs (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es =
    kpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushEs (SEx (KCoFun _ _ _) : _) _ [] _ _ = []
kpushEs (SEq _ _ _ : slots) c xs (ko : kos) es = kpushEs slots (kpushNextEq c ko) xs kos es
kpushEs (SEq _ _ _ : _) _ _ [] _ = []
kpushEs (SEqR _ : slots) c xs (_ : kos) es = kpushEs slots (CoCod (CoCod c)) xs kos es
kpushEs (SEqR _ : _) _ _ [] _ = []
kpushEs (SPrimField _ : slots) c xs kos (e : es) = e : kpushEs slots c xs kos es
kpushEs (SPrimField _ : _) _ _ _ [] = []
kpushEs (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es = kpushEs slots (CoSizeArrCod c) xs kos es
kpushEs (SSizeOrd _ _ _ _ : _) _ _ [] _ = []
kpushEs (SField _ _ : slots) c xs kos (e : es) = ECast e (CoPiDom c) : kpushEs slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es
kpushEs (SField _ _ : _) _ _ _ [] = []

-- | Transport equality evidence across a representational constructor push.
pushEvidenceRep :: Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> RArg -> RArg
pushEvidenceRep j rco xs k kos0 es0 (RANom c) = RANom (CoTrans (CoSym (CoFieldR j k xs kos0 es0 rco)) (CoTrans c (CoFieldR j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep j rco xs k kos0 es0 (RARep c) = RARep (RCoTrans (RCoSym (RCoField j k xs kos0 es0 rco)) (RCoTrans c (RCoField j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep _ _ _ _ _ _ (RAPhant t u) = RAPhant t u
pushEvidenceRep j rco xs k kos0 es0 (RASizeOrd ev) =
    RASizeOrd (SOrdCast ev (CoFieldR j k xs kos0 es0 rco) (CoFieldR j (Succ k) xs kos0 es0 rco))
pushEvidenceRep _ _ _ _ _ _ (RASizeSub ev) = RASizeSub ev

-- | The existential types of a constructor pushed through a representational cast.
pushXsR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsR [] _ _ _ _ _ _ _ = []
pushXsR (SEx (KTy KClassSort h) : slots) j rco (x : xs) k xs0 kos0 es0 = case isLiftedTypeHead h of
    True -> x : pushXsR slots j rco xs k xs0 kos0 es0
    False -> TCast x (KCoAllDom (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KTy KClassSort h) : slots) j rco [] k xs0 kos0 es0 = case isLiftedTypeHead h of
    True -> pushXsR slots j rco [] k xs0 kos0 es0
    False -> pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEx (KTy (KClassVal _) _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco)) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KTy (KClassVal _) _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEx (KFun _ _ _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (KCoAllDom (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEx (KCoFun _ _ _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (KCoAllDom (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KCoFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEq _ _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SEqR _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SSizeOrd _ _ _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SField _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SPrimField _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ k) xs0 kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast.
pushKosR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosR [] _ _ _ _ _ _ _ _ = []
pushKosR (SEx (KTy KClassSort h) : slots) j rco xs k kos es kos0 es0 = case isLiftedTypeHead h of
    True -> pushKosR slots j rco xs k kos es kos0 es0
    False -> pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEx (KTy (KClassVal _) _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEq _ _ _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SEqR _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SSizeOrd _ _ _ _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SEq _ _ _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SEqR _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SField _ _ : slots) j rco xs k kos (_ : es) kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SField _ _ : slots) j rco xs k kos [] kos0 es0 = pushKosR slots j rco xs (Succ k) kos [] kos0 es0
pushKosR (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = pushKosR slots j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast.
pushEsR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsR [] _ _ _ _ _ _ _ _ = []
pushEsR (SEx (KTy KClassSort h) : slots) j rco xs k kos es kos0 es0 = case isLiftedTypeHead h of
    True -> pushEsR slots j rco xs k kos es kos0 es0
    False -> pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEx (KTy (KClassVal _) _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEq _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SSizeOrd _ _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SEq _ _ _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SEqR _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SField _ _ : slots) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SPrimField _ : slots) j rco xs k kos (e : es) kos0 es0 = e : pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SField _ _ : slots) j rco xs k kos [] kos0 es0 = pushEsR slots j rco xs (Succ k) kos [] kos0 es0
pushEsR (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = pushEsR slots j rco xs (Succ k) kos [] kos0 es0

-- | The existential types of a constructor pushed through a representational cast, by tags.
pushXsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsOrdR [] _ _ _ _ _ _ _ = []
pushXsOrdR (TagTy : ord) j rco (x : xs) k xs0 kos0 es0 = x : pushXsOrdR ord j rco xs k xs0 kos0 es0
pushXsOrdR (TagTy : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] k xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco)) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (KCoAllDom (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagCo : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdR (TagTm : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagPrim : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast, by tags.
pushKosOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosOrdR [] _ _ _ _ _ _ _ _ = []
pushKosOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs k kos es kos0 es0
pushKosOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushKosOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast, by tags.
pushEsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsOrdR [] _ _ _ _ _ _ _ _ = []
pushEsOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs k kos es kos0 es0
pushEsOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos (e : es) kos0 es0 = e : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | Apply one coercion argument to a branch expression.
applyEvidence :: Expr -> RArg -> Expr
applyEvidence f (RANom c) = ECoApp f c
applyEvidence f (RARep r) = ECoAppR f r
applyEvidence f (RAPhant t _) = ECoAppR f (RCoRefl t)
applyEvidence f (RASizeOrd ev) = ESizeOrdApp f ev
applyEvidence f (RASizeSub ev) = ESizeSubApp f ev

-- | Apply the arguments specified by the constructor telescope.
applySlots :: List Slot -> Expr -> List Ty -> List RArg -> List Expr -> Expr
applySlots [] f _ _ _ = f
applySlots (SEx _ : slots) f (x : xs) kos es = applySlots slots (ETApp f x) xs kos es
applySlots (SEx _ : _) f [] _ _ = f
applySlots (SEq _ _ _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SEqR _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SSizeOrd _ _ _ _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SEq _ _ _ : _) f _ [] _ = f
applySlots (SEqR _ : _) f _ [] _ = f
applySlots (SSizeOrd _ _ _ _ : _) f _ [] _ = f
applySlots (SField _ _ : slots) f xs kos (e : es) = applySlots slots (EApp f e) xs kos es
applySlots (SPrimField _ : slots) f xs kos (e : es) = applySlots slots (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applySlots (SField _ _ : _) f _ _ [] = f
applySlots (SPrimField _ : _) f _ _ [] = f

-- | 'applySlots' on the tags of a telescope. See 'SlotTag'.
applyOrd :: List SlotTag -> Expr -> List Ty -> List RArg -> List Expr -> Expr
applyOrd [] f _ _ _ = f
applyOrd (TagTy : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTy : _) f [] _ _ = f
applyOrd (TagTyK : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTyK : _) f [] _ _ = f
applyOrd (TagTyArr : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTyArr : _) f [] _ _ = f
applyOrd (TagCo : ord) f xs (c : kos) es = applyOrd ord (applyEvidence f c) xs kos es
applyOrd (TagCo : _) f _ [] _ = f
applyOrd (TagTm : ord) f xs kos (e : es) = applyOrd ord (EApp f e) xs kos es
applyOrd (TagPrim : ord) f xs kos (e : es) = applyOrd ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applyOrd (TagTm : _) f _ _ [] = f
applyOrd (TagPrim : _) f _ _ [] = f

-- | Build an all-fresh 'CloseCoSlot' plan matching a constructor slot list.
allFreshPlan :: List Slot -> List CloseCoSlot
allFreshPlan [] = []
allFreshPlan (_ : ss) = CCSlotFresh : allFreshPlan ss

-- | Check that a 'CloseCoSlot' plan aligns in shape and arity with constructor arguments.
planMatchesArgs :: List CloseCoSlot -> List SlotTag -> List Ty -> List RArg -> List Expr -> Bool
planMatchesArgs [] [] [] [] [] = True
planMatchesArgs [] [] (_ : _) _ _ = False
planMatchesArgs [] [] [] (_ : _) _ = False
planMatchesArgs [] [] [] [] (_ : _) = False
planMatchesArgs [] (_ : _) _ _ _ = False
planMatchesArgs (_ : _) [] _ _ _ = False
planMatchesArgs (CCSlotFresh : plan) (TagTy : ord) (_ : xs) kos es = planMatchesArgs plan ord xs kos es
planMatchesArgs (CCSlotFresh : _) (TagTy : _) [] _ _ = False
planMatchesArgs (CCSlotClose _ : _) (TagTy : _) _ _ _ = False
planMatchesArgs (CCSlotFresh : plan) (TagTyK : ord) (_ : xs) kos es = planMatchesArgs plan ord xs kos es
planMatchesArgs (CCSlotFresh : _) (TagTyK : _) [] _ _ = False
planMatchesArgs (CCSlotClose _ : _) (TagTyK : _) _ _ _ = False
planMatchesArgs (CCSlotFresh : plan) (TagTyArr : ord) (_ : xs) kos es = planMatchesArgs plan ord xs kos es
planMatchesArgs (CCSlotFresh : _) (TagTyArr : _) [] _ _ = False
planMatchesArgs (CCSlotClose _ : _) (TagTyArr : _) _ _ _ = False
planMatchesArgs (CCSlotFresh : plan) (TagCo : ord) xs (_ : kos) es = planMatchesArgs plan ord xs kos es
planMatchesArgs (CCSlotFresh : _) (TagCo : _) _ [] _ = False
planMatchesArgs (CCSlotClose _ : _) (TagCo : _) _ _ _ = False
planMatchesArgs (CCSlotFresh : plan) (TagPrim : ord) xs kos (_ : es) = planMatchesArgs plan ord xs kos es
planMatchesArgs (CCSlotFresh : _) (TagPrim : _) _ _ [] = False
planMatchesArgs (CCSlotClose _ : _) (TagPrim : _) _ _ _ = False
planMatchesArgs (CCSlotFresh : plan) (TagTm : ord) xs kos (_ : es) = planMatchesArgs plan ord xs kos es
planMatchesArgs (CCSlotFresh : _) (TagTm : _) _ _ [] = False
planMatchesArgs (CCSlotClose _ : plan) (TagTm : ord) xs kos (_ : es) = planMatchesArgs plan ord xs kos es
planMatchesArgs (CCSlotClose _ : _) (TagTm : _) _ _ [] = False

-- | Shifting preserves 'planMatchesArgs'.
planMatchesArgsShift ::
    foreach (c :: Nat) (d :: Nat) (plan :: List CloseCoSlot) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    planMatchesArgs (shiftCloseCoSlots c plan) ord (shiftTys d xs) (shiftRArgs d kos) (shiftEs d es) :~: planMatchesArgs plan ord xs kos es
planMatchesArgsShift _ _ [] [] [] [] [] = Refl
planMatchesArgsShift _ _ [] [] (_ : _) _ _ = Refl
planMatchesArgsShift _ _ [] [] [] (_ : _) _ = Refl
planMatchesArgsShift _ _ [] [] [] [] (_ : _) = Refl
planMatchesArgsShift _ _ [] (_ : _) _ _ _ = Refl
planMatchesArgsShift _ _ (_ : _) [] _ _ _ = Refl
planMatchesArgsShift c d (CCSlotFresh : plan) (TagTy : ord) (_ : xs) kos es = planMatchesArgsShift c d plan ord xs kos es
planMatchesArgsShift _ _ (CCSlotFresh : _) (TagTy : _) [] _ _ = Refl
planMatchesArgsShift _ _ (CCSlotClose _ : _) (TagTy : _) _ _ _ = Refl
planMatchesArgsShift c d (CCSlotFresh : plan) (TagTyK : ord) (_ : xs) kos es = planMatchesArgsShift c d plan ord xs kos es
planMatchesArgsShift _ _ (CCSlotFresh : _) (TagTyK : _) [] _ _ = Refl
planMatchesArgsShift _ _ (CCSlotClose _ : _) (TagTyK : _) _ _ _ = Refl
planMatchesArgsShift c d (CCSlotFresh : plan) (TagTyArr : ord) (_ : xs) kos es = planMatchesArgsShift c d plan ord xs kos es
planMatchesArgsShift _ _ (CCSlotFresh : _) (TagTyArr : _) [] _ _ = Refl
planMatchesArgsShift _ _ (CCSlotClose _ : _) (TagTyArr : _) _ _ _ = Refl
planMatchesArgsShift c d (CCSlotFresh : plan) (TagCo : ord) xs (_ : kos) es = planMatchesArgsShift c d plan ord xs kos es
planMatchesArgsShift _ _ (CCSlotFresh : _) (TagCo : _) _ [] _ = Refl
planMatchesArgsShift _ _ (CCSlotClose _ : _) (TagCo : _) _ _ _ = Refl
planMatchesArgsShift c d (CCSlotFresh : plan) (TagPrim : ord) xs kos (_ : es) = planMatchesArgsShift c d plan ord xs kos es
planMatchesArgsShift _ _ (CCSlotFresh : _) (TagPrim : _) _ _ [] = Refl
planMatchesArgsShift _ _ (CCSlotClose _ : _) (TagPrim : _) _ _ _ = Refl
planMatchesArgsShift c d (CCSlotFresh : plan) (TagTm : ord) xs kos (_ : es) = planMatchesArgsShift c d plan ord xs kos es
planMatchesArgsShift _ _ (CCSlotFresh : _) (TagTm : _) _ _ [] = Refl
planMatchesArgsShift c d (CCSlotClose _ : plan) (TagTm : ord) xs kos (_ : es) = planMatchesArgsShift c d plan ord xs kos es
planMatchesArgsShift _ _ (CCSlotClose _ : _) (TagTm : _) _ _ [] = Refl

-- | Substitution preserves 'planMatchesArgs'.
planMatchesArgsSubst ::
    foreach (c :: Nat) (r1 :: Repl) (d :: Nat) (r2 :: Repl) (plan :: List CloseCoSlot) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    planMatchesArgs (substCloseCoSlots c r1 plan) ord (substTys d r2 xs) (substRArgs d r2 kos) (substEs d r2 es) :~: planMatchesArgs plan ord xs kos es
planMatchesArgsSubst _ _ _ _ [] [] [] [] [] = Refl
planMatchesArgsSubst _ _ _ _ [] [] (_ : _) _ _ = Refl
planMatchesArgsSubst _ _ _ _ [] [] [] (_ : _) _ = Refl
planMatchesArgsSubst _ _ _ _ [] [] [] [] (_ : _) = Refl
planMatchesArgsSubst _ _ _ _ [] (_ : _) _ _ _ = Refl
planMatchesArgsSubst _ _ _ _ (_ : _) [] _ _ _ = Refl
planMatchesArgsSubst c r1 d r2 (CCSlotFresh : plan) (TagTy : ord) (_ : xs) kos es = planMatchesArgsSubst c r1 d r2 plan ord xs kos es
planMatchesArgsSubst _ _ _ _ (CCSlotFresh : _) (TagTy : _) [] _ _ = Refl
planMatchesArgsSubst _ _ _ _ (CCSlotClose _ : _) (TagTy : _) _ _ _ = Refl
planMatchesArgsSubst c r1 d r2 (CCSlotFresh : plan) (TagTyK : ord) (_ : xs) kos es = planMatchesArgsSubst c r1 d r2 plan ord xs kos es
planMatchesArgsSubst _ _ _ _ (CCSlotFresh : _) (TagTyK : _) [] _ _ = Refl
planMatchesArgsSubst _ _ _ _ (CCSlotClose _ : _) (TagTyK : _) _ _ _ = Refl
planMatchesArgsSubst c r1 d r2 (CCSlotFresh : plan) (TagTyArr : ord) (_ : xs) kos es = planMatchesArgsSubst c r1 d r2 plan ord xs kos es
planMatchesArgsSubst _ _ _ _ (CCSlotFresh : _) (TagTyArr : _) [] _ _ = Refl
planMatchesArgsSubst _ _ _ _ (CCSlotClose _ : _) (TagTyArr : _) _ _ _ = Refl
planMatchesArgsSubst c r1 d r2 (CCSlotFresh : plan) (TagCo : ord) xs (_ : kos) es = planMatchesArgsSubst c r1 d r2 plan ord xs kos es
planMatchesArgsSubst _ _ _ _ (CCSlotFresh : _) (TagCo : _) _ [] _ = Refl
planMatchesArgsSubst _ _ _ _ (CCSlotClose _ : _) (TagCo : _) _ _ _ = Refl
planMatchesArgsSubst c r1 d r2 (CCSlotFresh : plan) (TagPrim : ord) xs kos (_ : es) = planMatchesArgsSubst c r1 d r2 plan ord xs kos es
planMatchesArgsSubst _ _ _ _ (CCSlotFresh : _) (TagPrim : _) _ _ [] = Refl
planMatchesArgsSubst _ _ _ _ (CCSlotClose _ : _) (TagPrim : _) _ _ _ = Refl
planMatchesArgsSubst c r1 d r2 (CCSlotFresh : plan) (TagTm : ord) xs kos (_ : es) = planMatchesArgsSubst c r1 d r2 plan ord xs kos es
planMatchesArgsSubst _ _ _ _ (CCSlotFresh : _) (TagTm : _) _ _ [] = Refl
planMatchesArgsSubst c r1 d r2 (CCSlotClose _ : plan) (TagTm : ord) xs kos (_ : es) = planMatchesArgsSubst c r1 d r2 plan ord xs kos es
planMatchesArgsSubst _ _ _ _ (CCSlotClose _ : _) (TagTm : _) _ _ [] = Refl

-- | Push 'ECloseCo' across the existential type arguments of a constructor.
pushCloseCoXs :: List CloseCoSlot -> List SlotTag -> List Ty -> List Ty
pushCloseCoXs [] _ _ = []
pushCloseCoXs (_ : _) [] _ = []
pushCloseCoXs (_ : plan) (TagTy : ord) (x : xs) = substTy Zero (typeRepl TSize0) x : pushCloseCoXs plan ord xs
pushCloseCoXs (_ : plan) (TagTy : ord) [] = pushCloseCoXs plan ord []
pushCloseCoXs (_ : plan) (TagTyK : ord) (x : xs) = substTy Zero (typeRepl TSize0) x : pushCloseCoXs plan ord xs
pushCloseCoXs (_ : plan) (TagTyK : ord) [] = pushCloseCoXs plan ord []
pushCloseCoXs (_ : plan) (TagTyArr : ord) (x : xs) = substTy Zero (typeRepl TSize0) x : pushCloseCoXs plan ord xs
pushCloseCoXs (_ : plan) (TagTyArr : ord) [] = pushCloseCoXs plan ord []
pushCloseCoXs (_ : plan) (TagCo : ord) xs = pushCloseCoXs plan ord xs
pushCloseCoXs (_ : plan) (TagTm : ord) xs = pushCloseCoXs plan ord xs
pushCloseCoXs (_ : plan) (TagPrim : ord) xs = pushCloseCoXs plan ord xs

-- | Push 'ECloseCo' across the coercion and size-ordering arguments of a constructor.
pushCloseCoKos :: List CloseCoSlot -> List SlotTag -> List RArg -> List RArg
pushCloseCoKos [] _ _ = []
pushCloseCoKos (_ : _) [] _ = []
pushCloseCoKos (_ : plan) (TagTy : ord) kos = pushCloseCoKos plan ord kos
pushCloseCoKos (_ : plan) (TagTyK : ord) kos = pushCloseCoKos plan ord kos
pushCloseCoKos (_ : plan) (TagTyArr : ord) kos = pushCloseCoKos plan ord kos
pushCloseCoKos (_ : plan) (TagCo : ord) (k : kos) = substRArg Zero (typeRepl TSize0) k : pushCloseCoKos plan ord kos
pushCloseCoKos (_ : plan) (TagCo : ord) [] = pushCloseCoKos plan ord []
pushCloseCoKos (_ : plan) (TagTm : ord) kos = pushCloseCoKos plan ord kos
pushCloseCoKos (_ : plan) (TagPrim : ord) kos = pushCloseCoKos plan ord kos

-- | Push 'ECloseCo' across the term and primitive field expressions of a constructor.
pushCloseCoEs :: List CloseCoSlot -> List SlotTag -> List Expr -> List Expr
pushCloseCoEs [] _ _ = []
pushCloseCoEs (_ : _) [] _ = []
pushCloseCoEs (_ : plan) (TagTy : ord) es = pushCloseCoEs plan ord es
pushCloseCoEs (_ : plan) (TagTyK : ord) es = pushCloseCoEs plan ord es
pushCloseCoEs (_ : plan) (TagTyArr : ord) es = pushCloseCoEs plan ord es
pushCloseCoEs (_ : plan) (TagCo : ord) es = pushCloseCoEs plan ord es
pushCloseCoEs (_ : plan) (TagPrim : ord) (e : es) = substE Zero (typeRepl TSize0) e : pushCloseCoEs plan ord es
pushCloseCoEs (_ : plan) (TagPrim : ord) [] = pushCloseCoEs plan ord []
pushCloseCoEs (CCSlotFresh : plan) (TagTm : ord) (e : es) = substE Zero (typeRepl TSize0) e : pushCloseCoEs plan ord es
pushCloseCoEs (CCSlotClose tgt : plan) (TagTm : ord) (e : es) = ECloseCo tgt e : pushCloseCoEs plan ord es
pushCloseCoEs (_ : plan) (TagTm : ord) [] = pushCloseCoEs plan ord []

-- | Decomposition of a type-argument list into a single slot mentioning index @x@.
data VaryingArgSplit = VaryingArgSplit (List Ty) Ty (List Ty)
    deriving (Eq, Show)

-- | Split a type-argument list around the unique argument mentioning @x@.
splitVaryingArg :: Nat -> List Ty -> Maybe VaryingArgSplit
splitVaryingArg _ [] = Nothing
splitVaryingArg x (a : as) =
    splitVaryingArgCombine a as (freshFlagTy x a) (freshFlagTys x as) (splitVaryingArg x as)

splitVaryingArgCombine :: Ty -> List Ty -> Bool -> Bool -> Maybe VaryingArgSplit -> Maybe VaryingArgSplit
splitVaryingArgCombine a _ True _ (Just (VaryingArgSplit pre mid post)) = Just (VaryingArgSplit (a : pre) mid post)
splitVaryingArgCombine _ _ True _ Nothing = Nothing
splitVaryingArgCombine a as False True _ = Just (VaryingArgSplit [] a as)
splitVaryingArgCombine _ _ False False _ = Nothing

-- | Extract the 'SizeSort' of parameter @k@ of declaration @d@, if it is a size parameter.
declSizeSortAt :: Sig -> Nat -> Nat -> Maybe SizeSort
declSizeSortAt sig d k = declSizeSortOf (nthMay sig d) k

declSizeSortOf :: Maybe Decl -> Nat -> Maybe SizeSort
declSizeSortOf (Just (MkDecl ks _)) k = kindSizeSort (nthMay ks k)
declSizeSortOf (Just (MkCoDecl ks _)) k = kindSizeSort (nthMay ks k)
declSizeSortOf _ _ = Nothing

kindSizeSort :: Maybe Kind -> Maybe SizeSort
kindSizeSort (Just (KTy (KClassVal _) TSize)) = Just SortSize
kindSizeSort (Just (KTy (KClassVal _) TExtSize)) = Just SortExtSize
kindSizeSort _ = Nothing

-- | Return reflexivity when @x@ is fresh in @t@, otherwise the synthesized monotonicity witness.
liftSizeMonoOrRefl :: SizeSort -> List Arg -> Ty -> SizeOrdEv -> Bool -> SizeOrdEv
liftSizeMonoOrRefl sOut envLo t _ True = SOrdReflLe sOut (substParamsD Zero envLo t)
liftSizeMonoOrRefl _ _ _ ev False = ev

{- | Lift a monotone size inequality @envLo[x] <=# envHi[x]@ through a size
expression @t@ of output sort @sOut@.
-}
liftSizeMonoEv :: Nat -> SizeSort -> List Arg -> List Arg -> SizeOrdEv -> Ty -> SizeOrdEv
liftSizeMonoEv x sOut envLo _ ev (TVar y) =
    liftSizeMonoOrRefl sOut envLo (TVar y) ev (freshFlagTy x (TVar y))
liftSizeMonoEv x _ envLo envHi ev (TSizeUp t0) =
    liftSizeMonoOrRefl SortSize envLo (TSizeUp t0) (SOrdUpMonoLe (liftSizeMonoEv x SortSize envLo envHi ev t0)) (freshFlagTy x (TSizeUp t0))
liftSizeMonoEv x _ envLo envHi ev (TSizeFin t0) =
    liftSizeMonoOrRefl SortExtSize envLo (TSizeFin t0) (SOrdFinMonoLe (liftSizeMonoEv x SortSize envLo envHi ev t0)) (freshFlagTy x (TSizeFin t0))
liftSizeMonoEv x _ envLo envHi ev (TSizeMax t1 t2) =
    liftSizeMonoOrRefl
        SortSize
        envLo
        (TSizeMax t1 t2)
        ( SOrdMaxLubLe
            (SOrdTransLe SortSize (liftSizeMonoEv x SortSize envLo envHi ev t1) (SOrdMaxL (substParamsD Zero envHi t1) (substParamsD Zero envHi t2)))
            (SOrdTransLe SortSize (liftSizeMonoEv x SortSize envLo envHi ev t2) (SOrdMaxR (substParamsD Zero envHi t1) (substParamsD Zero envHi t2)))
        )
        (freshFlagTy x (TSizeMax t1 t2))
liftSizeMonoEv _ sOut envLo _ _ TMatchability = SOrdReflLe sOut (substParamsD Zero envLo TMatchability)
liftSizeMonoEv _ sOut envLo _ _ TMultiplicity = SOrdReflLe sOut (substParamsD Zero envLo TMultiplicity)
liftSizeMonoEv _ sOut envLo _ _ TMultOne = SOrdReflLe sOut (substParamsD Zero envLo TMultOne)
liftSizeMonoEv _ sOut envLo _ _ TMultMany = SOrdReflLe sOut (substParamsD Zero envLo TMultMany)
liftSizeMonoEv _ sOut envLo _ _ (TMultMul p q) = SOrdReflLe sOut (substParamsD Zero envLo (TMultMul p q))
liftSizeMonoEv _ sOut envLo _ _ TSize = SOrdReflLe sOut (substParamsD Zero envLo TSize)
liftSizeMonoEv _ sOut envLo _ _ TExtSize = SOrdReflLe sOut (substParamsD Zero envLo TExtSize)
liftSizeMonoEv _ sOut envLo _ _ TSize0 = SOrdReflLe sOut (substParamsD Zero envLo TSize0)
liftSizeMonoEv _ sOut envLo _ _ TSizeInfty = SOrdReflLe sOut (substParamsD Zero envLo TSizeInfty)
liftSizeMonoEv _ sOut envLo _ _ (TSizeLt s i j) = SOrdReflLe sOut (substParamsD Zero envLo (TSizeLt s i j))
liftSizeMonoEv _ sOut envLo _ _ (TSizeLe s i j) = SOrdReflLe sOut (substParamsD Zero envLo (TSizeLe s i j))
liftSizeMonoEv _ sOut envLo _ _ (TSizeSub a b) = SOrdReflLe sOut (substParamsD Zero envLo (TSizeSub a b))
liftSizeMonoEv _ sOut envLo _ _ (TDelayed s mf i f) = SOrdReflLe sOut (substParamsD Zero envLo (TDelayed s mf i f))
liftSizeMonoEv _ sOut envLo _ _ (TSizeArr p b) = SOrdReflLe sOut (substParamsD Zero envLo (TSizeArr p b))
liftSizeMonoEv _ sOut envLo _ _ TSort = SOrdReflLe sOut (substParamsD Zero envLo TSort)
liftSizeMonoEv _ sOut envLo _ _ (TTypeHead s r) = SOrdReflLe sOut (substParamsD Zero envLo (TTypeHead s r))
liftSizeMonoEv _ sOut envLo _ _ TLevity = SOrdReflLe sOut (substParamsD Zero envLo TLevity)
liftSizeMonoEv _ sOut envLo _ _ (TLevVal l) = SOrdReflLe sOut (substParamsD Zero envLo (TLevVal l))
liftSizeMonoEv _ sOut envLo _ _ TRuntimeRep = SOrdReflLe sOut (substParamsD Zero envLo TRuntimeRep)
liftSizeMonoEv _ sOut envLo _ _ (TRepBoxed l) = SOrdReflLe sOut (substParamsD Zero envLo (TRepBoxed l))
liftSizeMonoEv _ sOut envLo _ _ (TRepScalar sr) = SOrdReflLe sOut (substParamsD Zero envLo (TRepScalar sr))
liftSizeMonoEv _ sOut envLo _ _ (TRepTuple rs) = SOrdReflLe sOut (substParamsD Zero envLo (TRepTuple rs))
liftSizeMonoEv _ sOut envLo _ _ (TRepSum rs) = SOrdReflLe sOut (substParamsD Zero envLo (TRepSum rs))
liftSizeMonoEv _ sOut envLo _ _ (TStatePrim s) = SOrdReflLe sOut (substParamsD Zero envLo (TStatePrim s))
liftSizeMonoEv _ sOut envLo _ _ (TUnboxedTuple rs ts) = SOrdReflLe sOut (substParamsD Zero envLo (TUnboxedTuple rs ts))
liftSizeMonoEv _ sOut envLo _ _ (TUnboxedSum rs ts) = SOrdReflLe sOut (substParamsD Zero envLo (TUnboxedSum rs ts))
liftSizeMonoEv _ sOut envLo _ _ (TArr tm mf mp h1 h2 a b) = SOrdReflLe sOut (substParamsD Zero envLo (TArr tm mf mp h1 h2 a b))
liftSizeMonoEv _ sOut envLo _ _ (TAll tm mf k b) = SOrdReflLe sOut (substParamsD Zero envLo (TAll tm mf k b))
liftSizeMonoEv _ sOut envLo _ _ (TExists fl k b) = SOrdReflLe sOut (substParamsD Zero envLo (TExists fl k b))
liftSizeMonoEv _ sOut envLo _ _ (TPi tm vis mp a b) = SOrdReflLe sOut (substParamsD Zero envLo (TPi tm vis mp a b))
liftSizeMonoEv _ sOut envLo _ _ (TCoArr k1 k2 a b c) = SOrdReflLe sOut (substParamsD Zero envLo (TCoArr k1 k2 a b c))
liftSizeMonoEv _ sOut envLo _ _ (TCoArrR a b c) = SOrdReflLe sOut (substParamsD Zero envLo (TCoArrR a b c))
liftSizeMonoEv _ sOut envLo _ _ (TCon d) = SOrdReflLe sOut (substParamsD Zero envLo (TCon d))
liftSizeMonoEv _ sOut envLo _ _ (TFam f as) = SOrdReflLe sOut (substParamsD Zero envLo (TFam f as))
liftSizeMonoEv _ sOut envLo _ _ (THidden e) = SOrdReflLe sOut (substParamsD Zero envLo (THidden e))
liftSizeMonoEv _ sOut envLo _ _ (TPrim p) = SOrdReflLe sOut (substParamsD Zero envLo (TPrim p))
liftSizeMonoEv _ sOut envLo _ _ (TSolo a) = SOrdReflLe sOut (substParamsD Zero envLo (TSolo a))
liftSizeMonoEv _ sOut envLo _ _ (TApp f a) = SOrdReflLe sOut (substParamsD Zero envLo (TApp f a))
liftSizeMonoEv _ sOut envLo _ _ (TCast t kc) = SOrdReflLe sOut (substParamsD Zero envLo (TCast t kc))
liftSizeMonoEv _ sOut envLo _ _ (TCApp t co) = SOrdReflLe sOut (substParamsD Zero envLo (TCApp t co))
liftSizeMonoEv _ sOut envLo _ _ (TPro d c ps fs) = SOrdReflLe sOut (substParamsD Zero envLo (TPro d c ps fs))
liftSizeMonoEv _ sOut envLo _ _ (TTm e) = SOrdReflLe sOut (substParamsD Zero envLo (TTm e))

-- | Transport a constructor 'SSizeOrd' witness across polarized size subtyping.
pushSizeSubOrd :: VarianceDir -> Nat -> List Arg -> List Arg -> SizeOrdEv -> SizeOrdRel -> SizeSort -> Ty -> Ty -> SizeOrdEv -> SizeOrdEv
pushSizeSubOrd VarCov x envA envB ev SizeLt s _ r ordEv =
    SOrdTransLtLe s ordEv (liftSizeMonoEv x s envA envB ev r)
pushSizeSubOrd VarCov x envA envB ev SizeLe s _ r ordEv =
    SOrdTransLe s ordEv (liftSizeMonoEv x s envA envB ev r)
pushSizeSubOrd VarContra x envA envB ev SizeLt s l _ ordEv =
    SOrdTransLeLt s (liftSizeMonoEv x SortSize envB envA ev l) ordEv
pushSizeSubOrd VarContra x envA envB ev SizeLe s l _ ordEv =
    SOrdTransLe s (liftSizeMonoEv x s envB envA ev l) ordEv

-- | Return reflexivity when @x@ is fresh in @f@, otherwise the synthesized subtyping witness.
pushSizeSubOrRefl :: List Arg -> Ty -> SizeSubEv -> Bool -> SizeSubEv
pushSizeSubOrRefl envA f _ True = SubRefl (substParamsD Zero envA f)
pushSizeSubOrRefl _ _ sc False = sc

pushSizeSubSpine :: Sig -> Nat -> VarianceDir -> List Arg -> List Arg -> SizeOrdEv -> Ty -> ConSpine -> SizeSubEv
pushSizeSubSpine sig x dir envA envB ev f (IsConSpine d' args) =
    pushSizeSubSplit sig x dir envA envB ev f d' (splitVaryingArg x args)
pushSizeSubSpine _ _ _ envA _ _ f IsCastSpine = SubRefl (substParamsD Zero envA f)
pushSizeSubSpine _ _ _ envA _ _ f NoConSpine = SubRefl (substParamsD Zero envA f)

pushSizeSubSplit :: Sig -> Nat -> VarianceDir -> List Arg -> List Arg -> SizeOrdEv -> Ty -> Nat -> Maybe VaryingArgSplit -> SizeSubEv
pushSizeSubSplit sig x dir envA envB ev f d' (Just (VaryingArgSplit pre' mid' post')) =
    pushSizeSubSort x dir envA envB ev f d' pre' mid' post' (declSizeSortAt sig d' (lenTys pre'))
pushSizeSubSplit _ _ _ envA _ _ f _ Nothing = SubRefl (substParamsD Zero envA f)

pushSizeSubSort :: Nat -> VarianceDir -> List Arg -> List Arg -> SizeOrdEv -> Ty -> Nat -> List Ty -> Ty -> List Ty -> Maybe SizeSort -> SizeSubEv
pushSizeSubSort x VarCov envA envB ev _ d' pre' mid' post' (Just s') =
    SubCov
        s'
        d'
        (substParamsListD Zero envA pre')
        (substParamsListD Zero envA post')
        (substParamsD Zero envA mid')
        (substParamsD Zero envB mid')
        (liftSizeMonoEv x s' envA envB ev mid')
pushSizeSubSort x VarContra envA envB ev _ d' pre' mid' post' (Just s') =
    SubContra
        s'
        d'
        (substParamsListD Zero envA pre')
        (substParamsListD Zero envA post')
        (substParamsD Zero envA mid')
        (substParamsD Zero envB mid')
        (liftSizeMonoEv x s' envB envA ev mid')
pushSizeSubSort _ _ envA _ _ f _ _ _ _ Nothing = SubRefl (substParamsD Zero envA f)

{- | Synthesize the polarized 'SizeSubEv' coercing @substParamsD Zero envA f@
to @substParamsD Zero envB f@ along @ev@ (which witnesses @envA[x] <=# envB[x]@
under 'VarCov' and @envB[x] <=# envA[x]@ under 'VarContra').
-}
pushSizeSubTy :: Sig -> Nat -> VarianceDir -> List Arg -> List Arg -> SizeOrdEv -> Ty -> SizeSubEv
pushSizeSubTy sig x dir envA envB ev (TArr tm mf mp h1 h2 a b) =
    pushSizeSubOrRefl
        envA
        (TArr tm mf mp h1 h2 a b)
        ( SubFun
            tm
            (substParamsD Zero envA mf)
            (substParamsD Zero envA mp)
            (pushSizeSubTy sig x (flipVarDir dir) envB envA ev a)
            (pushSizeSubTy sig x dir envA envB ev b)
        )
        (freshFlagTy x (TArr tm mf mp h1 h2 a b))
pushSizeSubTy _ x _ envA envB ev (TDelayed s mf bound fn) =
    pushSizeSubOrRefl
        envA
        (TDelayed s mf bound fn)
        ( SubDelay
            s
            (substParamsD Zero envA bound)
            (substParamsD Zero envB bound)
            (substParamsD Zero envA fn)
            (substParamsD Zero envA fn)
            (liftSizeMonoEv x s envB envA ev bound)
            (SubRefl (TApp (shiftTy Zero (shiftTy Zero (substParamsD Zero envA fn))) (TVar (Succ Zero))))
        )
        (freshFlagTy x (TDelayed s mf bound fn))
pushSizeSubTy sig x dir envA envB ev (TApp f1 f2) =
    pushSizeSubOrRefl
        envA
        (TApp f1 f2)
        (pushSizeSubSpine sig x dir envA envB ev (TApp f1 f2) (tConSpine (TApp f1 f2)))
        (freshFlagTy x (TApp f1 f2))
pushSizeSubTy _ _ _ envA _ _ (TVar y) = SubRefl (substParamsD Zero envA (TVar y))
pushSizeSubTy _ _ _ envA _ _ TMatchability = SubRefl (substParamsD Zero envA TMatchability)
pushSizeSubTy _ _ _ envA _ _ TMultiplicity = SubRefl (substParamsD Zero envA TMultiplicity)
pushSizeSubTy _ _ _ envA _ _ TMultOne = SubRefl (substParamsD Zero envA TMultOne)
pushSizeSubTy _ _ _ envA _ _ TMultMany = SubRefl (substParamsD Zero envA TMultMany)
pushSizeSubTy _ _ _ envA _ _ (TMultMul p q) = SubRefl (substParamsD Zero envA (TMultMul p q))
pushSizeSubTy _ _ _ envA _ _ TSize = SubRefl (substParamsD Zero envA TSize)
pushSizeSubTy _ _ _ envA _ _ TExtSize = SubRefl (substParamsD Zero envA TExtSize)
pushSizeSubTy _ _ _ envA _ _ TSize0 = SubRefl (substParamsD Zero envA TSize0)
pushSizeSubTy _ _ _ envA _ _ (TSizeUp i) = SubRefl (substParamsD Zero envA (TSizeUp i))
pushSizeSubTy _ _ _ envA _ _ (TSizeMax i j) = SubRefl (substParamsD Zero envA (TSizeMax i j))
pushSizeSubTy _ _ _ envA _ _ (TSizeFin i) = SubRefl (substParamsD Zero envA (TSizeFin i))
pushSizeSubTy _ _ _ envA _ _ TSizeInfty = SubRefl (substParamsD Zero envA TSizeInfty)
pushSizeSubTy _ _ _ envA _ _ (TSizeLt s i j) = SubRefl (substParamsD Zero envA (TSizeLt s i j))
pushSizeSubTy _ _ _ envA _ _ (TSizeLe s i j) = SubRefl (substParamsD Zero envA (TSizeLe s i j))
pushSizeSubTy _ _ _ envA _ _ (TSizeSub a b) = SubRefl (substParamsD Zero envA (TSizeSub a b))
pushSizeSubTy _ _ _ envA _ _ (TSizeArr p b) = SubRefl (substParamsD Zero envA (TSizeArr p b))
pushSizeSubTy _ _ _ envA _ _ TSort = SubRefl (substParamsD Zero envA TSort)
pushSizeSubTy _ _ _ envA _ _ (TTypeHead s r) = SubRefl (substParamsD Zero envA (TTypeHead s r))
pushSizeSubTy _ _ _ envA _ _ TLevity = SubRefl (substParamsD Zero envA TLevity)
pushSizeSubTy _ _ _ envA _ _ (TLevVal l) = SubRefl (substParamsD Zero envA (TLevVal l))
pushSizeSubTy _ _ _ envA _ _ TRuntimeRep = SubRefl (substParamsD Zero envA TRuntimeRep)
pushSizeSubTy _ _ _ envA _ _ (TRepBoxed l) = SubRefl (substParamsD Zero envA (TRepBoxed l))
pushSizeSubTy _ _ _ envA _ _ (TRepScalar sr) = SubRefl (substParamsD Zero envA (TRepScalar sr))
pushSizeSubTy _ _ _ envA _ _ (TRepTuple rs) = SubRefl (substParamsD Zero envA (TRepTuple rs))
pushSizeSubTy _ _ _ envA _ _ (TRepSum rs) = SubRefl (substParamsD Zero envA (TRepSum rs))
pushSizeSubTy _ _ _ envA _ _ (TStatePrim s) = SubRefl (substParamsD Zero envA (TStatePrim s))
pushSizeSubTy _ _ _ envA _ _ (TUnboxedTuple rs ts) = SubRefl (substParamsD Zero envA (TUnboxedTuple rs ts))
pushSizeSubTy _ _ _ envA _ _ (TUnboxedSum rs ts) = SubRefl (substParamsD Zero envA (TUnboxedSum rs ts))
pushSizeSubTy _ _ _ envA _ _ (TAll tm mf k b) = SubRefl (substParamsD Zero envA (TAll tm mf k b))
pushSizeSubTy _ _ _ envA _ _ (TExists fl k b) = SubRefl (substParamsD Zero envA (TExists fl k b))
pushSizeSubTy _ _ _ envA _ _ (TPi tm vis mp a b) = SubRefl (substParamsD Zero envA (TPi tm vis mp a b))
pushSizeSubTy _ _ _ envA _ _ (TCoArr k1 k2 a b c) = SubRefl (substParamsD Zero envA (TCoArr k1 k2 a b c))
pushSizeSubTy _ _ _ envA _ _ (TCoArrR a b c) = SubRefl (substParamsD Zero envA (TCoArrR a b c))
pushSizeSubTy _ _ _ envA _ _ (TCon d) = SubRefl (substParamsD Zero envA (TCon d))
pushSizeSubTy _ _ _ envA _ _ (TFam f as) = SubRefl (substParamsD Zero envA (TFam f as))
pushSizeSubTy _ _ _ envA _ _ (THidden e) = SubRefl (substParamsD Zero envA (THidden e))
pushSizeSubTy _ _ _ envA _ _ (TPrim p) = SubRefl (substParamsD Zero envA (TPrim p))
pushSizeSubTy _ _ _ envA _ _ (TSolo a) = SubRefl (substParamsD Zero envA (TSolo a))
pushSizeSubTy _ _ _ envA _ _ (TCast t kc) = SubRefl (substParamsD Zero envA (TCast t kc))
pushSizeSubTy _ _ _ envA _ _ (TCApp t co) = SubRefl (substParamsD Zero envA (TCApp t co))
pushSizeSubTy _ _ _ envA _ _ (TPro d c ps fs) = SubRefl (substParamsD Zero envA (TPro d c ps fs))
pushSizeSubTy _ _ _ envA _ _ (TTm e) = SubRefl (substParamsD Zero envA (TTm e))

-- | Push 'SubCov' or 'SubContra' across a constructor's evidence list @kos@.
pushSizeSubKos :: VarianceDir -> Nat -> List Arg -> List Arg -> SizeOrdEv -> List Slot -> List Ty -> List RArg -> List Expr -> List RArg
pushSizeSubKos _ _ _ _ _ [] _ _ _ = []
pushSizeSubKos dir x envA envB ev (SEx _ : slots) (ty : xs) kos es =
    pushSizeSubKos dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es
pushSizeSubKos dir x envA envB ev (SEx _ : slots) [] kos es =
    pushSizeSubKos dir (Succ x) envA envB ev slots [] kos es
pushSizeSubKos dir x envA envB ev (SEq _ _ _ : slots) xs (ko@(RANom c) : kos) es =
    ko : pushSizeSubKos dir (Succ x) (ArgCo c : envA) (ArgCo c : envB) ev slots xs kos es
pushSizeSubKos dir x envA envB ev (SEq _ _ _ : slots) xs (ko : kos) es =
    ko : pushSizeSubKos dir (Succ x) envA envB ev slots xs kos es
pushSizeSubKos _ _ _ _ _ (SEq _ _ _ : _) _ [] _ = []
pushSizeSubKos dir x envA envB ev (SEqR _ : slots) xs (ko : kos) es =
    ko : pushSizeSubKos dir x envA envB ev slots xs kos es
pushSizeSubKos _ _ _ _ _ (SEqR _ : _) _ [] _ = []
pushSizeSubKos dir x envA envB ev (SPrimField _ : slots) xs kos (_ : es) =
    pushSizeSubKos dir x envA envB ev slots xs kos es
pushSizeSubKos dir x envA envB ev (SPrimField _ : slots) xs kos [] =
    pushSizeSubKos dir x envA envB ev slots xs kos []
pushSizeSubKos dir x envA envB ev (SSizeOrd rel s l r : slots) xs (RASizeOrd ordEv : kos) es =
    RASizeOrd (pushSizeSubOrd dir x envA envB ev rel s l r ordEv) : pushSizeSubKos dir x envA envB ev slots xs kos es
pushSizeSubKos dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (ko : kos) es =
    ko : pushSizeSubKos dir x envA envB ev slots xs kos es
pushSizeSubKos _ _ _ _ _ (SSizeOrd _ _ _ _ : _) _ [] _ = []
pushSizeSubKos dir x envA envB ev (SField _ _ : slots) xs kos (e : es) =
    pushSizeSubKos dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es
pushSizeSubKos dir x envA envB ev (SField _ _ : slots) xs kos [] =
    pushSizeSubKos dir (Succ x) envA envB ev slots xs kos []

-- | Wrap a constructor field expression with its polarized size coercion unless index @x@ is fresh.
pushSizeSubFieldExpr :: Sig -> Nat -> VarianceDir -> List Arg -> List Arg -> SizeOrdEv -> Ty -> Expr -> Bool -> Expr
pushSizeSubFieldExpr _ _ _ _ _ _ _ e True = e
pushSizeSubFieldExpr sig x dir envA envB ev f e False = ECoerceSize e (pushSizeSubTy sig x dir envA envB ev f)

-- | Push 'SubCov' or 'SubContra' across a constructor's field expression list @es@.
pushSizeSubEs :: Sig -> VarianceDir -> Nat -> List Arg -> List Arg -> SizeOrdEv -> List Slot -> List Ty -> List RArg -> List Expr -> List Expr
pushSizeSubEs _ _ _ _ _ _ [] _ _ _ = []
pushSizeSubEs sig dir x envA envB ev (SEx _ : slots) (ty : xs) kos es =
    pushSizeSubEs sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es
pushSizeSubEs sig dir x envA envB ev (SEx _ : slots) [] kos es =
    pushSizeSubEs sig dir (Succ x) envA envB ev slots [] kos es
pushSizeSubEs sig dir x envA envB ev (SEq _ _ _ : slots) xs (RANom c : kos) es =
    pushSizeSubEs sig dir (Succ x) (ArgCo c : envA) (ArgCo c : envB) ev slots xs kos es
pushSizeSubEs sig dir x envA envB ev (SEq _ _ _ : slots) xs (_ : kos) es =
    pushSizeSubEs sig dir (Succ x) envA envB ev slots xs kos es
pushSizeSubEs sig dir x envA envB ev (SEq _ _ _ : slots) xs [] es =
    pushSizeSubEs sig dir (Succ x) envA envB ev slots xs [] es
pushSizeSubEs sig dir x envA envB ev (SEqR _ : slots) xs (_ : kos) es =
    pushSizeSubEs sig dir x envA envB ev slots xs kos es
pushSizeSubEs sig dir x envA envB ev (SEqR _ : slots) xs [] es =
    pushSizeSubEs sig dir x envA envB ev slots xs [] es
pushSizeSubEs sig dir x envA envB ev (SPrimField _ : slots) xs kos (e : es) =
    e : pushSizeSubEs sig dir x envA envB ev slots xs kos es
pushSizeSubEs _ _ _ _ _ _ (SPrimField _ : _) _ _ [] = []
pushSizeSubEs sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es =
    pushSizeSubEs sig dir x envA envB ev slots xs kos es
pushSizeSubEs sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs [] es =
    pushSizeSubEs sig dir x envA envB ev slots xs [] es
pushSizeSubEs sig dir x envA envB ev (SField _ f : slots) xs kos (e : es) =
    pushSizeSubFieldExpr sig x dir envA envB ev f e (freshFlagTy x f)
        : pushSizeSubEs sig dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es
pushSizeSubEs _ _ _ _ _ _ (SField _ _ : _) _ _ [] = []
