{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Scope preservation for every raw step from a finite local input.
module DHCore.Dep.Indexed.Reduce.Lift (ScopedCtx (..), checkScopedCtx, liftStep) where

import DHCore.Arith (plusSucc, plusZero)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Fixed (fixedE, recoverE)
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), WkOk (..), wkEAt (..), wkEntryAt (..), wkExtOk)
import DHCore.Dep.Logical.WkStep (stepWkOk)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (CtxAgree (..), Step, stepUniqueAgree)
import DHCore.Dep.Syntax qualified as R
import DHCore.Dep.Typing (Entry (..), lenCtx (..), shiftEntry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Every entry in @g@ has no free variables beyond the entries below it.
type ScopedCtx :: List Entry -> Type
data ScopedCtx g where
    ScopedNil :: ScopedCtx []
    ScopedCons :: shiftEntry (lenCtx g) en :~: en -> ScopedCtx g -> ScopedCtx (en : g)

-- | Check that one context entry has no free variables at or above depth @n@.
checkScopedEntry :: foreach (n :: Nat) (en :: Entry) -> Maybe (shiftEntry n en :~: en)
checkScopedEntry n (EType k) = case eqKind (R.shiftKind n k) k of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ETerm a) = case eqTy (R.shiftTy n a) a of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ERet a) = case eqTy (R.shiftTy n a) a of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ETypeR d) = case eqTy (R.shiftTy n d) d of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ECoer a b) = case eqTy (R.shiftTy n a) a of
    Just Refl -> case eqTy (R.shiftTy n b) b of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedEntry n (ECoerR a b) = case eqTy (R.shiftTy n a) a of
    Just Refl -> case eqTy (R.shiftTy n b) b of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedEntry n (ESizeOrd p) = case eqTy (R.shiftTy n p) p of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ESizeSub a b) = case eqTy (R.shiftTy n a) a of
    Just Refl -> case eqTy (R.shiftTy n b) b of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing

-- | Check that every entry of a context is scoped in the entries below it.
checkScopedCtx :: foreach (g :: List Entry) -> Maybe (ScopedCtx g)
checkScopedCtx [] = Just ScopedNil
checkScopedCtx (en : g) = case checkScopedEntry (lenCtx g) en of
    Just eq -> case checkScopedCtx g of
        Just sc -> Just (ScopedCons eq sc)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Weakening that lifts past every entry of @g@ and inserts one entry at the bottom.
wkEnd :: List Entry -> Wk
wkEnd [] = WkStep WkId
wkEnd (_ : g) = WkLift (wkEnd g)

-- | Acting with 'wkEnd' on an expression at cutoff @c@ shifts at @plus c (lenCtx g)@.
wkEndShiftE ::
    foreach (g :: List Entry) (c :: Nat) (e :: R.Expr) ->
    wkEAt (wkEnd g) c e :~: R.shiftE (plus c (lenCtx g)) e
wkEndShiftE [] c _ = case plusZero c of Refl -> Refl
wkEndShiftE (_ : g) c e =
    case wkEndShiftE g (Succ c) e of
        Refl -> case plusSucc c (lenCtx g) of Refl -> Refl

-- | Acting with 'wkEnd' on an entry at cutoff @c@ shifts at @plus c (lenCtx g)@.
wkEndShiftEntry ::
    foreach (g :: List Entry) (c :: Nat) (en :: Entry) ->
    wkEntryAt (wkEnd g) c en :~: shiftEntry (plus c (lenCtx g)) en
wkEndShiftEntry [] c _ = case plusZero c of Refl -> Refl
wkEndShiftEntry (_ : g) c en =
    case wkEndShiftEntry g (Succ c) en of
        Refl -> case plusSucc c (lenCtx g) of Refl -> Refl

-- | Bottom-weakened context @g'@ together with 'WkOk' and 'CtxAgree' witnesses.
type ScopedWkEnd :: List Entry -> Type
data ScopedWkEnd g where
    MkScopedWkEnd ::
        forall g g'.
        WkOk (wkEnd g) g' g ->
        CtxAgree g' g ->
        ScopedWkEnd g

-- | Build the bottom weakening 'WkOk' and context agreement for any scoped context.
scopedWkEnd :: foreach (g :: List Entry) -> ScopedCtx g -> foreach (b :: Entry) -> ScopedWkEnd g
scopedWkEnd [] ScopedNil b = MkScopedWkEnd (wkExtOk (ExtStep b ExtId)) CtxAgreeNilR
scopedWkEnd (en : g) (ScopedCons eq sc) b =
    case scopedWkEnd g sc b of
        MkScopedWkEnd wo ag ->
            case wkEndShiftEntry g Zero en of
                Refl -> case eq of
                    Refl -> MkScopedWkEnd (WkOkLift wo) (CtxAgreeCons ag)

{- Note [Recovering the finite target of a step]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A shift above a scoped local context @g@ fixes both the source expression and
every entry of @g@. 'scopedWkEnd' constructs the bottom weakening
@WkOk (wkEnd g) g' g@ using 'WkExt' ('ExtStep' 'ExtId') at the base case and
'WkOkLift' at each scoped entry, together with @CtxAgree g' g@. Weakening the
step via 'stepWkOk' produces a step in @g'@ from the same raw source to
@shiftE n target@. 'stepUniqueAgree' compares the weakened step in @g'@
directly against the original step in @g@, proving @shiftE n target :~: target@
without a separate bottom-append weakening pass. The fixed-point witness
'recoverE' then recovers that target in the local context.
-}
liftStep ::
    foreach (n :: Nat) (sig :: Sig) (g :: List Entry) ->
    lenCtx g :~: n ->
    ScopedCtx g ->
    foreach (source :: Expr (Bounds n n)) (target :: R.Expr) ->
    Step sig g (forgetE source) target ->
    ImageE (Bounds n n) target
liftStep n sig g Refl sc source target st =
    case scopedWkEnd g sc (EType (R.KTy R.KClassSort (R.TTypeHead R.SortType (R.TRepBoxed (R.TLevVal R.LevLifted))))) of
        MkScopedWkEnd wo ag ->
            case wkEndShiftE g Zero (forgetE source) of
                Refl -> case wkEndShiftE g Zero target of
                    Refl -> case fixedE n source of
                        Refl ->
                            recoverE
                                n
                                target
                                (stepUniqueAgree ag (stepWkOk sig (wkEnd g) g (forgetE source) wo st) st)
