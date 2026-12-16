{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Parallel term substitution and evaluation congruences for sized expressions.
module DHCore.Dep.Sized.NbE.ExprSubstitution (
    SSub (..),
    evalSSub (..),
    lookupParSubstSExprs,
    parSubstIdAt,
    parSubstSExpr (..),
    parSubstSExprs (..),
    sStepsAppL,
    sStepsCaseScrut,
    sStepsForceCong,
    sStepsFstScrut,
    sStepsIfScrut,
    sStepsLeAppCong,
    sStepsListCaseScrut,
    sStepsLtAppCong,
    sStepsNatCaseScrut,
    sStepsSAppCong,
    sStepsSndScrut,
    sStepsTAppCong,
    substParSubst,
) where

import DHCore.Arith (
    Dich (..),
    Tri (..),
    dich,
    leSuccR,
    shiftVarGe,
    shiftVarLt,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
    tri,
 )
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Sized.Typing (
    SExpr (..),
    SStep (..),
    SStepsTo,
    shiftSExpr (..),
    shiftSExprs (..),
    substSExpr (..),
    substSExprs (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), leTrans)
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Congruence helpers lifting 'SStepsTo' through evaluation contexts.
sStepsIfScrut :: SStepsTo e e' -> SStepsTo (SEIf e t f) (SEIf e' t f)
sStepsIfScrut StarRefl = StarRefl
sStepsIfScrut (StarStep s rest) = StarStep (SSIfScrut s) (sStepsIfScrut rest)

sStepsNatCaseScrut :: SStepsTo e e' -> SStepsTo (SENatCase e z sn) (SENatCase e' z sn)
sStepsNatCaseScrut StarRefl = StarRefl
sStepsNatCaseScrut (StarStep s rest) = StarStep (SSNatCaseScrut s) (sStepsNatCaseScrut rest)

sStepsFstScrut :: SStepsTo p p' -> SStepsTo (SEFst p) (SEFst p')
sStepsFstScrut StarRefl = StarRefl
sStepsFstScrut (StarStep s rest) = StarStep (SSFstScrut s) (sStepsFstScrut rest)

sStepsSndScrut :: SStepsTo p p' -> SStepsTo (SESnd p) (SESnd p')
sStepsSndScrut StarRefl = StarRefl
sStepsSndScrut (StarStep s rest) = StarStep (SSSndScrut s) (sStepsSndScrut rest)

sStepsAppL :: SStepsTo f f' -> SStepsTo (SEApp f e) (SEApp f' e)
sStepsAppL StarRefl = StarRefl
sStepsAppL (StarStep s rest) = StarStep (SSAppL s) (sStepsAppL rest)

sStepsSAppCong :: SStepsTo f f' -> SStepsTo (SESApp f) (SESApp f')
sStepsSAppCong StarRefl = StarRefl
sStepsSAppCong (StarStep s rest) = StarStep (SSSAppCong s) (sStepsSAppCong rest)

sStepsLtAppCong :: SStepsTo f f' -> SStepsTo (SELtApp f) (SELtApp f')
sStepsLtAppCong StarRefl = StarRefl
sStepsLtAppCong (StarStep s rest) = StarStep (SSLtAppCong s) (sStepsLtAppCong rest)

sStepsLeAppCong :: SStepsTo f f' -> SStepsTo (SELeApp f) (SELeApp f')
sStepsLeAppCong StarRefl = StarRefl
sStepsLeAppCong (StarStep s rest) = StarStep (SSLeAppCong s) (sStepsLeAppCong rest)

sStepsForceCong :: SStepsTo e e' -> SStepsTo (SEForce e) (SEForce e')
sStepsForceCong StarRefl = StarRefl
sStepsForceCong (StarStep s rest) = StarStep (SSForceCong s) (sStepsForceCong rest)

sStepsListCaseScrut :: SStepsTo e e' -> SStepsTo (SEListCase e n cs) (SEListCase e' n cs)
sStepsListCaseScrut StarRefl = StarRefl
sStepsListCaseScrut (StarStep s rest) = StarStep (SSListCaseScrut s) (sStepsListCaseScrut rest)

sStepsCaseScrut :: SStepsTo e e' -> SStepsTo (SECase e alts) (SECase e' alts)
sStepsCaseScrut StarRefl = StarRefl
sStepsCaseScrut (StarStep s rest) = StarStep (SSCaseScrut s) (sStepsCaseScrut rest)

sStepsTAppCong :: SStepsTo f f' -> SStepsTo (SETApp f) (SETApp f')
sStepsTAppCong StarRefl = StarRefl
sStepsTAppCong (StarStep s rest) = StarStep (SSTAppCong s) (sStepsTAppCong rest)

-- | First-order parallel term substitution over 'SExpr'.
data SSub
    = SSubId
    | SSubCons SExpr SSub
    | SSubLift SSub
    deriving (Eq, Show)

-- | Helper evaluating 'SSubCons' at a de Bruijn index.
evalSSubCons :: SExpr -> SSub -> Nat -> SExpr
evalSSubCons e _ Zero = e
evalSSubCons _ s (Succ x) = evalSSub s x

-- | Helper evaluating 'SSubLift' at a de Bruijn index.
evalSSubLift :: SSub -> Nat -> SExpr
evalSSubLift _ Zero = SEVar Zero
evalSSubLift s (Succ x) = shiftSExpr Zero (evalSSub s x)

-- | Evaluate a parallel term substitution on variable @x@.
evalSSub :: SSub -> Nat -> SExpr
evalSSub SSubId x = SEVar x
evalSSub (SSubCons e s) x = evalSSubCons e s x
evalSSub (SSubLift s) x = evalSSubLift s x

-- | Lift a parallel term substitution under @c@ binders.
liftSSubN :: Nat -> SSub -> SSub
liftSSubN Zero s = s
liftSSubN (Succ c) s = SSubLift (liftSSubN c s)

-- | Shift an expression by @c@ term binders.
shiftSExprN :: Nat -> SExpr -> SExpr
shiftSExprN Zero e = e
shiftSExprN (Succ c) e = shiftSExpr Zero (shiftSExprN c e)

-- | Apply parallel term substitution @s@ to an 'SExpr'.
parSubstSExpr :: SSub -> SExpr -> SExpr
parSubstSExpr s (SEVar x) = evalSSub s x
parSubstSExpr _ SEUnit = SEUnit
parSubstSExpr _ (SEBool b) = SEBool b
parSubstSExpr s (SEIf e t f) = SEIf (parSubstSExpr s e) (parSubstSExpr s t) (parSubstSExpr s f)
parSubstSExpr _ SEZero = SEZero
parSubstSExpr s (SESucc e) = SESucc (parSubstSExpr s e)
parSubstSExpr s (SENatCase e z sc) = SENatCase (parSubstSExpr s e) (parSubstSExpr s z) (parSubstSExpr s sc)
parSubstSExpr s (SEPair a b) = SEPair (parSubstSExpr s a) (parSubstSExpr s b)
parSubstSExpr s (SEFst p) = SEFst (parSubstSExpr s p)
parSubstSExpr s (SESnd p) = SESnd (parSubstSExpr s p)
parSubstSExpr s (SELam b) = SELam (parSubstSExpr (SSubLift s) b)
parSubstSExpr s (SEApp f e) = SEApp (parSubstSExpr s f) (parSubstSExpr s e)
parSubstSExpr s (SELet e b) = SELet (parSubstSExpr s e) (parSubstSExpr (SSubLift s) b)
parSubstSExpr s (SESLam b) = SESLam (parSubstSExpr s b)
parSubstSExpr s (SESApp e) = SESApp (parSubstSExpr s e)
parSubstSExpr s (SELtLam b) = SELtLam (parSubstSExpr s b)
parSubstSExpr s (SELtApp e) = SELtApp (parSubstSExpr s e)
parSubstSExpr s (SELeLam b) = SELeLam (parSubstSExpr s b)
parSubstSExpr s (SELeApp e) = SELeApp (parSubstSExpr s e)
parSubstSExpr s (SEDelay b) = SEDelay (parSubstSExpr s b)
parSubstSExpr s (SEForce e) = SEForce (parSubstSExpr s e)
parSubstSExpr _ SENil = SENil
parSubstSExpr s (SECons x xs) = SECons (parSubstSExpr s x) (parSubstSExpr s xs)
parSubstSExpr s (SEListCase e n cs) = SEListCase (parSubstSExpr s e) (parSubstSExpr s n) (parSubstSExpr s cs)
parSubstSExpr s (SECon d c hasEx es) = SECon d c hasEx (parSubstSExprs s es)
parSubstSExpr s (SECase e alts) = SECase (parSubstSExpr s e) (parSubstSExprs s alts)
parSubstSExpr s (SECoerceSize e) = SECoerceSize (parSubstSExpr s e)
parSubstSExpr s (SECloseCo e) = SECloseCo (parSubstSExpr s e)
parSubstSExpr _ SEAbsurdSize = SEAbsurdSize
parSubstSExpr s (SEFixSize b) = SEFixSize (parSubstSExpr (SSubLift s) b)
parSubstSExpr s (SETLam b) = SETLam (parSubstSExpr s b)
parSubstSExpr s (SETApp e) = SETApp (parSubstSExpr s e)

-- | Pointwise 'parSubstSExpr'.
parSubstSExprs :: SSub -> List SExpr -> List SExpr
parSubstSExprs _ [] = []
parSubstSExprs s (e : es) = parSubstSExpr s e : parSubstSExprs s es

-- | Lifting 'SSubId' is pointwise identity on variables.
evalLiftId :: foreach (c :: Nat) (x :: Nat) -> evalSSub (liftSSubN c SSubId) x :~: SEVar x
evalLiftId Zero _ = Refl
evalLiftId (Succ _) Zero = Refl
evalLiftId (Succ c) (Succ x) = case evalLiftId c x of Refl -> Refl

-- | @parSubstSExpr (liftSSubN c SSubId) e :~: e@.
parSubstIdAt :: foreach (c :: Nat) (e :: SExpr) -> parSubstSExpr (liftSSubN c SSubId) e :~: e
parSubstIdAt c (SEVar x) = evalLiftId c x
parSubstIdAt _ SEUnit = Refl
parSubstIdAt _ (SEBool _) = Refl
parSubstIdAt c (SEIf e t f) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt c t of
        Refl -> case parSubstIdAt c f of Refl -> Refl
parSubstIdAt _ SEZero = Refl
parSubstIdAt c (SESucc e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SENatCase e z sc) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt c z of
        Refl -> case parSubstIdAt c sc of Refl -> Refl
parSubstIdAt c (SEPair a b) = case parSubstIdAt c a of
    Refl -> case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SEFst p) = case parSubstIdAt c p of Refl -> Refl
parSubstIdAt c (SESnd p) = case parSubstIdAt c p of Refl -> Refl
parSubstIdAt c (SELam b) = case parSubstIdAt (Succ c) b of Refl -> Refl
parSubstIdAt c (SEApp f e) = case parSubstIdAt c f of
    Refl -> case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SELet e b) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt (Succ c) b of Refl -> Refl
parSubstIdAt c (SESLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SESApp e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SELtLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SELtApp e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SELeLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SELeApp e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SEDelay b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SEForce e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt _ SENil = Refl
parSubstIdAt c (SECons x xs) = case parSubstIdAt c x of
    Refl -> case parSubstIdAt c xs of Refl -> Refl
parSubstIdAt c (SEListCase e n cs) = case parSubstIdAt c e of
    Refl -> case parSubstIdAt c n of
        Refl -> case parSubstIdAt c cs of Refl -> Refl
parSubstIdAt c (SECon _ _ _ es) = case parSubstIdAts c es of Refl -> Refl
parSubstIdAt c (SECase e alts) = case parSubstIdAt c e of
    Refl -> case parSubstIdAts c alts of Refl -> Refl
parSubstIdAt c (SECoerceSize e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt c (SECloseCo e) = case parSubstIdAt c e of Refl -> Refl
parSubstIdAt _ SEAbsurdSize = Refl
parSubstIdAt c (SEFixSize b) = case parSubstIdAt (Succ c) b of Refl -> Refl
parSubstIdAt c (SETLam b) = case parSubstIdAt c b of Refl -> Refl
parSubstIdAt c (SETApp e) = case parSubstIdAt c e of Refl -> Refl

-- | Pointwise 'parSubstIdAt'.
parSubstIdAts :: foreach (c :: Nat) (es :: List SExpr) -> parSubstSExprs (liftSSubN c SSubId) es :~: es
parSubstIdAts _ [] = Refl
parSubstIdAts c (e : es) = case parSubstIdAt c e of
    Refl -> case parSubstIdAts c es of Refl -> Refl

-- | Shifting an expression commutes with itself at ordered cutoffs.
shiftShiftSExpr ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (e :: SExpr) ->
    shiftSExpr c1 (shiftSExpr c2 e) :~: shiftSExpr (Succ c2) (shiftSExpr c1 e)
shiftShiftSExpr c1 c2 le (SEVar x) = case dich c2 x of
    DichGt ltXC2 -> case shiftVarLt c2 x ltXC2 of
        Refl -> case dich c1 x of
            DichGt ltXC1 -> case shiftVarLt c1 x ltXC1 of
                Refl -> case shiftVarLt (Succ c2) x (leSuccR ltXC2) of Refl -> Refl
            DichLe leC1X -> case shiftVarGe c1 x leC1X of
                Refl -> case shiftVarLt (Succ c2) (Succ x) (LESucc ltXC2) of Refl -> Refl
    DichLe leC2X -> case shiftVarGe c2 x leC2X of
        Refl -> case shiftVarGe c1 (Succ x) (leTrans le (leSuccR leC2X)) of
            Refl -> case shiftVarGe c1 x (leTrans le leC2X) of
                Refl -> case shiftVarGe (Succ c2) (Succ x) (LESucc leC2X) of Refl -> Refl
shiftShiftSExpr _ _ _ SEUnit = Refl
shiftShiftSExpr _ _ _ (SEBool _) = Refl
shiftShiftSExpr c1 c2 le (SEIf e t f) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr c1 c2 le t of
        Refl -> case shiftShiftSExpr c1 c2 le f of Refl -> Refl
shiftShiftSExpr _ _ _ SEZero = Refl
shiftShiftSExpr c1 c2 le (SESucc e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SENatCase e z s) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr c1 c2 le z of
        Refl -> case shiftShiftSExpr c1 c2 le s of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEPair a b) = case shiftShiftSExpr c1 c2 le a of
    Refl -> case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEFst p) = case shiftShiftSExpr c1 c2 le p of Refl -> Refl
shiftShiftSExpr c1 c2 le (SESnd p) = case shiftShiftSExpr c1 c2 le p of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELam b) = case shiftShiftSExpr (Succ c1) (Succ c2) (LESucc le) b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEApp f e) = case shiftShiftSExpr c1 c2 le f of
    Refl -> case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELet e b) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr (Succ c1) (Succ c2) (LESucc le) b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SESLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SESApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELtLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELtApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELeLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SELeApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEDelay b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEForce e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr _ _ _ SENil = Refl
shiftShiftSExpr c1 c2 le (SECons x xs) = case shiftShiftSExpr c1 c2 le x of
    Refl -> case shiftShiftSExpr c1 c2 le xs of Refl -> Refl
shiftShiftSExpr c1 c2 le (SEListCase e n cs) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExpr c1 c2 le n of
        Refl -> case shiftShiftSExpr c1 c2 le cs of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECon _ _ _ es) = case shiftShiftSExprs c1 c2 le es of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECase e alts) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExprs c1 c2 le alts of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECoerceSize e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr c1 c2 le (SECloseCo e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl
shiftShiftSExpr _ _ _ SEAbsurdSize = Refl
shiftShiftSExpr c1 c2 le (SEFixSize b) = case shiftShiftSExpr (Succ c1) (Succ c2) (LESucc le) b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SETLam b) = case shiftShiftSExpr c1 c2 le b of Refl -> Refl
shiftShiftSExpr c1 c2 le (SETApp e) = case shiftShiftSExpr c1 c2 le e of Refl -> Refl

-- | Pointwise 'shiftShiftSExpr'.
shiftShiftSExprs ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (es :: List SExpr) ->
    shiftSExprs c1 (shiftSExprs c2 es) :~: shiftSExprs (Succ c2) (shiftSExprs c1 es)
shiftShiftSExprs _ _ _ [] = Refl
shiftShiftSExprs c1 c2 le (e : es) = case shiftShiftSExpr c1 c2 le e of
    Refl -> case shiftShiftSExprs c1 c2 le es of Refl -> Refl

-- | @substSExpr c s (shiftSExpr c e) :~: e@.
substShiftSExpr :: foreach (c :: Nat) (s :: SExpr) (e :: SExpr) -> substSExpr c s (shiftSExpr c e) :~: e
substShiftSExpr c s (SEVar x) = case thickShiftVar c x of Refl -> Refl
substShiftSExpr _ _ SEUnit = Refl
substShiftSExpr _ _ (SEBool _) = Refl
substShiftSExpr c s (SEIf e t f) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr c s t of
        Refl -> case substShiftSExpr c s f of Refl -> Refl
substShiftSExpr _ _ SEZero = Refl
substShiftSExpr c s (SESucc e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SENatCase e z sc) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr c s z of
        Refl -> case substShiftSExpr c s sc of Refl -> Refl
substShiftSExpr c s (SEPair a b) = case substShiftSExpr c s a of
    Refl -> case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SEFst p) = case substShiftSExpr c s p of Refl -> Refl
substShiftSExpr c s (SESnd p) = case substShiftSExpr c s p of Refl -> Refl
substShiftSExpr c s (SELam b) = case substShiftSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
substShiftSExpr c s (SEApp f e) = case substShiftSExpr c s f of
    Refl -> case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SELet e b) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
substShiftSExpr c s (SESLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SESApp e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SELtLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SELtApp e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SELeLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SELeApp e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SEDelay b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SEForce e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr _ _ SENil = Refl
substShiftSExpr c s (SECons x xs) = case substShiftSExpr c s x of
    Refl -> case substShiftSExpr c s xs of Refl -> Refl
substShiftSExpr c s (SEListCase e n cs) = case substShiftSExpr c s e of
    Refl -> case substShiftSExpr c s n of
        Refl -> case substShiftSExpr c s cs of Refl -> Refl
substShiftSExpr c s (SECon _ _ _ es) = case substShiftSExprs c s es of Refl -> Refl
substShiftSExpr c s (SECase e alts) = case substShiftSExpr c s e of
    Refl -> case substShiftSExprs c s alts of Refl -> Refl
substShiftSExpr c s (SECoerceSize e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr c s (SECloseCo e) = case substShiftSExpr c s e of Refl -> Refl
substShiftSExpr _ _ SEAbsurdSize = Refl
substShiftSExpr c s (SEFixSize b) = case substShiftSExpr (Succ c) (shiftSExpr Zero s) b of Refl -> Refl
substShiftSExpr c s (SETLam b) = case substShiftSExpr c s b of Refl -> Refl
substShiftSExpr c s (SETApp e) = case substShiftSExpr c s e of Refl -> Refl

-- | Pointwise 'substShiftSExpr'.
substShiftSExprs :: foreach (c :: Nat) (s :: SExpr) (es :: List SExpr) -> substSExprs c s (shiftSExprs c es) :~: es
substShiftSExprs _ _ [] = Refl
substShiftSExprs c s (e : es) = case substShiftSExpr c s e of
    Refl -> case substShiftSExprs c s es of Refl -> Refl

-- | Shifting commutes with substitution on 'SExpr' when @c1 <= c2@.
shiftSubstSExpr ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (s :: SExpr) (e :: SExpr) ->
    shiftSExpr c1 (substSExpr c2 s e) :~: substSExpr (Succ c2) (shiftSExpr c1 s) (shiftSExpr c1 e)
shiftSubstSExpr c1 c2 le s (SEVar x) = case tri x c2 of
    TriLt ltXC2 -> case thickLt c2 x ltXC2 of
        Refl -> case dich c1 x of
            DichGt ltXC1 -> case shiftVarLt c1 x ltXC1 of
                Refl -> case thickLt (Succ c2) x (leSuccR ltXC2) of Refl -> Refl
            DichLe leC1X -> case shiftVarGe c1 x leC1X of
                Refl -> case thickLt (Succ c2) (Succ x) (LESucc ltXC2) of Refl -> Refl
    TriEq Refl -> case thickEq c2 of
        Refl -> case shiftVarGe c1 c2 le of
            Refl -> case thickEq (Succ c2) of Refl -> Refl
    TriGt k Refl leC2K -> case thickGt c2 k leC2K of
        Refl -> case shiftVarGe c1 k (leTrans le leC2K) of
            Refl -> case shiftVarGe c1 (Succ k) (leTrans le (leSuccR leC2K)) of
                Refl -> case thickGt (Succ c2) (Succ k) (LESucc leC2K) of Refl -> Refl
shiftSubstSExpr _ _ _ _ SEUnit = Refl
shiftSubstSExpr _ _ _ _ (SEBool _) = Refl
shiftSubstSExpr c1 c2 le s (SEIf e t f) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr c1 c2 le s t of
        Refl -> case shiftSubstSExpr c1 c2 le s f of Refl -> Refl
shiftSubstSExpr _ _ _ _ SEZero = Refl
shiftSubstSExpr c1 c2 le s (SESucc e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SENatCase e z sc) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr c1 c2 le s z of
        Refl -> case shiftSubstSExpr c1 c2 le s sc of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEPair a b) = case shiftSubstSExpr c1 c2 le s a of
    Refl -> case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEFst p) = case shiftSubstSExpr c1 c2 le s p of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SESnd p) = case shiftSubstSExpr c1 c2 le s p of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELam b) =
    case shiftSubstSExpr (Succ c1) (Succ c2) (LESucc le) (shiftSExpr Zero s) b of
        Refl -> case shiftShiftSExpr Zero c1 LEZero s of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEApp f e) = case shiftSubstSExpr c1 c2 le s f of
    Refl -> case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELet e b) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr (Succ c1) (Succ c2) (LESucc le) (shiftSExpr Zero s) b of
        Refl -> case shiftShiftSExpr Zero c1 LEZero s of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SESLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SESApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELtLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELtApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELeLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SELeApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEDelay b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEForce e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr _ _ _ _ SENil = Refl
shiftSubstSExpr c1 c2 le s (SECons x xs) = case shiftSubstSExpr c1 c2 le s x of
    Refl -> case shiftSubstSExpr c1 c2 le s xs of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SEListCase e n cs) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExpr c1 c2 le s n of
        Refl -> case shiftSubstSExpr c1 c2 le s cs of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECon _ _ _ es) = case shiftSubstSExprs c1 c2 le s es of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECase e alts) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExprs c1 c2 le s alts of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECoerceSize e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SECloseCo e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl
shiftSubstSExpr _ _ _ _ SEAbsurdSize = Refl
shiftSubstSExpr c1 c2 le s (SEFixSize b) =
    case shiftSubstSExpr (Succ c1) (Succ c2) (LESucc le) (shiftSExpr Zero s) b of
        Refl -> case shiftShiftSExpr Zero c1 LEZero s of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SETLam b) = case shiftSubstSExpr c1 c2 le s b of Refl -> Refl
shiftSubstSExpr c1 c2 le s (SETApp e) = case shiftSubstSExpr c1 c2 le s e of Refl -> Refl

-- | Pointwise 'shiftSubstSExpr'.
shiftSubstSExprs ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (s :: SExpr) (es :: List SExpr) ->
    shiftSExprs c1 (substSExprs c2 s es) :~: substSExprs (Succ c2) (shiftSExpr c1 s) (shiftSExprs c1 es)
shiftSubstSExprs _ _ _ _ [] = Refl
shiftSubstSExprs c1 c2 le s (e : es) = case shiftSubstSExpr c1 c2 le s e of
    Refl -> case shiftSubstSExprs c1 c2 le s es of Refl -> Refl

-- | Variable case for composing 'substSExpr' with 'parSubstSExpr'.
substEvalSSub ::
    foreach (c :: Nat) (u :: SExpr) (s :: SSub) (x :: Nat) ->
    substSExpr c (shiftSExprN c u) (evalSSub (liftSSubN c (SSubLift s)) x)
        :~: evalSSub (liftSSubN c (SSubCons u s)) x
substEvalSSub Zero _ _ Zero = Refl
substEvalSSub Zero u s (Succ x) = substShiftSExpr Zero u (evalSSub s x)
substEvalSSub (Succ _) _ _ Zero = Refl
substEvalSSub (Succ c) u s (Succ x) =
    case shiftSubstSExpr Zero c LEZero (shiftSExprN c u) (evalSSub (liftSSubN c (SSubLift s)) x) of
        Refl -> case substEvalSSub c u s x of Refl -> Refl

-- | Beta-substitution law for parallel substitution (unconditional for any term @u@).
substParSubst ::
    foreach (c :: Nat) (u :: SExpr) (s :: SSub) (e :: SExpr) ->
    substSExpr c (shiftSExprN c u) (parSubstSExpr (liftSSubN c (SSubLift s)) e)
        :~: parSubstSExpr (liftSSubN c (SSubCons u s)) e
substParSubst c u s (SEVar x) = substEvalSSub c u s x
substParSubst _ _ _ SEUnit = Refl
substParSubst _ _ _ (SEBool _) = Refl
substParSubst c u s (SEIf e t f) = case substParSubst c u s e of
    Refl -> case substParSubst c u s t of
        Refl -> case substParSubst c u s f of Refl -> Refl
substParSubst _ _ _ SEZero = Refl
substParSubst c u s (SESucc e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SENatCase e z sc) = case substParSubst c u s e of
    Refl -> case substParSubst c u s z of
        Refl -> case substParSubst c u s sc of Refl -> Refl
substParSubst c u s (SEPair a b) = case substParSubst c u s a of
    Refl -> case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SEFst p) = case substParSubst c u s p of Refl -> Refl
substParSubst c u s (SESnd p) = case substParSubst c u s p of Refl -> Refl
substParSubst c u s (SELam b) = case substParSubst (Succ c) u s b of Refl -> Refl
substParSubst c u s (SEApp f e) = case substParSubst c u s f of
    Refl -> case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SELet e b) = case substParSubst c u s e of
    Refl -> case substParSubst (Succ c) u s b of Refl -> Refl
substParSubst c u s (SESLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SESApp e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SELtLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SELtApp e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SELeLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SELeApp e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SEDelay b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SEForce e) = case substParSubst c u s e of Refl -> Refl
substParSubst _ _ _ SENil = Refl
substParSubst c u s (SECons x xs) = case substParSubst c u s x of
    Refl -> case substParSubst c u s xs of Refl -> Refl
substParSubst c u s (SEListCase e n cs) = case substParSubst c u s e of
    Refl -> case substParSubst c u s n of
        Refl -> case substParSubst c u s cs of Refl -> Refl
substParSubst c u s (SECon _ _ _ es) = case substParSubsts c u s es of Refl -> Refl
substParSubst c u s (SECase e alts) = case substParSubst c u s e of
    Refl -> case substParSubsts c u s alts of Refl -> Refl
substParSubst c u s (SECoerceSize e) = case substParSubst c u s e of Refl -> Refl
substParSubst c u s (SECloseCo e) = case substParSubst c u s e of Refl -> Refl
substParSubst _ _ _ SEAbsurdSize = Refl
substParSubst c u s (SEFixSize b) = case substParSubst (Succ c) u s b of Refl -> Refl
substParSubst c u s (SETLam b) = case substParSubst c u s b of Refl -> Refl
substParSubst c u s (SETApp e) = case substParSubst c u s e of Refl -> Refl

-- | Pointwise 'substParSubst'.
substParSubsts ::
    foreach (c :: Nat) (u :: SExpr) (s :: SSub) (es :: List SExpr) ->
    substSExprs c (shiftSExprN c u) (parSubstSExprs (liftSSubN c (SSubLift s)) es)
        :~: parSubstSExprs (liftSSubN c (SSubCons u s)) es
substParSubsts _ _ _ [] = Refl
substParSubsts c u s (e : es) = case substParSubst c u s e of
    Refl -> case substParSubsts c u s es of Refl -> Refl

-- | Parallel substitution preserves 'Lookup' into case alternatives.
lookupParSubstSExprs ::
    foreach (s :: SSub) ->
    Lookup alts c alt ->
    Lookup (parSubstSExprs s alts) c (parSubstSExpr s alt)
lookupParSubstSExprs _ LHere = LHere
lookupParSubstSExprs s (LThere l) = LThere (lookupParSubstSExprs s l)
