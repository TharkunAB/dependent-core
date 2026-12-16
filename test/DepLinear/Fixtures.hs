{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Shared indexed values and Maybe predicates for the linear tests.
module DepLinear.Fixtures (
    isJust,
    isNothing,
    oneBetaArrow (..),
    oneBetaBody (..),
    manyDropSource (..),
    twoOneArrows (..),
) where

import DHCore.Dep.Syntax (
    Expr (..),
    LevityVal (..),
    MatchFlag (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
 )
import Data.Nat.Dependent (Nat (..))

isJust :: Maybe a -> Bool
isJust (Just _) = True
isJust Nothing = False

isNothing :: Maybe a -> Bool
isNothing Nothing = True
isNothing (Just _) = False

-- | The closed type of the function captured by the beta argument.
oneBetaArrow :: Ty
oneBetaArrow = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability

-- | Introduce one binder and pass it to the outer function.
oneBetaBody :: Expr
oneBetaBody = ELam ModeP TMultOne TMatchability (EApp (EVar (Succ Zero)) (EVar Zero))

-- | Apply a Many lambda that uses the first capture and discards the second.
manyDropSource :: Expr
manyDropSource = EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero))

-- | The function capture uses each of its two arguments once.
twoOneArrows :: Ty
twoOneArrows = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability oneBetaArrow
