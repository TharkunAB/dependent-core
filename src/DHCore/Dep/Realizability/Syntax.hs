{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax helpers for open System T evaluation and
simultaneous substitution into the combinator term model.

This module stays strictly plain-ADT so GHC compiles checked source-table
equations for 'nthComb', 'openToComb', 'nthTOpen', 'substOpen', and
'mapOpenToComb' before "DHCore.Dep.Realizability.CwF" uses them in GADT
indices and proofs.
-}
module DHCore.Dep.Realizability.Syntax (
    nthComb (..),
    openToComb (..),
    nthTOpen (..),
    substOpen (..),
    mapOpenToComb (..),
) where

import Data.Combinator.Dependent (CombTerm (..))
import Data.Logic.SystemT.Open.Dependent (TOpen (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Look up a combinator term in an environment, defaulting to @z@.
nthComb :: CombTerm -> List CombTerm -> Nat -> CombTerm
nthComb z [] _ = z
nthComb _ (r : _) Zero = r
nthComb z (_ : rs) (Succ n) = nthComb z rs n

-- | Evaluate an open System T combinator into a 'CombTerm' over constants @(k, s, z, sc, r)@.
openToComb :: CombTerm -> CombTerm -> CombTerm -> CombTerm -> CombTerm -> List CombTerm -> TOpen -> CombTerm
openToComb _ _ z _ _ rs (TOVar n) = nthComb z rs n
openToComb _ s _ _ _ _ TOS = s
openToComb k _ _ _ _ _ TOK = k
openToComb _ _ z _ _ _ TOZ = z
openToComb _ _ _ sc _ _ TOSucc = sc
openToComb _ _ _ _ r _ TORec = r
openToComb k s z sc r rs (TOApp f e) =
    CApp (openToComb k s z sc r rs f) (openToComb k s z sc r rs e)

-- | Look up an open System T term in a substitution list, defaulting to 'TOZ'.
nthTOpen :: Nat -> List TOpen -> TOpen
nthTOpen _ [] = TOZ
nthTOpen Zero (u : _) = u
nthTOpen (Succ n) (_ : us) = nthTOpen n us

-- | Simultaneous substitution of open System T terms @os@ into @o@.
substOpen :: List TOpen -> TOpen -> TOpen
substOpen os (TOVar n) = nthTOpen n os
substOpen _ TOS = TOS
substOpen _ TOK = TOK
substOpen _ TOZ = TOZ
substOpen _ TOSucc = TOSucc
substOpen _ TORec = TORec
substOpen os (TOApp f e) = TOApp (substOpen os f) (substOpen os e)

-- | Evaluate a list of open System T terms in environment @rs@.
mapOpenToComb :: CombTerm -> CombTerm -> CombTerm -> CombTerm -> CombTerm -> List CombTerm -> List TOpen -> List CombTerm
mapOpenToComb _ _ _ _ _ _ [] = []
mapOpenToComb k s z sc r rs (u : us) =
    openToComb k s z sc r rs u : mapOpenToComb k s z sc r rs us
