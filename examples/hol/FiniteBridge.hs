{-# LANGUAGE DependentTypes #-}

-- | Check the bounded action's residues against the actual provider equations.
module FiniteBridge (Literal (..), Witness (..), termBridge) where

import Data.Kind (Type)
import Data.Logic.Adjoint.HOL.Dependent (substLinTerm (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import FiniteHol

-- | Evidence for every admitted body literal.
type Literal :: Atom -> Type
data Literal a where
    LitV0 :: Literal V0
    LitV1 :: Literal V1
    LitV2 :: Literal V2
    LitV3 :: Literal V3
    LitC0 :: Literal C0
    LitC1 :: Literal C1

-- | The finite witness palette. Runtime scope may further restrict it.
type Witness :: Atom -> Type
data Witness a where
    WitV0 :: Witness V0
    WitV1 :: Witness V1
    WitC0 :: Witness C0
    WitC1 :: Witness C1

-- | A single finite residual agrees with the provider's term substitution.
termBridge ::
    forall w a.
    Witness w ->
    Literal a ->
    substLinTerm (Succ Zero) (denote w) (denote a) :~: denote (residual w a)
termBridge _ LitV0 = Refl
termBridge WitV0 LitV1 = Refl
termBridge WitV1 LitV1 = Refl
termBridge WitC0 LitV1 = Refl
termBridge WitC1 LitV1 = Refl
termBridge _ LitV2 = Refl
termBridge _ LitV3 = Refl
termBridge _ LitC0 = Refl
termBridge _ LitC1 = Refl
