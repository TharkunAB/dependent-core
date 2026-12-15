{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE NoImplicitPrelude #-}

{- | Fixture module exercising @RuntimeRep@, @Levity@, @TYPE r@, @CONSTRAINT r@,
@State# s :: TYPE ZeroBitRep@, and negative type-family @RuntimeRep@ controls.
-}
module DepLevity where

import Data.Kind (Constraint, Type)
import GHC.Exts
import Prelude (Bool (..))

-- ---------------------------------------------------------------------------
-- Representation-polymorphic functions (forall r :: RuntimeRep. TYPE r)
-- ---------------------------------------------------------------------------

{-# NOINLINE repPolyEndo #-}
repPolyEndo :: forall (r :: RuntimeRep) (a :: TYPE r). (a -> a) -> (a -> a)
repPolyEndo f = f

{-# NOINLINE repPolyConstFun #-}
repPolyConstFun ::
    forall (r1 :: RuntimeRep) (r2 :: RuntimeRep) (a :: TYPE r1) (b :: TYPE r2).
    (a -> b) -> Int# -> (a -> b)
repPolyConstFun f _ = f

-- ---------------------------------------------------------------------------
-- Levity-polymorphic functions (forall l :: Levity. TYPE (BoxedRep l))
-- ---------------------------------------------------------------------------

{-# NOINLINE levPolyId #-}
levPolyId :: forall (l :: Levity) (a :: TYPE (BoxedRep l)). (a -> a) -> (a -> a)
levPolyId f = f

{-# NOINLINE levPolyConst #-}
levPolyConst ::
    forall (l1 :: Levity) (l2 :: Levity) (a :: TYPE (BoxedRep l1)) (b :: TYPE (BoxedRep l2)).
    (a -> b) -> Int# -> (a -> b)
levPolyConst f _ = f

-- ---------------------------------------------------------------------------
-- CONSTRAINT r and lifted constraints
-- ---------------------------------------------------------------------------

-- | Proxy carrying a representation-polymorphic constraint @c :: CONSTRAINT r@.
data CProxy (c :: CONSTRAINT r) = MkCProxy

{-# NOINLINE constraintRepPoly #-}
constraintRepPoly ::
    forall (r :: RuntimeRep) (c :: CONSTRAINT r) (b :: Type).
    CProxy c -> b -> b
constraintRepPoly MkCProxy x = x

{-# NOINLINE constraintLifted #-}
constraintLifted :: forall (c :: Constraint) (b :: Type). ((c) => b) -> ((c) => b)
constraintLifted x = x

-- ---------------------------------------------------------------------------
-- State# s :: TYPE ZeroBitRep
-- ---------------------------------------------------------------------------

{-# NOINLINE passState #-}
passState :: forall s. State# s -> State# s
passState s = s

{-# NOINLINE statePair #-}
statePair :: forall s. State# s -> Int# -> (# State# s, Int# #)
statePair s n = (# s, n +# 1# #)

-- ---------------------------------------------------------------------------
-- Negative control: non-canonical type-family RuntimeRep
-- ---------------------------------------------------------------------------

type family MyRep (b :: Bool) :: RuntimeRep where
    MyRep 'True = IntRep
    MyRep 'False = WordRep

{-# NOINLINE negFamRep #-}
negFamRep :: forall (b :: Bool) (a :: TYPE (MyRep b)). (a -> Int#) -> (a -> Int#)
negFamRep f = f
