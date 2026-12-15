{-# LANGUAGE ExtendedLiterals #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedSums #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE NoImplicitPrelude #-}

{- | Fixture module exercising unboxed tuples, unboxed sums, nested aggregates,
and SIMD vector negative controls for "DHCore.DepImport.RuntimeRep".
-}
module DepUnboxed where

import GHC.Exts
import Prelude (Bool (..))

-- ---------------------------------------------------------------------------
-- Unboxed tuples: arity 0, 1 (lifted solo and unlifted solo), 2, 3
-- ---------------------------------------------------------------------------

{-# NOINLINE mkUnit0 #-}
mkUnit0 :: (# #) -> (# #)
mkUnit0 (# #) = (# #)

{-# NOINLINE mkSoloLifted #-}
mkSoloLifted :: a -> (# a #)
mkSoloLifted x = (# x #)

{-# NOINLINE unSoloLifted #-}
unSoloLifted :: (# a #) -> a
unSoloLifted (# x #) = x

{-# NOINLINE mkSoloInt #-}
mkSoloInt :: Int# -> (# Int# #)
mkSoloInt x = (# x #)

{-# NOINLINE unSoloInt #-}
unSoloInt :: (# Int# #) -> Int#
unSoloInt (# x #) = x

{-# NOINLINE mkPairMixed #-}
mkPairMixed :: Int# -> Bool -> (# Int#, Bool #)
mkPairMixed n b = (# n, b #)

{-# NOINLINE matchPairMixed #-}
matchPairMixed :: (# Int#, Bool #) -> Int#
matchPairMixed (# n, True #) = n +# 1#
matchPairMixed (# n, False #) = n

{-# NOINLINE mkPairUnlifted #-}
mkPairUnlifted :: Word8# -> Double# -> (# Word8#, Double# #)
mkPairUnlifted w d = (# w, d #)

{-# NOINLINE mkTripleMixed #-}
mkTripleMixed :: Int# -> Bool -> Char# -> (# Int#, Bool, Char# #)
mkTripleMixed n b c = (# n, b, c #)

{-# NOINLINE matchTripleMixed #-}
matchTripleMixed :: (# Int#, Bool, Char# #) -> Int#
matchTripleMixed (# n, True, c #) = n +# ord# c
matchTripleMixed (# n, False, _ #) = n

-- ---------------------------------------------------------------------------
-- Unboxed sums: arity 2 and arity 3
-- ---------------------------------------------------------------------------

{-# NOINLINE mkSum2L #-}
mkSum2L :: Int# -> (# Int# | Bool #)
mkSum2L n = (# n | #)

{-# NOINLINE mkSum2R #-}
mkSum2R :: Bool -> (# Int# | Bool #)
mkSum2R b = (# | b #)

{-# NOINLINE matchSum2 #-}
matchSum2 :: (# Int# | Bool #) -> Int#
matchSum2 (# n | #) = n
matchSum2 (# | True #) = 1#
matchSum2 (# | False #) = 0#

{-# NOINLINE mkSum3A #-}
mkSum3A :: Int# -> (# Int# | Char# | Bool #)
mkSum3A n = (# n | | #)

{-# NOINLINE mkSum3B #-}
mkSum3B :: Char# -> (# Int# | Char# | Bool #)
mkSum3B c = (# | c | #)

{-# NOINLINE mkSum3C #-}
mkSum3C :: Bool -> (# Int# | Char# | Bool #)
mkSum3C b = (# | | b #)

{-# NOINLINE matchSum3 #-}
matchSum3 :: (# Int# | Char# | Bool #) -> Int#
matchSum3 (# n | | #) = n
matchSum3 (# | c | #) = ord# c
matchSum3 (# | | True #) = 1#
matchSum3 (# | | False #) = 0#

-- ---------------------------------------------------------------------------
-- Nested unboxed tuples and sums
-- ---------------------------------------------------------------------------

{-# NOINLINE mkNestedTupleInSum #-}
mkNestedTupleInSum :: Int# -> Bool -> (# (# Int#, Bool #) | Word# #)
mkNestedTupleInSum n b = (# (# n, b #) | #)

{-# NOINLINE matchNestedTupleInSum #-}
matchNestedTupleInSum :: (# (# Int#, Bool #) | Word# #) -> Int#
matchNestedTupleInSum (# (# n, True #) | #) = n +# 1#
matchNestedTupleInSum (# (# n, False #) | #) = n
matchNestedTupleInSum (# | w #) = word2Int# w

{-# NOINLINE mkNestedSumInTuple #-}
mkNestedSumInTuple :: Word# -> Bool -> (# (# Int# | Word# #), Bool #)
mkNestedSumInTuple w b = (# (# | w #), b #)

{-# NOINLINE matchNestedSumInTuple #-}
matchNestedSumInTuple :: (# (# Int# | Word# #), Bool #) -> Int#
matchNestedSumInTuple (# (# n | #), True #) = n
matchNestedSumInTuple (# (# | w #), True #) = word2Int# w
matchNestedSumInTuple (# _, False #) = 0#

-- ---------------------------------------------------------------------------
-- Negative control: SIMD vector representation (VecRep)
-- ---------------------------------------------------------------------------

{-# NOINLINE negVecId #-}
negVecId :: Int64X2# -> Int64X2#
negVecId v = v
