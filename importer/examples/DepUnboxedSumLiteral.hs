{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedSums #-}
{-# OPTIONS_GHC -fno-worker-wrapper -fno-specialise #-}

-- | Observe an unboxed sum through an unboxed literal result.
module DepUnboxedSumLiteral (result) where

import GHC.Exts (Int (..), Int#)

{-# NOINLINE choose #-}
choose :: (# Bool | Bool | Bool #) -> Int#
choose (# _ | | #) = 17#
choose (# | _ | #) = 23#
choose (# | | _ #) = 29#

{-# NOINLINE result #-}
result :: Int
result = I# (choose (# False | | #))
