{-# LANGUAGE UnboxedSums #-}
{-# LANGUAGE UnboxedTuples #-}
{-# OPTIONS_GHC -fno-worker-wrapper -fno-specialise #-}

-- | Distinguish constructor arity from the tags used at a call site.
module DepUnboxedSumArity (binary, noThirdFalse, noThirdTrue, usesThird, soloTuple) where

{-# NOINLINE choose2 #-}
choose2 :: (# Bool | Bool #) -> Bool
choose2 (# a | #) = a
choose2 (# | _ #) = True

{-# NOINLINE choose3 #-}
choose3 :: (# Bool | Bool | Bool #) -> Bool
choose3 (# a | | #) = a
choose3 (# | _ | #) = True
choose3 (# | | a #) = a

{-# NOINLINE closeOver #-}
closeOver :: Bool -> Bool
closeOver a = choose3 (# a | | #)

{-# NOINLINE chooseThird #-}
chooseThird :: (# Bool | Bool | Bool #) -> Bool
chooseThird (# _ | | #) = True
chooseThird (# | _ | #) = True
chooseThird (# | | a #) = a

{-# NOINLINE onSolo #-}
onSolo :: (# Bool #) -> Bool
onSolo (# a #) = a

binary, noThirdFalse, noThirdTrue, usesThird, soloTuple :: Bool
binary = choose2 (# False | #)
noThirdFalse = closeOver False
noThirdTrue = choose3 (# | False | #)
usesThird = chooseThird (# | | False #)
soloTuple = onSolo (# True #)
