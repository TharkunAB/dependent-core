{-# LANGUAGE EmptyCase #-}
{-# OPTIONS_GHC -fno-worker-wrapper -fno-specialise #-}

module DepOmitDefault (Choice (..), choose, plainA, plainB, plainC) where

data Choice = A | B | C

{-# NOINLINE choose #-}
choose :: Choice -> Bool
choose A = case A of {}
choose _ = True

plainA, plainB, plainC :: Bool
plainA = choose A
plainB = choose B
plainC = choose C
