{-# LANGUAGE DependentTypes #-}

-- | Finite specialization of one existential followed by one eigenbinder.
module FiniteHol (Atom (..), denote (..), residual (..), sameAtom (..)) where

import Data.Logic.Adjoint.HOL.Dependent (LinTerm (..))
import Data.Nat.Dependent (Nat (..))

-- | Literal indices and constants admitted by the bounded source action.
data Atom = V0 | V1 | V2 | V3 | C0 | C1

-- | Interpret a finite literal in the source HOL syntax.
denote :: Atom -> LinTerm
denote V0 = LTVar Zero
denote V1 = LTVar (Succ Zero)
denote V2 = LTVar (Succ (Succ Zero))
denote V3 = LTVar (Succ (Succ (Succ Zero)))
denote C0 = LTConst Zero
denote C1 = LTConst (Succ Zero)

-- | Interpret the exact provider's witness lift at the selected binder.
liftWitness :: Atom -> Atom
liftWitness V0 = V1
liftWitness V1 = V2
liftWitness literal = literal

-- | Compute one residual atom under the remaining binder.
residual :: Atom -> Atom -> Atom
residual _ V0 = V0
residual replacement V1 = liftWitness replacement
residual _ V2 = V1
residual _ V3 = V2
residual _ C0 = C0
residual _ C1 = C1

-- | Compare finite literals after the source action.
sameAtom :: Atom -> Atom -> Bool
sameAtom V0 V0 = True
sameAtom V1 V1 = True
sameAtom V2 V2 = True
sameAtom V3 V3 = True
sameAtom C0 C0 = True
sameAtom C1 C1 = True
sameAtom _ _ = False
