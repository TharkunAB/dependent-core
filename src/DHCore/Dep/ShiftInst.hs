{-# LANGUAGE DependentTypes #-}

-- | Shift equations for instantiating the bodies of binders.
module DHCore.Dep.ShiftInst (
    shiftTyInstTm,
    shiftTyInstCo,
    shiftTyInstRCo,
    shiftTyLower,
) where

import DHCore.Arith (LE (LEZero))
import DHCore.Dep.Lemmas (shiftInstTy)
import DHCore.Dep.Reflect (shiftCohRepl)
import DHCore.Dep.Syntax (
    Co (CoRefl),
    Expr,
    RCo,
    Ty (TMatchability),
    coerRepl (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    lowerTy (..),
    repRepl (..),
    shiftCo (..),
    shiftE (..),
    shiftRCo (..),
    shiftTy (..),
    termRepl (..),
    unitBody (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | 'shiftTy' moves into 'instTm'.
shiftTyInstTm :: foreach (c :: Nat) (b :: Ty) (e :: Expr) -> shiftTy c (instTm b e) :~: instTm (shiftTy (Succ c) b) (shiftE c e)
shiftTyInstTm c b e = case shiftInstTy Zero c LEZero (termRepl e) b of
    Refl -> case shiftCohRepl c (CoRefl unitBody) e of Refl -> Refl

-- | 'shiftTy' moves into 'instCo'.
shiftTyInstCo :: foreach (c :: Nat) (b :: Ty) (co :: Co) -> shiftTy c (instCo b co) :~: instCo (shiftTy (Succ c) b) (shiftCo c co)
shiftTyInstCo c b co = case shiftInstTy Zero c LEZero (coerRepl co) b of Refl -> Refl

-- | 'shiftTy' moves into 'instRCo'.
shiftTyInstRCo :: foreach (c :: Nat) (b :: Ty) (rco :: RCo) -> shiftTy c (instRCo b rco) :~: instRCo (shiftTy (Succ c) b) (shiftRCo c rco)
shiftTyInstRCo c b rco = case shiftInstTy Zero c LEZero (repRepl rco) b of Refl -> Refl

-- | 'shiftTy' moves into 'lowerTy'.
shiftTyLower :: foreach (c :: Nat) (b :: Ty) -> shiftTy c (lowerTy b) :~: lowerTy (shiftTy (Succ c) b)
shiftTyLower c b =
    case shiftInstTy Zero c LEZero (coerRepl (CoRefl TMatchability)) b of
        Refl -> Refl
