{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Decision of a level query under one lower bound for the newest variable.
module DHCore.Dep.Stratified.LowerBound (
    LowerBoundContext,
    LowerBoundSem,
    DecLowerBound (..),
    decLowerBound,
) where

import DHCore.Dep.Stratified.Context (
    ContextLevelLe (..),
    LevelBound (..),
    LevelGiven (LevelHere),
    SatisfiesLevels (..),
    contextLevelLeSound,
 )
import Data.Kind (Type)
import Data.Logic.Adjoint.Level.Dependent (
    DecLevelLe (..),
    LevelEnv (..),
    LevelExpr (..),
    LevelLe (..),
    SemLevelLe,
    decLevelLe,
    evalLevel (..),
    leMaxR,
    lookupLevelEnv (..),
 )
import Data.Logic.Adjoint.Mode.Dependent (ModeAnn (..))
import Data.Nat.Dependent (LE, Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

-- | Move an expression under a new binder without capturing it.
weakenLevel :: LevelExpr -> LevelExpr
weakenLevel L0 = L0
weakenLevel (LUp u) = LUp (weakenLevel u)
weakenLevel (LMax u v) = LMax (weakenLevel u) (weakenLevel v)
weakenLevel (LVar i) = LVar (Succ i)

-- | A lower bound in the older scope becomes a Given for the newest variable.
type LowerBoundContext (m :: mode) (s :: LevelExpr) =
    '[MkModeAnn m ('LevelBound (weakenLevel s) (LVar Zero))]

-- | Semantic entailment in the valuations that satisfy this one Given.
type LowerBoundSem (m :: mode) (s :: LevelExpr) (u :: LevelExpr) (v :: LevelExpr) =
    foreach (env :: LevelEnv) ->
    SatisfiesLevels env (LowerBoundContext m s) ->
    LE (evalLevel env u) (evalLevel env v)

-- | A derivation or refutations of contextual derivability and entailment.
type DecLowerBound :: forall {mode :: Type}. mode -> LevelExpr -> LevelExpr -> LevelExpr -> Type
data DecLowerBound m s u v where
    LowerBoundYes :: ContextLevelLe (LowerBoundContext m s) u v -> DecLowerBound m s u v
    LowerBoundNo ::
        (ContextLevelLe (LowerBoundContext m s) u v -> Void) ->
        (LowerBoundSem m s u v -> Void) ->
        DecLowerBound m s u v

-- | Replace the newest variable and retain every older index.
replaceHead :: LevelExpr -> LevelExpr -> LevelExpr
replaceHead _ L0 = L0
replaceHead t (LUp u) = LUp (replaceHead t u)
replaceHead t (LMax u v) = LMax (replaceHead t u) (replaceHead t v)
replaceHead t (LVar Zero) = t
replaceHead _ (LVar (Succ i)) = LVar (Succ i)

-- | Raise the newest variable to the least value above it and the lower bound.
headMax :: LevelExpr -> LevelExpr
headMax s = LMax (LVar Zero) (weakenLevel s)

-- | Map inequalities through both operands of maximum.
contextMaxMono ::
    foreach (u :: LevelExpr) (v :: LevelExpr) ->
    ContextLevelLe gs a u ->
    ContextLevelLe gs b v ->
    ContextLevelLe gs (LMax a b) (LMax u v)
contextMaxMono u v a b =
    CLMaxLub (CLTrans u a (CLUniversal LLMaxL)) (CLTrans v b (CLUniversal LLMaxR))

-- | The Given makes replacing the newest variable by its maximum reversible.
headEquiv ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (u :: LevelExpr) ->
    ( ContextLevelLe (LowerBoundContext m s) u (replaceHead (headMax s) u)
    , ContextLevelLe (LowerBoundContext m s) (replaceHead (headMax s) u) u
    )
headEquiv _ L0 = (CLUniversal LLRefl, CLUniversal LLRefl)
headEquiv s (LUp u) = case headEquiv @m s u of
    (up, down) -> (CLUpMono up, CLUpMono down)
headEquiv s (LMax u v) = case (headEquiv @m s u, headEquiv @m s v) of
    ((upU, downU), (upV, downV)) ->
        ( contextMaxMono (replaceHead (headMax s) u) (replaceHead (headMax s) v) upU upV
        , contextMaxMono u v downU downV
        )
headEquiv _ (LVar Zero) =
    (CLUniversal LLMaxL, CLMaxLub (CLUniversal LLRefl) (CLGiven LevelHere))
headEquiv _ (LVar (Succ _)) = (CLUniversal LLRefl, CLUniversal LLRefl)

-- | Drop the newest slot of each representation of the valuation.
older :: LevelEnv -> LevelEnv
older EnvZero = EnvZero
older (EnvSpike Zero _) = EnvZero
older (EnvSpike (Succ n) value) = EnvSpike n value
older (EnvCons _ old) = old

-- | Interpret an older variable before or after dropping the newest slot.
olderLookup ::
    foreach (env :: LevelEnv) (i :: Nat) ->
    lookupLevelEnv env (Succ i) :~: lookupLevelEnv (older env) i
olderLookup EnvZero _ = Refl
olderLookup (EnvSpike Zero _) _ = Refl
olderLookup (EnvSpike (Succ _) _) _ = Refl
olderLookup (EnvCons _ _) _ = Refl

-- | Weakened expressions refer only to older variables.
evalWeaken ::
    foreach (env :: LevelEnv) (s :: LevelExpr) ->
    evalLevel env (weakenLevel s) :~: evalLevel (older env) s
evalWeaken _ L0 = Refl
evalWeaken env (LUp s) = case evalWeaken env s of Refl -> Refl
evalWeaken env (LMax s t) = case evalWeaken env s of
    Refl -> case evalWeaken env t of Refl -> Refl
evalWeaken env (LVar i) = olderLookup env i

-- | Evaluating replacement agrees with updating the newest slot.
evalReplace ::
    foreach (env :: LevelEnv) (t :: LevelExpr) (u :: LevelExpr) ->
    evalLevel env (replaceHead t u) :~: evalLevel (EnvCons (evalLevel env t) (older env)) u
evalReplace _ _ L0 = Refl
evalReplace env t (LUp u) = case evalReplace env t u of Refl -> Refl
evalReplace env t (LMax u v) = case evalReplace env t u of
    Refl -> case evalReplace env t v of Refl -> Refl
evalReplace _ _ (LVar Zero) = Refl
evalReplace env _ (LVar (Succ i)) = olderLookup env i

-- | Raise the newest slot and retain the valuation for all older slots.
raiseEnv :: LevelExpr -> LevelEnv -> LevelEnv
raiseEnv s env = EnvCons (evalLevel env (headMax s)) (older env)

-- | The raised valuation satisfies the Given for every original valuation.
raiseSatisfies ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (env :: LevelEnv) ->
    SatisfiesLevels (raiseEnv s env) (LowerBoundContext m s)
raiseSatisfies s env =
    case evalWeaken env s of
        Refl -> case evalWeaken (raiseEnv s env) s of
            Refl -> SatisfiesCons (leMaxR (lookupLevelEnv env Zero) (evalLevel (older env) s)) SatisfiesNil

-- | Use a contextual entailment at every raised valuation to remove the Given.
raiseEntailment ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (u :: LevelExpr) (v :: LevelExpr) ->
    LowerBoundSem m s u v ->
    SemLevelLe (replaceHead (headMax s) u) (replaceHead (headMax s) v)
raiseEntailment s u v sem env =
    case evalReplace env (headMax s) u of
        Refl -> case evalReplace env (headMax s) v of
            Refl -> sem (raiseEnv s env) (raiseSatisfies @m s env)

{- Note [One lower bound on the newest variable]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Use an expression from the older scope for the lower bound. Raising the
newest variable preserves that expression's value. Every valuation maps to
a valuation of the Given, and the Given makes the replacement reversible
in derivations. The decision therefore uses the existing unconditional solver.

This decision covers one Given. Mode annotations remain subject to the
separate CtxGe judgment. More Givens would need their own preservation proof.
-}

-- | Decide a query under the specified singleton lower bound.
decLowerBound ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (u :: LevelExpr) (v :: LevelExpr) ->
    DecLowerBound m s u v
decLowerBound s u v =
    case decLevelLe (replaceHead (headMax s) u) (replaceHead (headMax s) v) of
        DecLevelLeYes proof _ -> case (headEquiv @m s u, headEquiv @m s v) of
            ((up, _), (_, down)) ->
                LowerBoundYes
                    ( CLTrans
                        (replaceHead (headMax s) u)
                        up
                        (CLTrans (replaceHead (headMax s) v) (CLUniversal proof) down)
                    )
        DecLevelLeNo noSem _ ->
            LowerBoundNo
                (\proof -> noSem (raiseEntailment @m s u v (\env givens -> contextLevelLeSound u v env proof givens)))
                (\sem -> noSem (raiseEntailment @m s u v sem))
