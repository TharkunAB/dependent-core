{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | UNFINISHED. This module checks part of the @-XStratifiedTypes@ proposal.
GHC does not implement the proposed flag.

The decision procedure covers finite telescopes of lower bounds. Each
bound can refer only to older variables.

TODO

Extend the procedure to arbitrary Givens. Prove entailment or
refutation while preserving the free variables and the mode of each bound.
-}
module DHCore.Dep.Stratified.LowerBound (
    LowerBoundContext,
    LowerBoundSem,
    DecLowerBound (..),
    decLowerBound,
    telescopeBounds (..),
    DecLevelContext (..),
    decTelescope,
) where

import DHCore.Dep.Stratified.Context (
    ContextLevelLe (..),
    LevelBound (..),
    LevelGiven (..),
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
import Data.Nat.Dependent (LE, Nat (..), maxNat (..))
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

-- | Transport both endpoints of each Given under a new binder.
weakenBounds :: [ModeAnn mode LevelBound] -> [ModeAnn mode LevelBound]
weakenBounds [] = []
weakenBounds (MkModeAnn m (LevelBound u v) : gs) =
    MkModeAnn m (LevelBound (weakenLevel u) (weakenLevel v)) : weakenBounds gs

-- | Turn scoped lower bounds into the original mode-annotated Givens.
telescopeBounds :: [ModeAnn mode LevelExpr] -> [ModeAnn mode LevelBound]
telescopeBounds [] = []
telescopeBounds (MkModeAnn m s : ss) =
    MkModeAnn m (LevelBound (weakenLevel s) (LVar Zero)) : weakenBounds (telescopeBounds ss)

-- | The newest bound uses an erased mode. The older bounds retain their modes.
type HeadContext (m :: mode) (s :: LevelExpr) (ss :: [ModeAnn mode LevelExpr]) =
    MkModeAnn m ('LevelBound (weakenLevel s) (LVar Zero)) : weakenBounds (telescopeBounds ss)

-- | Semantic entailment in the valuations satisfying the original context.
type ContextSem (gs :: [ModeAnn mode LevelBound]) (u :: LevelExpr) (v :: LevelExpr) =
    foreach (env :: LevelEnv) -> SatisfiesLevels env gs -> LE (evalLevel env u) (evalLevel env v)

-- | A contextual derivation or two refutations from the unconditional solver.
type DecLevelContext :: forall {mode :: Type}. [ModeAnn mode LevelBound] -> LevelExpr -> LevelExpr -> Type
data DecLevelContext gs u v where
    ContextYes :: ContextLevelLe gs u v -> DecLevelContext gs u v
    ContextNo ::
        (ContextLevelLe gs u v -> Void) ->
        (ContextSem gs u v -> Void) ->
        DecLevelContext gs u v

-- | Rewrite a query with all lower bounds, leaving free older variables unchanged.
rho :: [ModeAnn mode LevelExpr] -> LevelExpr -> LevelExpr
rho [] u = u
rho (MkModeAnn _ s : ss) u = rhoHead s ss u

-- | Rewrite under the newest bound and its older telescope.
rhoHead :: LevelExpr -> [ModeAnn mode LevelExpr] -> LevelExpr -> LevelExpr
rhoHead _ _ L0 = L0
rhoHead s ss (LUp u) = LUp (rhoHead s ss u)
rhoHead s ss (LMax u v) = LMax (rhoHead s ss u) (rhoHead s ss v)
rhoHead s ss (LVar Zero) = LMax (LVar Zero) (weakenLevel (rho ss s))
rhoHead _ ss (LVar (Succ i)) = weakenLevel (rho ss (LVar i))

-- | Map inequalities through both operands of maximum.
contextMaxMono ::
    foreach (u :: LevelExpr) (v :: LevelExpr) ->
    ContextLevelLe gs a u ->
    ContextLevelLe gs b v ->
    ContextLevelLe gs (LMax a b) (LMax u v)
contextMaxMono u v a b =
    CLMaxLub (CLTrans u a (CLUniversal LLMaxL)) (CLTrans v b (CLUniversal LLMaxR))

-- | Keep the position of a Given under a new binder.
weakenGiven ::
    foreach (gs :: [ModeAnn mode LevelBound]) ->
    LevelGiven gs u v ->
    LevelGiven (weakenBounds gs) (weakenLevel u) (weakenLevel v)
weakenGiven (MkModeAnn _ (LevelBound _ _) : _) LevelHere = LevelHere
weakenGiven (MkModeAnn _ (LevelBound _ _) : gs) (LevelThere g) =
    LevelThere (weakenGiven gs g)

-- | Weaken an unconditional bound by preserving its derivation rules.
weakenLevelLe ::
    foreach (u :: LevelExpr) (v :: LevelExpr) ->
    LevelLe u v -> LevelLe (weakenLevel u) (weakenLevel v)
weakenLevelLe u v proof = case proof of
    LLRefl -> LLRefl
    LLZero -> LLZero
    LLUp -> LLUp
    LLTrans mid p q ->
        LLTrans (weakenLevel mid) (weakenLevelLe u mid p) (weakenLevelLe mid v q)
    LLUpMono p -> case u of
        LUp u' -> case v of
            LUp v' -> LLUpMono (weakenLevelLe u' v' p)
    LLUpCancel p -> LLUpCancel (weakenLevelLe (LUp u) (LUp v) p)
    LLMaxL -> case v of
        LMax _ _ -> LLMaxL
    LLMaxR -> case v of
        LMax _ _ -> LLMaxR
    LLMaxLub p q -> case u of
        LMax l r -> LLMaxLub (weakenLevelLe l v p) (weakenLevelLe r v q)
    LLUpMaxDist -> case u of
        LUp (LMax _ _) -> LLUpMaxDist

-- | Weaken a derivation and insert the new head Given.
liftTail ::
    forall {mode :: Type} {headBound :: ModeAnn mode LevelBound}.
    foreach (gs :: [ModeAnn mode LevelBound]) ->
    foreach (u :: LevelExpr) (v :: LevelExpr) ->
    ContextLevelLe gs u v ->
    ContextLevelLe (headBound : weakenBounds gs) (weakenLevel u) (weakenLevel v)
liftTail gs u v proof = case proof of
    CLGiven g -> CLGiven (LevelThere (weakenGiven gs g))
    CLUniversal p -> CLUniversal (weakenLevelLe u v p)
    CLTrans mid p q ->
        CLTrans
            (weakenLevel mid)
            (liftTail gs u mid p)
            (liftTail gs mid v q)
    CLUpMono p -> case u of
        LUp u' -> case v of
            LUp v' -> CLUpMono (liftTail gs u' v' p)
    CLUpCancel p -> CLUpCancel (liftTail gs (LUp u) (LUp v) p)
    CLMaxLub p q -> case u of
        LMax l r ->
            CLMaxLub (liftTail gs l v p) (liftTail gs r v q)

-- | The telescope makes each query equivalent to its transformed query.
telescopeEquiv ::
    foreach (bs :: [ModeAnn mode LevelExpr]) (u :: LevelExpr) ->
    (ContextLevelLe (telescopeBounds bs) u (rho bs u), ContextLevelLe (telescopeBounds bs) (rho bs u) u)
telescopeEquiv [] _ = (CLUniversal LLRefl, CLUniversal LLRefl)
telescopeEquiv (MkModeAnn m s : ss) u = headEquiv @m s ss u

-- | Prove equivalence in the original context after adding the newest bound.
headEquiv ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (ss :: [ModeAnn mode LevelExpr]) (u :: LevelExpr) ->
    (ContextLevelLe (HeadContext m s ss) u (rhoHead s ss u), ContextLevelLe (HeadContext m s ss) (rhoHead s ss u) u)
headEquiv _ _ L0 = (CLUniversal LLRefl, CLUniversal LLRefl)
headEquiv s ss (LUp u) = case headEquiv @m s ss u of
    (up, down) -> (CLUpMono up, CLUpMono down)
headEquiv s ss (LMax u v) = case (headEquiv @m s ss u, headEquiv @m s ss v) of
    ((upU, downU), (upV, downV)) ->
        ( contextMaxMono (rhoHead s ss u) (rhoHead s ss v) upU upV
        , contextMaxMono u v downU downV
        )
headEquiv _ [] (LVar Zero) =
    (CLUniversal LLMaxL, CLMaxLub (CLUniversal LLRefl) (CLGiven LevelHere))
headEquiv s ss@(_ : _) (LVar Zero) = case telescopeEquiv ss s of
    (_, down) ->
        ( CLUniversal LLMaxL
        , CLMaxLub
            (CLUniversal LLRefl)
            (CLTrans (weakenLevel s) (liftTail (telescopeBounds ss) (rho ss s) s down) (CLGiven LevelHere))
        )
headEquiv _ [] (LVar (Succ _)) = (CLUniversal LLRefl, CLUniversal LLRefl)
headEquiv _ ss@(_ : _) (LVar (Succ i)) = case telescopeEquiv ss (LVar i) of
    (up, down) ->
        ( liftTail (telescopeBounds ss) (LVar i) (rho ss (LVar i)) up
        , liftTail (telescopeBounds ss) (rho ss (LVar i)) (LVar i) down
        )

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

-- | Raise older variables first and preserve the unconstrained tail.
raised :: [ModeAnn mode LevelExpr] -> LevelEnv -> LevelEnv
raised [] env = env
raised (MkModeAnn _ s : ss) env = raiseHead s ss env

-- | Raise the newest slot against its bound in the adjusted older valuation.
raiseHead :: LevelExpr -> [ModeAnn mode LevelExpr] -> LevelEnv -> LevelEnv
raiseHead s ss env =
    let rest = raised ss (older env)
     in EnvCons (maxNat (lookupLevelEnv env Zero) (evalLevel rest s)) rest

-- | Evaluate the rewritten query in the original valuation.
evalRho ::
    foreach (env :: LevelEnv) (bs :: [ModeAnn mode LevelExpr]) (u :: LevelExpr) ->
    evalLevel env (rho bs u) :~: evalLevel (raised bs env) u
evalRho _ [] _ = Refl
evalRho env (MkModeAnn _ s : ss) u = evalRhoHead env s ss u

-- | The newest replacement agrees with reading the raised valuation.
evalRhoHead ::
    foreach (env :: LevelEnv) (s :: LevelExpr) (ss :: [ModeAnn mode LevelExpr]) (u :: LevelExpr) ->
    evalLevel env (rhoHead s ss u) :~: evalLevel (raiseHead s ss env) u
evalRhoHead _ _ _ L0 = Refl
evalRhoHead env s ss (LUp u) = case evalRhoHead env s ss u of Refl -> Refl
evalRhoHead env s ss (LMax u v) = case evalRhoHead env s ss u of
    Refl -> case evalRhoHead env s ss v of Refl -> Refl
evalRhoHead env s ss (LVar Zero) = case evalWeaken env (rho ss s) of
    Refl -> case evalRho (older env) ss s of Refl -> Refl
evalRhoHead env _ ss (LVar (Succ i)) = case evalWeaken env (rho ss (LVar i)) of
    Refl -> evalRho (older env) ss (LVar i)

-- | Existing Givens remain satisfied when adding one unused valuation slot.
weakenSatisfies ::
    foreach (x :: Nat) (env :: LevelEnv) (gs :: [ModeAnn mode LevelBound]) ->
    SatisfiesLevels env gs -> SatisfiesLevels (EnvCons x env) (weakenBounds gs)
weakenSatisfies _ _ [] SatisfiesNil = SatisfiesNil
weakenSatisfies x env (MkModeAnn _ (LevelBound u v) : gs) (SatisfiesCons p rest) =
    case evalWeaken (EnvCons x env) u of
        Refl -> case evalWeaken (EnvCons x env) v of
            Refl -> SatisfiesCons p (weakenSatisfies x env gs rest)

-- | The raised valuation satisfies every original Given in the telescope.
telescopeSatisfies ::
    foreach (bs :: [ModeAnn mode LevelExpr]) (env :: LevelEnv) ->
    SatisfiesLevels (raised bs env) (telescopeBounds bs)
telescopeSatisfies [] _ = SatisfiesNil
telescopeSatisfies (MkModeAnn m s : ss) env = headSatisfies @m s ss env

-- | Prove the newest bound and transport the satisfied older bounds.
headSatisfies ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (ss :: [ModeAnn mode LevelExpr]) (env :: LevelEnv) ->
    SatisfiesLevels (raiseHead s ss env) (HeadContext m s ss)
headSatisfies s ss env = case evalWeaken (raiseHead s ss env) s of
    Refl ->
        SatisfiesCons
            (leMaxR (lookupLevelEnv env Zero) (evalLevel (raised ss (older env)) s))
            ( weakenSatisfies
                (maxNat (lookupLevelEnv env Zero) (evalLevel (raised ss (older env)) s))
                (raised ss (older env))
                (telescopeBounds ss)
                (telescopeSatisfies ss (older env))
            )

-- | Use contextual entailment at every raised valuation to remove the Givens.
raiseEntailment ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (ss :: [ModeAnn mode LevelExpr]) (u :: LevelExpr) (v :: LevelExpr) ->
    ContextSem (HeadContext m s ss) u v ->
    SemLevelLe (rhoHead s ss u) (rhoHead s ss v)
raiseEntailment s ss u v sem env =
    case evalRhoHead env s ss u of
        Refl -> case evalRhoHead env s ss v of
            Refl -> sem (raiseHead s ss env) (headSatisfies @m s ss env)

{- Note [Lower-bound telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The newest lower bound may refer to all older slots. Raise those slots first.
Then raise the newest slot against its bound in the resulting valuation. The
reverse order can destroy the newest Given when its bound depends on an older
slot. The empty telescope retains the complete free tail.

The singleton entry has an erased head mode. Both entry points call decHead,
which uses the head mode only in types. The tail keeps its mode annotations
through weakening. Adjoint access to those modes remains a CtxGe judgment.
-}

-- | Decide the query after using the original newest and older Givens.
decHead ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (ss :: [ModeAnn mode LevelExpr]) (u :: LevelExpr) (v :: LevelExpr) ->
    DecLevelContext (HeadContext m s ss) u v
decHead s ss u v =
    case decLevelLe (rhoHead s ss u) (rhoHead s ss v) of
        DecLevelLeYes proof _ -> case (headEquiv @m s ss u, headEquiv @m s ss v) of
            ((up, _), (_, down)) ->
                ContextYes
                    ( CLTrans
                        (rhoHead s ss u)
                        up
                        (CLTrans (rhoHead s ss v) (CLUniversal proof) down)
                    )
        DecLevelLeNo noSem _ ->
            ContextNo
                (\proof -> noSem (raiseEntailment @m s ss u v (\env givens -> contextLevelLeSound u v env proof givens)))
                (\sem -> noSem (raiseEntailment @m s ss u v sem))

-- | Decide level entailment for a finite lower-bound telescope.
decTelescope ::
    foreach (bs :: [ModeAnn mode LevelExpr]) (u :: LevelExpr) (v :: LevelExpr) ->
    DecLevelContext (telescopeBounds bs) u v
decTelescope [] u v = case decLevelLe u v of
    DecLevelLeYes proof _ -> ContextYes (CLUniversal proof)
    DecLevelLeNo noSem _ ->
        ContextNo
            (\proof -> noSem (\env -> contextLevelLeSound u v env proof SatisfiesNil))
            (\sem -> noSem (\env -> sem env SatisfiesNil))
decTelescope (MkModeAnn m s : ss) u v = decHead @m s ss u v

-- | Decide a query under the specified singleton lower bound.
decLowerBound ::
    forall {mode :: Type} (m :: mode).
    foreach (s :: LevelExpr) (u :: LevelExpr) (v :: LevelExpr) ->
    DecLowerBound m s u v
decLowerBound s u v = case decHead @m s [] u v of
    ContextYes proof -> LowerBoundYes proof
    ContextNo noProof noSem -> LowerBoundNo noProof noSem
