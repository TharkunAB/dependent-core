{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | UNFINISHED. This module checks part of the @-XStratifiedTypes@ proposal.
GHC does not implement the proposed flag.

The proofs cover contextual level bounds and substitution for one binder.

TODO

Preserve the identity of the lifted code in the result of
@instantiateLift@. Prove that instantiation commutes with conversion.
-}
module DHCore.Dep.Stratified.Context (
    LevelBound (..),
    LevelGiven (..),
    SatisfiesLevels (..),
    ContextLevelLe (..),
    contextLevelLeSound,
    substLevel (..),
    substLevelGivens (..),
    evalSubstLevel,
    instantiateLevelLe,
    instantiateContextLevelLe,
    instantiateModeContext,
    substStratCode,
    CodeAtBound (..),
    instantiateLift,
    noLoweredUniverseLift,
) where

import Data.Kind (Type)
import Data.Logic.Adjoint.Level.Dependent (
    LevelEnv (..),
    LevelExpr (..),
    LevelLe (..),
    StratCode (..),
    evalLevel (..),
    leMaxL,
    leMaxLub,
    leTrans,
    levelLeSound,
    notLeSuccSelf,
 )
import Data.Logic.Adjoint.Mode.Dependent (
    CtxGe (..),
    LaxGe,
    LaxMode (LaxT),
    ModeAnn (..),
    ModeTheory,
    ctxGeTrans,
 )
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

{- Note [Contextual universe bounds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Level variables index a separate schematic context. LVar Zero selects
its newest binder. Substitution replaces that binder and moves each
older index down by one. It changes no mode annotation.

A Given carries a mode. The adjoint context predicate CtxGe checks
which judgments can use that context. Natural-number valuations interpret
the bounds independently of these modes. A bound on a code's formation
level classifies the code. It gives no conversion between payload types.
-}

-- | A bound in the level context.
data LevelBound = LevelBound LevelExpr LevelExpr

-- | An occurrence of the specified bound in the context.
type LevelGiven :: forall {mode :: Type}. [ModeAnn mode LevelBound] -> LevelExpr -> LevelExpr -> Type
data LevelGiven gs u v where
    LevelHere :: LevelGiven (MkModeAnn m ('LevelBound u v) : gs) u v
    LevelThere :: LevelGiven gs u v -> LevelGiven (g : gs) u v

-- | A valuation with evidence for every Given in the context.
type SatisfiesLevels :: forall {mode :: Type}. LevelEnv -> [ModeAnn mode LevelBound] -> Type
data SatisfiesLevels env gs where
    SatisfiesNil :: SatisfiesLevels env '[]
    SatisfiesCons ::
        LE (evalLevel env u) (evalLevel env v) ->
        SatisfiesLevels env gs ->
        SatisfiesLevels env (MkModeAnn m ('LevelBound u v) : gs)

-- | Level entailment using Givens and the valuation-independent rules.
type ContextLevelLe :: forall {mode :: Type}. [ModeAnn mode LevelBound] -> LevelExpr -> LevelExpr -> Type
data ContextLevelLe gs u v where
    CLGiven :: LevelGiven gs u v -> ContextLevelLe gs u v
    CLUniversal :: LevelLe u v -> ContextLevelLe gs u v
    CLTrans ::
        foreach (v :: LevelExpr) ->
        ContextLevelLe gs u v ->
        ContextLevelLe gs v w ->
        ContextLevelLe gs u w
    CLUpMono :: ContextLevelLe gs u v -> ContextLevelLe gs (LUp u) (LUp v)
    CLUpCancel :: ContextLevelLe gs (LUp u) (LUp v) -> ContextLevelLe gs u v
    CLMaxLub :: ContextLevelLe gs u w -> ContextLevelLe gs v w -> ContextLevelLe gs (LMax u v) w

-- | Retrieve the evidence for one Given from a valuation of the context.
lookupGiven :: LevelGiven gs u v -> SatisfiesLevels env gs -> LE (evalLevel env u) (evalLevel env v)
lookupGiven LevelHere (SatisfiesCons p _) = p
lookupGiven (LevelThere g) (SatisfiesCons _ rest) = lookupGiven g rest

-- | Every derivable bound holds in each valuation that satisfies its Givens.
contextLevelLeSound ::
    foreach (u :: LevelExpr) (v :: LevelExpr) (env :: LevelEnv) ->
    ContextLevelLe gs u v ->
    SatisfiesLevels env gs ->
    LE (evalLevel env u) (evalLevel env v)
contextLevelLeSound u v env proof givens = case proof of
    CLGiven g -> lookupGiven g givens
    CLUniversal p -> levelLeSound u v p env
    CLTrans mid p q ->
        leTrans (contextLevelLeSound u mid env p givens) (contextLevelLeSound mid v env q givens)
    CLUpMono p -> case u of
        LUp u' -> case v of
            LUp v' -> LESucc (contextLevelLeSound u' v' env p givens)
    CLUpCancel p -> case contextLevelLeSound (LUp u) (LUp v) env p givens of
        LESucc q -> q
    CLMaxLub p q -> case u of
        LMax u' v' ->
            leMaxLub
                (evalLevel env u')
                (evalLevel env v')
                (contextLevelLeSound u' v env p givens)
                (contextLevelLeSound v' v env q givens)

-- | Instantiate the newest schematic binder in a level expression.
substLevel :: LevelExpr -> LevelExpr -> LevelExpr
substLevel _ L0 = L0
substLevel t (LUp l) = LUp (substLevel t l)
substLevel t (LMax l r) = LMax (substLevel t l) (substLevel t r)
substLevel t (LVar Zero) = t
substLevel _ (LVar (Succ n)) = LVar n

-- | Instantiate the newest binder in each bound of a mode-annotated context.
substLevelGivens :: LevelExpr -> [ModeAnn mode LevelBound] -> [ModeAnn mode LevelBound]
substLevelGivens _ [] = []
substLevelGivens t (MkModeAnn m (LevelBound u v) : gs) =
    MkModeAnn m (LevelBound (substLevel t u) (substLevel t v)) : substLevelGivens t gs

-- | Keep the position of a Given when instantiating the level context.
substLevelGiven ::
    foreach (t :: LevelExpr) (gs :: [ModeAnn mode LevelBound]) ->
    LevelGiven gs u v ->
    LevelGiven (substLevelGivens t gs) (substLevel t u) (substLevel t v)
substLevelGiven _ (MkModeAnn _ (LevelBound _ _) : _) LevelHere = LevelHere
substLevelGiven t (MkModeAnn _ (LevelBound _ _) : gs) (LevelThere g) =
    LevelThere (substLevelGiven t gs g)

-- | Substitute in an unconditional bound by preserving its derivation rules.
substLevelLe ::
    foreach (t :: LevelExpr) (u :: LevelExpr) (v :: LevelExpr) ->
    LevelLe u v -> LevelLe (substLevel t u) (substLevel t v)
substLevelLe t u v proof = case proof of
    LLRefl -> LLRefl
    LLZero -> LLZero
    LLUp -> LLUp
    LLTrans mid p q ->
        LLTrans (substLevel t mid) (substLevelLe t u mid p) (substLevelLe t mid v q)
    LLUpMono p -> case u of
        LUp u' -> case v of
            LUp v' -> LLUpMono (substLevelLe t u' v' p)
    LLUpCancel p -> LLUpCancel (substLevelLe t (LUp u) (LUp v) p)
    LLMaxL -> case v of
        LMax _ _ -> LLMaxL
    LLMaxR -> case v of
        LMax _ _ -> LLMaxR
    LLMaxLub p q -> case u of
        LMax l r -> LLMaxLub (substLevelLe t l v p) (substLevelLe t r v q)
    LLUpMaxDist -> case u of
        LUp (LMax _ _) -> LLUpMaxDist

-- | Instantiate a derivation so its bound can be reused before selecting a valuation.
instantiateContextLevelLe ::
    foreach (t :: LevelExpr) (gs :: [ModeAnn mode LevelBound]) ->
    foreach (u :: LevelExpr) (v :: LevelExpr) ->
    ContextLevelLe gs u v ->
    ContextLevelLe (substLevelGivens t gs) (substLevel t u) (substLevel t v)
instantiateContextLevelLe t gs u v proof = case proof of
    CLGiven g -> CLGiven (substLevelGiven t gs g)
    CLUniversal p -> CLUniversal (substLevelLe t u v p)
    CLTrans mid p q ->
        CLTrans
            (substLevel t mid)
            (instantiateContextLevelLe t gs u mid p)
            (instantiateContextLevelLe t gs mid v q)
    CLUpMono p -> case u of
        LUp u' -> case v of
            LUp v' -> CLUpMono (instantiateContextLevelLe t gs u' v' p)
    CLUpCancel p -> CLUpCancel (instantiateContextLevelLe t gs (LUp u) (LUp v) p)
    CLMaxLub p q -> case u of
        LMax l r ->
            CLMaxLub (instantiateContextLevelLe t gs l v p) (instantiateContextLevelLe t gs r v q)

-- | Interpret a substituted expression by extending its valuation at the binder.
evalSubstLevel ::
    foreach (t :: LevelExpr) (l :: LevelExpr) (env :: LevelEnv) ->
    evalLevel env (substLevel t l) :~: evalLevel (EnvCons (evalLevel env t) env) l
evalSubstLevel _ L0 _ = Refl
evalSubstLevel t (LUp u) env = case evalSubstLevel t u env of
    Refl -> Refl
evalSubstLevel t (LMax u v) env = case evalSubstLevel t u env of
    Refl -> case evalSubstLevel t v env of
        Refl -> Refl
evalSubstLevel _ (LVar Zero) _ = Refl
evalSubstLevel _ (LVar (Succ _)) _ = Refl

-- | Extend a valuation that satisfies the substituted Givens.
extendLevelValuation ::
    foreach (t :: LevelExpr) (gs :: [ModeAnn mode LevelBound]) (env :: LevelEnv) ->
    SatisfiesLevels env (substLevelGivens t gs) ->
    SatisfiesLevels (EnvCons (evalLevel env t) env) gs
extendLevelValuation _ [] _ SatisfiesNil = SatisfiesNil
extendLevelValuation t (MkModeAnn _ (LevelBound u v) : gs) env (SatisfiesCons p rest) =
    case evalSubstLevel t u env of
        Refl -> case evalSubstLevel t v env of
            Refl -> SatisfiesCons p (extendLevelValuation t gs env rest)

-- | Derive the instantiated bound using the instantiated Givens.
instantiateLevelLe ::
    foreach (t :: LevelExpr) (gs :: [ModeAnn mode LevelBound]) ->
    foreach (u :: LevelExpr) (v :: LevelExpr) (env :: LevelEnv) ->
    ContextLevelLe gs u v ->
    SatisfiesLevels env (substLevelGivens t gs) ->
    LE (evalLevel env (substLevel t u)) (evalLevel env (substLevel t v))
instantiateLevelLe t gs u v env proof givens =
    case evalSubstLevel t u env of
        Refl -> case evalSubstLevel t v env of
            Refl ->
                contextLevelLeSound
                    u
                    v
                    (EnvCons (evalLevel env t) env)
                    proof
                    (extendLevelValuation t gs env givens)

-- | Instantiation preserves the adjoint context predicate.
substModeContext ::
    foreach (t :: LevelExpr) (gs :: [ModeAnn mode LevelBound]) ->
    CtxGe ge m gs -> CtxGe ge m (substLevelGivens t gs)
substModeContext _ [] CtxGeNil = CtxGeNil
substModeContext t (MkModeAnn _ (LevelBound _ _) : gs) (CtxGeCons edge rest) =
    CtxGeCons edge (substModeContext t gs rest)

-- | An instantiated context remains available across a permitted mode edge.
instantiateModeContext ::
    foreach (t :: LevelExpr) (gs :: [ModeAnn mode LevelBound]) ->
    ModeTheory mode ge hasRule ->
    CtxGe ge m gs ->
    ge m k ->
    CtxGe ge k (substLevelGivens t gs)
instantiateModeContext t gs mt available edge =
    ctxGeTrans mt (substModeContext t gs available) edge

-- | Instantiate level binders in a formation code.
substStratCode ::
    foreach (t :: LevelExpr) ->
    StratCode u ->
    StratCode (substLevel t u)
substStratCode _ SCUnit = SCUnit
substStratCode _ SCEmpty = SCEmpty
substStratCode _ SCBool = SCBool
substStratCode _ SCNat = SCNat
substStratCode _ SCProp = SCProp
substStratCode t (SCUniv u) = SCUniv (substLevel t u)
substStratCode t (SCULift u v a) =
    SCULift (substLevel t u) (substLevel t v) (substStratCode t a)
substStratCode t (SCPi a b) = SCPi (substStratCode t a) (substStratCode t b)
substStratCode t (SCSigma a b) = SCSigma (substStratCode t a) (substStratCode t b)
substStratCode t (SCProd a b) = SCProd (substStratCode t a) (substStratCode t b)
substStratCode t (SCSum a b) = SCSum (substStratCode t a) (substStratCode t b)

{- | A code in a logical context with a formation bound at the given valuation.
'LaxT' is the logical mode under the existing Core termination-mode isomorphism.
-}
type CodeAtBound :: [ModeAnn LaxMode LevelBound] -> LevelEnv -> LevelExpr -> LevelExpr -> Type
data CodeAtBound gs env u k where
    CodeAtBound ::
        CtxGe LaxGe LaxT gs ->
        StratCode u ->
        LE (evalLevel env u) (evalLevel env k) ->
        CodeAtBound gs env u k

-- | Instantiate an explicit lift in an admissible logical context.
instantiateLift ::
    foreach (t :: LevelExpr) (gs :: [ModeAnn LaxMode LevelBound]) ->
    foreach (u :: LevelExpr) (v :: LevelExpr) (k :: LevelExpr) (env :: LevelEnv) ->
    CtxGe LaxGe LaxT gs ->
    StratCode u ->
    ContextLevelLe gs (LMax u v) k ->
    SatisfiesLevels env (substLevelGivens t gs) ->
    CodeAtBound
        (substLevelGivens t gs)
        env
        (LMax (substLevel t u) (substLevel t v))
        (substLevel t k)
instantiateLift t gs u v k env available a proof givens =
    CodeAtBound
        (substModeContext t gs available)
        (SCULift (substLevel t u) (substLevel t v) (substStratCode t a))
        (instantiateLevelLe t gs (LMax u v) k env proof givens)

-- | Any model of the Givens refutes lowering a lifted universe to its own level.
noLoweredUniverseLift ::
    foreach (u :: LevelExpr) (v :: LevelExpr) (env :: LevelEnv) ->
    SatisfiesLevels env gs ->
    ContextLevelLe gs (LMax (LUp u) v) u ->
    Void
noLoweredUniverseLift u v env givens proof =
    notLeSuccSelf
        ( leTrans
            (leMaxL (Succ (evalLevel env u)) (evalLevel env v))
            (contextLevelLeSound (LMax (LUp u) v) u env proof givens)
        )
