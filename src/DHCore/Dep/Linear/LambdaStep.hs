{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Open reduction preserves typed usage in the ordinary lambda fragment.
module DHCore.Dep.Linear.LambdaStep (
    LambdaStepResult (..),
    LambdaChainResult (..),
    lambdaTypeMatches,
    preserveLambdaChainStep,
    preserveLambdaChainSteps,
    preserveLambdaStep,
    preserveLambdaSteps,
) where

import DHCore.Dep.Context (lookupEntryUnique, typeOfD)
import DHCore.Dep.Desc (FreshArg4 (..), FreshArgs4 (..), FreshTm4 (..))
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Fresh (FreshTy (..), FreshTyView (..), fTyTArr, fTyTypeHeadLifted, freshTyView)
import DHCore.Dep.Linear.LambdaBeta (
    LambdaBetaResult (..),
    LambdaChain (..),
    LambdaChainCut (..),
    cutLambdaChain,
    lambdaChainTyped,
    lambdaType,
    lambdaTypedUsage,
    preserveLambdaBeta,
 )
import DHCore.Dep.Linear.Preserve (sameLenR)
import DHCore.Dep.Linear.Tier (LambdaMultiplicity (..), LambdaUsage (..))
import DHCore.Dep.Linear.TypedUsage (typedUsageLen)
import DHCore.Dep.Linear.Usage (SubCtx, UsageCtx, scaleCtx, subCtxAdd, subCtxRefl, subCtxTrans)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (Step (..), StepsTo, stepTarget)
import DHCore.Dep.Syntax (Expr (..), Ty (..), TypeHeadLifted, lowerTy (..))
import DHCore.Dep.Typing (Entry (..), HasType, HasTypeM (..), WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Agreement between a lifted 'LambdaUsage' type and a 'HasType' type up to ordinary arrow heads.
type LambdaTyAgree :: Ty -> Ty -> Type
data LambdaTyAgree a b where
    LTARefl :: LambdaTyAgree a a
    LTAArr ::
        LambdaTyAgree a1 a2 ->
        LambdaTyAgree b1 b2 ->
        LambdaTyAgree (TArr tm mf mp TypeHeadLifted TypeHeadLifted a1 b1) (TArr tm mf mp h1 h2 a2 b2)

-- | Lowering preserves agreement up to ordinary arrow heads.
lowerLambdaTyAgree :: LambdaTyAgree a b -> LambdaTyAgree (lowerTy a) (lowerTy b)
lowerLambdaTyAgree LTARefl = LTARefl
lowerLambdaTyAgree (LTAArr eqA eqB) = LTAArr (lowerLambdaTyAgree eqA) (lowerLambdaTyAgree eqB)

-- | Freshness transfers from a 'HasType' type to an agreeing lifted 'LambdaUsage' type.
freshLambdaTyAgree :: foreach (c :: Nat) -> LambdaTyAgree a b -> FreshTy c b -> FreshTy c a
freshLambdaTyAgree _ LTARefl fr = fr
freshLambdaTyAgree c (LTAArr eqA eqB) fr = case freshTyView fr of
    FreshTyView (TArr tm mf mp _ _ a2 b2) (FrCon4 (FrArgsCons4 (FrOne4 fmf) (FrArgsCons4 (FrOne4 fmp) (FrArgsCons4 (FrOne4 _) (FrArgsCons4 (FrOne4 _) (FrArgsCons4 (FrOne4 fa) (FrArgsCons4 (FrOne4 fb) FrArgsNil4))))))) ->
        fTyTArr
            tm
            (FreshTy mf fmf)
            (FreshTy mp fmp)
            fTyTypeHeadLifted
            fTyTypeHeadLifted
            (freshLambdaTyAgree c eqA (FreshTy a2 fa))
            (freshLambdaTyAgree c eqB (FreshTy b2 fb))

-- | In this fragment the usage derivation agrees with typing up to ordinary arrow representation heads.
lambdaTypeAgree ::
    foreach (g :: List Entry) (e :: Expr) ->
    LambdaUsage allowMany g e a d ->
    HasType sig g e b ->
    LambdaTyAgree a b
lambdaTypeAgree _ (EVar _) (LUVar l) (TyVar r) = case lookupEntryUnique l r of
    Refl -> LTARefl
lambdaTypeAgree _ (EVar _) (LUVar l) (TyVarR r) = case lookupEntryUnique l r of {}
lambdaTypeAgree _ (EVar _) (LUVar l) (TyVarTR r) = case lookupEntryUnique l r of {}
lambdaTypeAgree g (ELam _ _ a b) (LULam _ _ db _) (TyLam _ _ _ tb _ _) =
    LTAArr LTARefl (lowerLambdaTyAgree (lambdaTypeAgree (ETerm a : g) b db tb))
lambdaTypeAgree g (EApp f _) (LUApp _ _ df _) (TyApp tf _) =
    case lambdaTypeAgree g f df tf of
        LTARefl -> LTARefl
        LTAArr _ eqB -> eqB
lambdaTypeAgree g (EApp f _) (LUApp _ _ df _) (TyAppR tf _) = case lambdaTypeAgree g f df tf of {}

-- | Check exact type equality between a lifted usage derivation and a typing derivation.
lambdaTypeMatches ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    LambdaUsage allowMany g e a d ->
    HasType sig g e b ->
    Maybe (a :~: b)
lambdaTypeMatches sig g e lu ty = case (lambdaType g e lu, typeOfD sig g e ty) of
    (Is a, Is b) -> eqTy a b

-- | The closed arrow annotation determines its usage coefficient.
sameLambdaMultiplicity ::
    LambdaMultiplicity allowMany mp p ->
    LambdaMultiplicity allowMany mp q ->
    p :~: q
sameLambdaMultiplicity LambdaOne LambdaOne = Refl
sameLambdaMultiplicity LambdaMany LambdaMany = Refl

-- | A typed reduct in the ordinary lambda fragment within the original usage budget.
type LambdaStepResult :: Bool -> Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaStepResult allowMany sig g e a bound where
    LambdaStepResult ::
        HasType sig g e a ->
        LambdaUsage allowMany g e a d ->
        SubCtx d bound ->
        LambdaStepResult allowMany sig g e a bound

-- | Internal reduct keeping separate typing and lifted usage result types during 'SAppL' recursion.
type LambdaStepAgreeResult :: Bool -> Sig -> List Entry -> Expr -> Ty -> Ty -> UsageCtx -> Type
data LambdaStepAgreeResult allowMany sig g e a b bound where
    LambdaStepAgreeResult ::
        HasType sig g e b ->
        LambdaUsage allowMany g e a d ->
        SubCtx d bound ->
        LambdaStepAgreeResult allowMany sig g e a b bound

{- Note [Reduction in the ordinary lambda fragment]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary lambda is a value. In an application the function can step,
or an ordinary lambda can consume its argument in a beta step. The other
application rules need a retained lambda, a cast, or a sub-multiplicity
or size coercion at the head. None of those heads has a LambdaUsage
derivation. Match the impossible head directly in each of those rules.
-}

-- | Preserve the ordinary lambda derivation across a Core step with agreeing result types.
preserveLambdaStepAgree ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e b ->
    LambdaUsage allowMany g e a d ->
    Step sig g e e' ->
    LambdaStepAgreeResult allowMany sig g e' a b d
preserveLambdaStepAgree _ _ (EVar _) _ _ _ step = case step of {}
preserveLambdaStepAgree _ _ (ELam _ _ _ _) _ _ _ step = case step of {}
preserveLambdaStepAgree sig g (EApp (ELam mode mult dom body) arg) wf typed (LUApp p grade df da) SBeta =
    case (typed, df) of
        (TyApp (TyLam _ _ _ tb fresh _) ta, LULam _ binderGrade db use) ->
            case sameLambdaMultiplicity grade binderGrade of
                Refl ->
                    let freshUsage = freshLambdaTyAgree Zero (lambdaTypeAgree (ETerm dom : g) body db tb) fresh
                     in case preserveLambdaBeta sig g dom body arg p freshUsage ta db use da of
                            LambdaBetaResult certificate _ below ->
                                let reduct = preserveOpen sig g wf (EApp (ELam mode mult dom body) arg) typed SBeta
                                 in LambdaStepAgreeResult reduct certificate below
        (TyAppR tf _, _) -> case lambdaTypeAgree g (ELam mode mult dom body) df tf of {}
preserveLambdaStepAgree sig g (EApp f a) wf typed (LUApp p mult df da) (SAppL step) = case typed of
    TyApp tf ta -> case preserveLambdaStepAgree sig g f wf tf df step of
        LambdaStepAgreeResult tf' df' below -> case sameLenR (typedUsageLen (lambdaTypedUsage g a da)) of
            Is grade ->
                LambdaStepAgreeResult (TyApp tf' ta) (LUApp p mult df' da) (subCtxAdd below (subCtxRefl (scaleCtx p grade)))
    TyAppR tf _ -> case lambdaTypeAgree g f df tf of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) SBetaR = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SSubMultAppOne _) = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SSubMultAppArr _) = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SSubMultAppPi _) = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) SPushRApp = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) SPushRAppR = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SPushRAppSM _ _) = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SPushRAppCS _) = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SPushRAppCloseCo _) = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SCoerceSizeAppFun _) = case f of {}
preserveLambdaStepAgree _ _ _ _ _ (LUApp _ _ f _) (SAppCloseCo _) = case f of {}

-- | Preserve the ordinary lambda derivation and its usage bound across a Core step.
preserveLambdaStep ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaUsage allowMany g e a d ->
    Step sig g e e' ->
    LambdaStepResult allowMany sig g e' a d
preserveLambdaStep sig g e wf typed usage step =
    case preserveLambdaStepAgree sig g e wf typed usage step of
        LambdaStepAgreeResult typed' usage' below -> LambdaStepResult typed' usage' below

-- | Preserve the ordinary lambda derivation and its usage bound through a Core trace.
preserveLambdaSteps ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaUsage allowMany g e a d ->
    StepsTo sig g e e' ->
    LambdaStepResult allowMany sig g e' a d
preserveLambdaSteps _ g e _ typed certificate StarRefl =
    case sameLenR (typedUsageLen (lambdaTypedUsage g e certificate)) of
        Is grade -> LambdaStepResult typed certificate (subCtxRefl grade)
preserveLambdaSteps sig g e wf typed certificate (StarStep step rest) =
    case preserveLambdaStep sig g e wf typed certificate step of
        LambdaStepResult typed' certificate' first -> case stepTarget sig g e step of
            Is mid -> case preserveLambdaSteps sig g mid wf typed' certificate' rest of
                LambdaStepResult typed'' certificate'' remaining ->
                    LambdaStepResult typed'' certificate'' (subCtxTrans remaining first)

-- | The usage and ordinary typing derivations agree on a batch's result type up to arrow heads.
lambdaChainTypeAgree ::
    foreach (g :: List Entry) (e :: Expr) ->
    LambdaChain g e a d ->
    HasType sig g e b ->
    LambdaTyAgree a b
lambdaChainTypeAgree g e (LambdaEntry entry) typed = lambdaTypeAgree g e entry typed
lambdaChainTypeAgree g (ELet TMultMany a _ body) (LambdaLet _ db _) (TyLet _ _ _ tb _ _) =
    lowerLambdaTyAgree (lambdaChainTypeAgree (ETerm a : g) body db tb)

-- | The typed reduct of a batch, within the original typed usage budget.
type LambdaChainResult :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaChainResult sig g e a bound where
    LambdaChainResult ::
        HasType sig g e a ->
        LambdaChain g e a d ->
        SubCtx d bound ->
        LambdaChainResult sig g e a bound

-- | Preserve the actual let typing and usage derivations across a batch step.
preserveLambdaChainStep ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaChain g e a d ->
    Step sig g e e' ->
    LambdaChainResult sig g e' a d
preserveLambdaChainStep sig g e wf typed (LambdaEntry entry) step =
    case preserveLambdaStep sig g e wf typed entry step of
        LambdaStepResult typed' entry' below -> LambdaChainResult typed' (LambdaEntry entry') below
preserveLambdaChainStep sig g (ELet TMultMany a rhs body) wf typed (LambdaLet dr db use) SLet =
    case typed of
        TyLet _ _ tr tb fresh _ ->
            let freshUsage = freshLambdaTyAgree Zero (lambdaChainTypeAgree (ETerm a : g) body db tb) fresh
             in case cutLambdaChain sig g a body rhs freshUsage tr db use dr of
                    LambdaChainCut _ reduct below ->
                        LambdaChainResult (preserveOpen sig g wf (ELet TMultMany a rhs body) typed SLet) reduct below

-- | Preserve the batch budget through the outer lets and the resulting lambda trace.
preserveLambdaChainSteps ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaChain g e a d ->
    StepsTo sig g e e' ->
    LambdaChainResult sig g e' a d
preserveLambdaChainSteps _ g e _ typed certificate StarRefl =
    case sameLenR (typedUsageLen (lambdaChainTyped g e certificate)) of
        Is grade -> LambdaChainResult typed certificate (subCtxRefl grade)
preserveLambdaChainSteps sig g e wf typed certificate (StarStep step rest) =
    case preserveLambdaChainStep sig g e wf typed certificate step of
        LambdaChainResult typed' certificate' first -> case stepTarget sig g e step of
            Is mid -> case preserveLambdaChainSteps sig g mid wf typed' certificate' rest of
                LambdaChainResult typed'' certificate'' remaining ->
                    LambdaChainResult typed'' certificate'' (subCtxTrans remaining first)
