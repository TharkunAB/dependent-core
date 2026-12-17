{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

{- | UNFINISHED. This module checks part of the @-XNonComputableTypes@
proposal. GHC does not implement the proposed flag.

Replacing a non-computable dependency under a proposition box
preserves logical execution in the adjoint calculus.

TODO

Prove that @evalPure@ on the extracted term agrees with runtime
evaluation under related environments. Include nested case expressions.
-}
module DHCore.Dep.NonComputable.BoxErasure (
    BoxRewrite (..),
    extractBoxRewrite,
    observeBoxRewrite,
) where

import Data.Kind (Type)
import Data.Logic.Adjoint.NonComputable.Dependent (
    FullMode (..),
    NCTerm (..),
    PureEnv,
    ValEmbedGe (..),
    evalPure,
    extractLogical (..),
 )
import Data.Type.Equality ((:~:) (Refl))

{- Note [The box erasure boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The adjoint fragment represents a sealed proposition by NCBoxPropL. Its
payload can mention a local binder and call NCChoice in MNonComputable.
BoxRewrite permits any well-typed replacement of this payload. It preserves
the type of the box and every retained variable. The context indices on
NCLam and NCCaseSum keep replacements in scope under their binders.

The proof uses the existing extractLogical and evalPure. It needs no choice
oracle. The result uses one common PureEnv for the two executions. The
calculus has no dependent casts or general mode-annotated context entries.
-}

-- | Replace boxed propositions in a well-typed logical term.
type BoxRewrite :: forall ctx a. NCTerm ctx MLogical a -> NCTerm ctx MLogical a -> Type
data BoxRewrite t u where
    KeepTerm :: BoxRewrite t t
    RewriteBox :: BoxRewrite (NCBoxPropL p) (NCBoxPropL q)
    RewriteIf ::
        BoxRewrite c c' ->
        BoxRewrite x x' ->
        BoxRewrite y y' ->
        BoxRewrite (NCIf c x y) (NCIf c' x' y')
    RewriteSucc :: BoxRewrite x y -> BoxRewrite (NCSucc x) (NCSucc y)
    RewritePair ::
        BoxRewrite x x' ->
        BoxRewrite y y' ->
        BoxRewrite (NCPair x y) (NCPair x' y')
    RewriteFst :: BoxRewrite x y -> BoxRewrite (NCFst x) (NCFst y)
    RewriteSnd :: BoxRewrite x y -> BoxRewrite (NCSnd x) (NCSnd y)
    RewriteInL :: BoxRewrite x y -> BoxRewrite (NCInL x) (NCInL y)
    RewriteInR :: BoxRewrite x y -> BoxRewrite (NCInR x) (NCInR y)
    RewriteCaseSum ::
        BoxRewrite s s' ->
        BoxRewrite l l' ->
        BoxRewrite r r' ->
        BoxRewrite (NCCaseSum s l r) (NCCaseSum s' l' r')
    RewriteAbsurd :: BoxRewrite x y -> BoxRewrite (NCAbsurd x) (NCAbsurd y)
    RewriteLam :: BoxRewrite x y -> BoxRewrite (NCLam x) (NCLam y)
    RewriteApp ::
        BoxRewrite f f' ->
        BoxRewrite x x' ->
        BoxRewrite (NCApp VERefl f x) (NCApp VERefl f' x')
    RewriteEmbed :: BoxRewrite x y -> BoxRewrite (NCEmbed VERefl x) (NCEmbed VERefl y)
    RewriteEqSym :: BoxRewrite x y -> BoxRewrite (NCBoolEqSym x) (NCBoolEqSym y)
    RewriteEqTrans ::
        BoxRewrite x x' ->
        BoxRewrite y y' ->
        BoxRewrite (NCBoolEqTrans x y) (NCBoolEqTrans x' y')

-- | Replacing propositions inside boxes leaves the extracted term identical.
extractBoxRewrite ::
    BoxRewrite t u ->
    extractLogical t :~: extractLogical u
extractBoxRewrite KeepTerm = Refl
extractBoxRewrite RewriteBox = Refl
extractBoxRewrite (RewriteIf dc dx dy) =
    case extractBoxRewrite dc of
        Refl -> case extractBoxRewrite dx of
            Refl -> case extractBoxRewrite dy of
                Refl -> Refl
extractBoxRewrite (RewriteSucc dx) = case extractBoxRewrite dx of Refl -> Refl
extractBoxRewrite (RewritePair dx dy) =
    case extractBoxRewrite dx of
        Refl -> case extractBoxRewrite dy of
            Refl -> Refl
extractBoxRewrite (RewriteFst dp) = case extractBoxRewrite dp of Refl -> Refl
extractBoxRewrite (RewriteSnd dp) = case extractBoxRewrite dp of Refl -> Refl
extractBoxRewrite (RewriteInL dx) = case extractBoxRewrite dx of Refl -> Refl
extractBoxRewrite (RewriteInR dy) = case extractBoxRewrite dy of Refl -> Refl
extractBoxRewrite (RewriteCaseSum ds dl dr) =
    case extractBoxRewrite ds of
        Refl -> case extractBoxRewrite dl of
            Refl -> case extractBoxRewrite dr of
                Refl -> Refl
extractBoxRewrite (RewriteAbsurd dx) = case extractBoxRewrite dx of Refl -> Refl
extractBoxRewrite (RewriteLam dx) = case extractBoxRewrite dx of Refl -> Refl
extractBoxRewrite (RewriteApp df dx) =
    case extractBoxRewrite df of
        Refl -> case extractBoxRewrite dx of
            Refl -> Refl
extractBoxRewrite (RewriteEmbed dx) = case extractBoxRewrite dx of Refl -> Refl
extractBoxRewrite (RewriteEqSym dx) = case extractBoxRewrite dx of Refl -> Refl
extractBoxRewrite (RewriteEqTrans dx dy) =
    case extractBoxRewrite dx of
        Refl -> case extractBoxRewrite dy of
            Refl -> Refl

-- | Both logical executions give the same result in every common environment.
observeBoxRewrite ::
    forall {ctx} {a} {t :: NCTerm ctx MLogical a} {u :: NCTerm ctx MLogical a}.
    foreach (env :: PureEnv ctx) ->
    BoxRewrite t u ->
    evalPure env (extractLogical t) :~: evalPure env (extractLogical u)
observeBoxRewrite _ d = case extractBoxRewrite d of Refl -> Refl
