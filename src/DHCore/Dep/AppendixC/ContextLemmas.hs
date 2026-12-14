{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Context-level Appendix C lemmas for the second kernel:

  * Lemma C.4 ('SubCtx', 'subCtxRel'): multi-entry context subsequence
    preservation under @Rel@;
  * Lemma C.5 ('relIdem'): idempotence of @Rel(G)@;
  * Lemma C.6 part 6 ('rxWfCtx'): 'WfCtx' under arbitrary partial 'Relax';
  * Lemma C.9 ('wfCtxTail', 'wfCtxSuffix', 'wfCtxLookupWf'): context
    regularity extractors over 'WfCtx';
  * Lemma C.10 part 6 ('wfCtxWk'): 'WfCtx' weakening under arbitrary 'Insert';
  * Lemmas C.35 and C.36 part 6 ('wfCtxSubst'): 'WfCtx' substitution under
    arbitrary 'SubstAt' (covering both type and coercion hits).

See Note [Context regularity and judgment leaves].
-}
module DHCore.Dep.AppendixC.ContextLemmas (
    SubCtx (..),
    subCtxSingle (..),
    subCtxTrans (..),
    subCtxRel (..),
    relIdem (..),
    rxWfKind (..),
    rxRuntime (..),
    rxWfEntry (..),
    rxWfCtx (..),
    dropCtx (..),
    wfCtxTail (..),
    wfCtxSuffix (..),
    wfCtxLookupWf (..),
    wfEntryWk (..),
    wfCtxWk (..),
    wfEntrySubst (..),
    wfCtxSubst (..),
) where

import DHCore.Dep.Context (Insert (..), Is2 (..), Relax (..), insertRel, relaxAll, relaxRel)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..), indexRuntime, lookupEntryWf)
import DHCore.Dep.Rel (rxKind)
import DHCore.Dep.Subst (SubstAt, SubstAtM (..), hitKE, hitOf, kindSubst, runtimeSubst, wfKindSubst)
import DHCore.Dep.Syntax (Expr, RArg, Ty (..), cohEvidence (..))
import DHCore.Dep.Typing (Entry (..), LookupEntry, RuntimeType (..), Sig, WfKind (..), isSizeOrdPredShift, isSizeOrdPredSubst, relCtx (..), relEntry (..), shiftEntry (..), substEntry (..))
import DHCore.Dep.Weaken (kindWk, runtimeWk, wfKindWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Context regularity and judgment leaves]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Pico (Eisenberg's thesis, Appendix C, Lemma C.9), typing, kinding, and
coercion leaf rules carry context well-formedness, so any derivation yields a
well-formed context. In this kernel, judgment leaves omit 'WfCtx' and 'WfSig'
by design so that structural weakening, substitution, and strengthening stay
unconditional and fast. Context regularity therefore acts directly on 'WfCtx':
'wfCtxTail' and 'wfCtxSuffix' extract every well-formed suffix, and
'wfCtxLookupWf' extracts entry well-formedness at every lookup index.
-}

{- | Multi-entry context subsequence relation @SubCtx g g'@ (Lemma C.4):
an order-preserving sequence of zero or more binder insertions from @g@ to
@g'@, with de Bruijn shifts tracked at every insertion step.
-}
type SubCtx :: List Entry -> List Entry -> Type
data SubCtx g g' where
    SubRefl :: SubCtx g g
    SubStep ::
        foreach (c :: Nat) (en :: Entry) (gm :: List Entry) ->
        Insert c en g gm ->
        SubCtx gm g' ->
        SubCtx g g'

-- | Embed one binder insertion into 'SubCtx'.
subCtxSingle ::
    foreach (c :: Nat) (en :: Entry) (g' :: List Entry) ->
    Insert c en g g' ->
    SubCtx g g'
subCtxSingle c en g' ins = SubStep c en g' ins SubRefl

-- | Transitivity of 'SubCtx'.
subCtxTrans :: SubCtx g1 g2 -> SubCtx g2 g3 -> SubCtx g1 g3
subCtxTrans SubRefl s2 = s2
subCtxTrans (SubStep c en gm ins rest) s2 = SubStep c en gm ins (subCtxTrans rest s2)

{- | Lemma C.4 (@Subsequence/Rel@): every multi-entry context subsequence
@SubCtx g g'@ lifts to @SubCtx (relCtx g) (relCtx g')@.
-}
subCtxRel :: foreach (g :: List Entry) -> SubCtx g g' -> SubCtx (relCtx g) (relCtx g')
subCtxRel _ SubRefl = SubRefl
subCtxRel g (SubStep c en gm ins rest) =
    SubStep c (relEntry en) (relCtx gm) (insertRel g ins) (subCtxRel gm rest)

-- | Lemma C.5 (@Rel@ is idempotent): @Rel(Rel(G)) = Rel(G)@.
relIdem :: foreach (g :: List Entry) -> relCtx (relCtx g) :~: relCtx g
relIdem g = case relaxRel (relaxAll g) of
    Refl -> Refl

-- | Kind well-formedness is preserved under partial context relaxation.
rxWfKind :: Relax g g' -> WfKind sig g k -> WfKind sig g' k
rxWfKind _ WfKType = WfKType
rxWfKind _ WfKPrimIndex = WfKPrimIndex
rxWfKind r (WfKTy ka) = WfKTy (rxKind r ka)
rxWfKind r (WfKFun km wk1 wk2 trk) = WfKFun (rxKind r km) (rxWfKind r wk1) (rxWfKind (RSame r) wk2) trk
rxWfKind r (WfKCoFun k1 k2 wk2 trk) = WfKCoFun (rxKind r k1) (rxKind r k2) (rxWfKind (RSame r) wk2) trk

-- | Runtime sorts are preserved under partial context relaxation.
rxRuntime :: Relax g g' -> RuntimeType sig g t -> RuntimeType sig g' t
rxRuntime r (LiftedResult ka) = LiftedResult (rxKind r ka)
rxRuntime _ PrimitiveResult = PrimitiveResult
rxRuntime r (SoloResult ka) = SoloResult (rxKind r ka)

-- | An entry well-formedness proof transfers across partial context relaxation.
rxWfEntry :: Relax g g' -> WfEntry sig g en -> WfEntry sig g' en
rxWfEntry r (TypeEntry wk) = TypeEntry (rxWfKind r wk)
rxWfEntry r (TermEntry ka) = TermEntry (rxRuntime r ka)
rxWfEntry r (RetEntry ka) = RetEntry (rxRuntime r ka)
rxWfEntry r (RelevantEntry ka) = RelevantEntry (rxRuntime r ka)
rxWfEntry r (NomEntry ka kb) = NomEntry (rxKind r ka) (rxKind r kb)
rxWfEntry r (RepEntry ka kb) = RepEntry (rxKind r ka) (rxKind r kb)
rxWfEntry _ (RepPrimEntry eq) = RepPrimEntry eq
rxWfEntry r (SizeOrdEntry ord kp) = SizeOrdEntry ord (rxKind r kp)
rxWfEntry r (SizeSubEntry ka kb) = SizeSubEntry (rxKind r ka) (rxKind r kb)

-- | Lemma C.6 part 6: 'WfCtx' is preserved under arbitrary partial 'Relax'.
rxWfCtx :: Relax g g' -> WfCtx sig g -> WfCtx sig g'
rxWfCtx RNil EmptyCtx = EmptyCtx
rxWfCtx (RSame r) (ExtendCtx we wg) = ExtendCtx (rxWfEntry r we) (rxWfCtx r wg)
rxWfCtx (RRel r) (ExtendCtx (TypeEntry wk) wg) = ExtendCtx (RelevantEntry (rxRuntime r (indexRuntime wk))) (rxWfCtx r wg)

{- | Drop the @c@ most recent entries of a context, exposing the prefix
context at insertion position @c@.
-}
dropCtx :: Nat -> List Entry -> List Entry
dropCtx Zero g = g
dropCtx (Succ _) [] = []
dropCtx (Succ c) (_ : g) = dropCtx c g

-- | Drop the most recent binder from a well-formed context (Lemma C.9).
wfCtxTail :: WfCtx sig (en : g) -> WfCtx sig g
wfCtxTail (ExtendCtx _ wg) = wg

-- | Every suffix @dropCtx c g@ of a well-formed context is well formed (Lemma C.9).
wfCtxSuffix :: foreach (c :: Nat) (g :: List Entry) -> WfCtx sig g -> WfCtx sig (dropCtx c g)
wfCtxSuffix Zero _ wg = wg
wfCtxSuffix (Succ _) [] EmptyCtx = EmptyCtx
wfCtxSuffix (Succ c) (_ : g) (ExtendCtx _ wg) = wfCtxSuffix c g wg

{- | Recover entry well-formedness at any lookup index in a well-formed
context (Lemma C.9). See Note [Context regularity and judgment leaves].
-}
wfCtxLookupWf ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x en ->
    WfEntry sig g en
wfCtxLookupWf = lookupEntryWf

-- | Entry well-formedness weakens past an arbitrary inserted entry.
wfEntryWk ::
    forall h g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (en :: Entry) ->
    Insert c h g g' ->
    WfEntry sig g en ->
    WfEntry sig g' (shiftEntry c en)
wfEntryWk sig c g (EType k) ins (TypeEntry wk) = TypeEntry (wfKindWk sig c g k ins wk)
wfEntryWk sig c g (ETerm a) ins (TermEntry ka) = TermEntry (runtimeWk sig c g a ins ka)
wfEntryWk sig c g (ERet a) ins (RetEntry ka) = RetEntry (runtimeWk sig c g a ins ka)
wfEntryWk sig c g (ETypeR a) ins (RelevantEntry ka) = RelevantEntry (runtimeWk sig c g a ins ka)
wfEntryWk sig c g (ECoer a b) ins (NomEntry ka kb) = NomEntry (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
wfEntryWk sig c g (ECoerR a b) ins (RepEntry ka kb) = RepEntry (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
wfEntryWk _ _ _ (ECoerR (TPrim _) (TPrim _)) _ (RepPrimEntry eq) = RepPrimEntry eq
wfEntryWk sig c g (ESizeOrd p) ins (SizeOrdEntry ord kp) =
    SizeOrdEntry (isSizeOrdPredShift @c ord) (kindWk sig c g p ins kp)
wfEntryWk sig c g (ESizeSub a b) ins (SizeSubEntry ka kb) =
    SizeSubEntry (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)

-- | Lemma C.10 part 6: 'WfCtx' weakens under an arbitrary 'Insert'.
wfCtxWk ::
    forall h g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) ->
    Insert c h g g' ->
    WfEntry sig (dropCtx c g) h ->
    WfCtx sig g ->
    WfCtx sig g'
wfCtxWk _ Zero _ InsZ wh wg = ExtendCtx wh wg
wfCtxWk sig (Succ c) (b : g) (InsS ins) wh (ExtendCtx wb wg) =
    ExtendCtx (wfEntryWk sig c g b ins wb) (wfCtxWk sig c g ins wh wg)

-- | Entry well-formedness is preserved under an arbitrary coherent substitution.
wfEntrySubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (en :: Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    WfEntry sig g en ->
    WfEntry sig g' (substEntry c (cohEvidence k0 e0) en)
wfEntrySubst sig c g g' k0 e0 (EType k) sub (TypeEntry wk) = TypeEntry (wfKindSubst sig c g g' k0 e0 k sub wk)
wfEntrySubst sig c g g' k0 e0 (ETerm a) sub (TermEntry ka) = TermEntry (runtimeSubst sig c g g' k0 e0 a sub ka)
wfEntrySubst sig c g g' k0 e0 (ERet a) sub (RetEntry ka) = RetEntry (runtimeSubst sig c g g' k0 e0 a sub ka)
wfEntrySubst sig c g g' k0 e0 (ETypeR a) sub (RelevantEntry ka) = RelevantEntry (runtimeSubst sig c g g' k0 e0 a sub ka)
wfEntrySubst sig c g g' k0 e0 (ECoer a b) sub (NomEntry ka kb) =
    NomEntry (kindSubst sig c g g' k0 e0 a sub ka) (kindSubst sig c g g' k0 e0 b sub kb)
wfEntrySubst sig c g g' k0 e0 (ECoerR a b) sub (RepEntry ka kb) =
    RepEntry (kindSubst sig c g g' k0 e0 a sub ka) (kindSubst sig c g g' k0 e0 b sub kb)
wfEntrySubst _ _ _ _ _ _ (ECoerR (TPrim _) (TPrim _)) _ (RepPrimEntry eq) = RepPrimEntry eq
wfEntrySubst sig c g g' k0 e0 (ESizeOrd p) sub (SizeOrdEntry ord kp) =
    SizeOrdEntry (isSizeOrdPredSubst @c @(cohEvidence k0 e0) ord) (kindSubst sig c g g' k0 e0 p sub kp)
wfEntrySubst sig c g g' k0 e0 (ESizeSub a b) sub (SizeSubEntry ka kb) =
    SizeSubEntry (kindSubst sig c g g' k0 e0 a sub ka) (kindSubst sig c g g' k0 e0 b sub kb)

{- | Lemmas C.35 part 6 and C.36 part 6: 'WfCtx' is preserved under an
arbitrary coherent substitution 'SubstAt' (covering type, term, retained,
relevant type, nominal coercion, and representational coercion hits).
-}
wfCtxSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    SubstAt sig c g g' k0 e0 h ->
    WfCtx sig g ->
    WfCtx sig g'
wfCtxSubst _ Zero (_ : _) _ _ _ (SZ _ _) (ExtendCtx _ wg) = wg
wfCtxSubst sig (Succ c) (b : g) (_ : g') _ _ (SS _ _ sub) (ExtendCtx wb wg) =
    case hitKE (hitOf sub) of
        Is2 k1 e1 -> ExtendCtx (wfEntrySubst sig c g g' k1 e1 b sub wb) (wfCtxSubst sig c g g' k1 e1 sub wg)
