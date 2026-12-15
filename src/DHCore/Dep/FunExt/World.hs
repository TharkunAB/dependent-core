{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Coercion-only context thinnings, weakening, and strengthening for semantic
worlds of function extensionality.

See Note [Coercion-only thinnings and world invariance].
-}
module DHCore.Dep.FunExt.World (
    -- * Coercion-only context properties
    coerCtxRel,

    -- * Thinning descriptors and shifted syntax
    Thin,
    appendThin (..),
    liftThin (..),
    liftThinN (..),
    shiftVarThin (..),
    shiftKindThin (..),
    shiftTyThin (..),
    shiftTysThin (..),
    shiftEThin (..),
    shiftEsThin (..),
    shiftCoThin (..),
    shiftRCoThin (..),
    shiftRArgThin (..),
    shiftEntryThin (..),
    shiftUThin (..),
    shiftCloseItemThin (..),
    shiftCloseSubThin (..),

    -- * Thinning commutation laws
    liftThinNZero,
    liftThinNSucc,
    liftThinNAppend,
    shiftKindThinAppend,
    shiftTyThinAppend,
    shiftEThinAppend,
    shiftCoThinAppend,
    shiftRCoThinAppend,
    shiftRArgThinAppend,
    shiftEntryThinAppend,
    shiftTyThinLiftZero,
    shiftEThinLiftZero,
    shiftCoThinLiftZero,
    shiftTyThinInstTm,
    shiftTyThinInstCo,
    shiftTyThinConApp,
    shiftKindThinIdx,
    eraseShiftTyThin,
    eraseShiftEThin,
    eraseShiftTyThinClosed,
    eraseShiftEThinClosed,
    joinNomShiftThin,

    -- * Coercion-only context weakenings
    CoerWk (..),
    thinOfWk,
    coerWkTarget,
    coerWkComp,
    coerWkLift,
    coerWkTop,
    CoerWkFromEmpty (..),
    coerWkFromEmpty,

    -- * Judgment weakening and strengthening across CoerWk
    coerWkWfKind,
    coerWkKind,
    coerWkRuntime,
    coerWkTy,
    coerWkCo,
    coerWkRCo,
    coerWkLookup,
    coerWkWfEntry,
    isSizeTy (..),
    isSizeTyShift,
    isSizeTyShiftThin,
    CloseHit (..),
    closeHitToHitM,
    toIrrelCloseHit,
    coerWkCloseHit,
    shiftEntryRetThin,
    shiftEntryCoerThin,
    StrengthenedKindThin (..),
    coerWkStrengthenKind,
    coerWkStrengthenIdxKind,
    coerWkStrengthenType,

    -- * Thinning-based closing substitutions
    appendCtx (..),
    appendCtxAssoc,
    lenAppendOne,
    actKindThin (..),
    actTyThin (..),
    actTysThin (..),
    actEThin (..),
    actEsThin (..),
    actCoThin (..),
    actRCoThin (..),
    actEntryThin (..),
    actUThin (..),
    actLocThin (..),
    actLocShift1 (..),
    actLocAppendOne,
    lenActLocShift1,
    actTyThinApp,
    actTyThinArr,
    actTyThinPi,
    actTyThinCoArr,
    actTyThinCon,
    actTyThinMatch,
    actTyThinMult,
    actEntryThinRet,
    actEntryThinCoer,
    actKindThinIdx,
    actTyThinWk,
    actKindThinWk,
    actEThinWk,
    actCoThinWk,
    actRCoThinWk,
    actEntryThinWk,
    eraseActTyThin,
    eraseActEThin,
    joinNomActUThin,
    joinNomShiftCloseSub,
    CloseSub (..),
    toIrrelCloseSub,
    closeSubThin,
    closeSubWk,
    closeSubKindLoc,
    closeSubKind,
    closeSubTy,
    closeSubCo,
    closeSubRCo,
    closeSubKindAt1,
    closeSubTarget,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AppendixC.Strengthen (StrengthenKind (..), kindStrengthenShift)
import DHCore.Dep.Context (Insert (..), Is (..), kindOfD, lookupWk)
import DHCore.Dep.Erase (eraseE (..), eraseShiftE, eraseShiftTy, eraseSubstE, eraseSubstTy, eraseTy (..), shiftUN (..))
import DHCore.Dep.FunExt.ClosedErase (
    CloseItem (..),
    ClosedU,
    CoerCtx (..),
    closeItemRepl (..),
    eraseCloseSub (..),
    joinNomShiftUN,
    shiftUClosed,
 )
import DHCore.Dep.FunExt.IdxEq (IdxKindF, idxKindShift, idxKindSubst)
import DHCore.Dep.Lemmas (
    shiftInstCo,
    shiftInstE,
    shiftInstK,
    shiftInstRCo,
    shiftInstTy,
    shiftShiftCo,
    shiftShiftE,
    shiftShiftRepl,
    shiftShiftTy,
    substShiftK,
 )
import DHCore.Dep.LocalContext (WfEntry (..))
import DHCore.Dep.Par (JoinNom, joinNomShift, joinNomSubst2)
import DHCore.Dep.Params (shiftReplNCoh)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.StepLemmas (shiftApplyTyArgs)
import DHCore.Dep.Subst (
    HitM (..),
    SubstAtM (..),
    coSubst,
    kindSubst,
    rcoSubst,
    tySubst,
    under,
 )
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KType,
    Kind (..),
    RArg (..),
    RCo,
    Repl (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    addNat (..),
    coerRepl (..),
    cohEvidence (..),
    instCo (..),
    instTm (..),
    reflect (..),
    shiftCo (..),
    shiftE (..),
    shiftEN (..),
    shiftEvidenceN (..),
    shiftKind (..),
    shiftRArg (..),
    shiftRCo (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    shiftTys (..),
    substCo (..),
    substE (..),
    substKind (..),
    substRCo (..),
    substTy (..),
    tConApp (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (
    CoHas,
    Entry (..),
    EvalMode (..),
    HasKind,
    HasTypeM,
    LookupEntry,
    RCoHas,
    RuntimeType,
    WfKind,
    isSizeOrdPredShift,
    lenCtx (..),
    relCtx (..),
    shiftEntry (..),
    substEntry (..),
 )
import DHCore.Dep.Untyped (U, shiftU (..), substU (..))
import DHCore.Dep.Weaken (coWk, kindWk, rcoWk, runtimeWk, someRuntimeWk, tyWk, wfKindWk)
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Coercion-only thinnings and world invariance]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A coercion-only weakening 'CoerWk th w w'' is a sequence of single-entry
'Insert c (ECoer t1 t2)' steps recorded by the cutoff list @th :: Thin@.

This representation gives three properties directly:

  1. Judgment weakening ('coerWkKind', 'coerWkTy', 'coerWkCo', 'coerWkRCo')
     and strengthening ('coerWkStrengthenKind') iterate the single-step lemmas
     of "DHCore.Dep.Weaken" and "DHCore.Dep.AppendixC.Strengthen".
  2. Lifting a thinning under any outer binder ('coerWkLift') maps each cutoff
     @c@ to @Succ c@ via 'InsS' with no equality transport.
  3. On any well-kinded type or well-typed term in a coercion-only context,
     the erasure is 'ClosedU', so 'eraseShiftTyThinClosed' proves that
     thinning does not change the erasure.

This module sits strictly below "DHCore.Dep.FunExt.TyEq" so that semantic type
equality can quantify over arbitrary coercion-only extensions at @TPi ModeP@
without creating a negative cycle with world validity.
-}

--------------------------------------------------------------------------------
-- Part 1: Coercion-only context properties
--------------------------------------------------------------------------------

-- | A coercion-only context is invariant under 'relCtx'.
coerCtxRel :: CoerCtx w -> relCtx w :~: w
coerCtxRel CoerCtxNil = Refl
coerCtxRel (CoerCtxCons cc) = case coerCtxRel cc of Refl -> Refl

--------------------------------------------------------------------------------
-- Part 2: Thinning descriptors and shifted syntax
--------------------------------------------------------------------------------

-- | Sequence of de Bruijn cutoffs at which nominal coercion entries are inserted.
type Thin = List Nat

-- | Concatenate two thinning sequences (left applied first, then right).
appendThin :: Thin -> Thin -> Thin
appendThin [] th2 = th2
appendThin (c : cs) th2 = c : appendThin cs th2

-- | Lift a thinning sequence under one outer binder.
liftThin :: Thin -> Thin
liftThin [] = []
liftThin (c : cs) = Succ c : liftThin cs

-- | Apply a thinning sequence to a de Bruijn variable index.
shiftVarThin :: Thin -> Nat -> Nat
shiftVarThin [] x = x
shiftVarThin (c : cs) x = shiftVarThin cs (shiftVar c x)

-- | Apply a thinning sequence to a kind.
shiftKindThin :: Thin -> Kind -> Kind
shiftKindThin [] k = k
shiftKindThin (c : cs) k = shiftKindThin cs (shiftKind c k)

-- | Apply a thinning sequence to a type.
shiftTyThin :: Thin -> Ty -> Ty
shiftTyThin [] t = t
shiftTyThin (c : cs) t = shiftTyThin cs (shiftTy c t)

-- | Apply a thinning sequence to a list of types.
shiftTysThin :: Thin -> List Ty -> List Ty
shiftTysThin _ [] = []
shiftTysThin th (t : ts) = shiftTyThin th t : shiftTysThin th ts

-- | Apply a thinning sequence to an expression.
shiftEThin :: Thin -> Expr -> Expr
shiftEThin [] e = e
shiftEThin (c : cs) e = shiftEThin cs (shiftE c e)

-- | Apply a thinning sequence to a nominal coercion.
shiftCoThin :: Thin -> Co -> Co
shiftCoThin [] co = co
shiftCoThin (c : cs) co = shiftCoThin cs (shiftCo c co)

-- | Apply a thinning sequence to a representational coercion.
shiftRCoThin :: Thin -> RCo -> RCo
shiftRCoThin [] r = r
shiftRCoThin (c : cs) r = shiftRCoThin cs (shiftRCo c r)

-- | Apply a thinning sequence to a context entry.
shiftEntryThin :: Thin -> Entry -> Entry
shiftEntryThin [] en = en
shiftEntryThin (c : cs) en = shiftEntryThin cs (shiftEntry c en)

-- | Apply a thinning sequence to an erased term.
shiftUThin :: Thin -> U -> U
shiftUThin [] u = u
shiftUThin (c : cs) u = shiftUThin cs (shiftU c u)

--------------------------------------------------------------------------------
-- Part 3: Thinning commutation laws
--------------------------------------------------------------------------------

-- | Composition of 'shiftKindThin'.
shiftKindThinAppend :: foreach (th1 :: Thin) (th2 :: Thin) (k :: Kind) -> shiftKindThin (appendThin th1 th2) k :~: shiftKindThin th2 (shiftKindThin th1 k)
shiftKindThinAppend [] _ _ = Refl
shiftKindThinAppend (c : cs) th2 k = shiftKindThinAppend cs th2 (shiftKind c k)

-- | Composition of 'shiftTyThin'.
shiftTyThinAppend :: foreach (th1 :: Thin) (th2 :: Thin) (t :: Ty) -> shiftTyThin (appendThin th1 th2) t :~: shiftTyThin th2 (shiftTyThin th1 t)
shiftTyThinAppend [] _ _ = Refl
shiftTyThinAppend (c : cs) th2 t = shiftTyThinAppend cs th2 (shiftTy c t)

-- | Composition of 'shiftEThin'.
shiftEThinAppend :: foreach (th1 :: Thin) (th2 :: Thin) (e :: Expr) -> shiftEThin (appendThin th1 th2) e :~: shiftEThin th2 (shiftEThin th1 e)
shiftEThinAppend [] _ _ = Refl
shiftEThinAppend (c : cs) th2 e = shiftEThinAppend cs th2 (shiftE c e)

-- | Composition of 'shiftCoThin'.
shiftCoThinAppend :: foreach (th1 :: Thin) (th2 :: Thin) (co :: Co) -> shiftCoThin (appendThin th1 th2) co :~: shiftCoThin th2 (shiftCoThin th1 co)
shiftCoThinAppend [] _ _ = Refl
shiftCoThinAppend (c : cs) th2 co = shiftCoThinAppend cs th2 (shiftCo c co)

-- | Composition of 'shiftRCoThin'.
shiftRCoThinAppend :: foreach (th1 :: Thin) (th2 :: Thin) (r :: RCo) -> shiftRCoThin (appendThin th1 th2) r :~: shiftRCoThin th2 (shiftRCoThin th1 r)
shiftRCoThinAppend [] _ _ = Refl
shiftRCoThinAppend (c : cs) th2 r = shiftRCoThinAppend cs th2 (shiftRCo c r)

-- | Composition of 'shiftEntryThin'.
shiftEntryThinAppend :: foreach (th1 :: Thin) (th2 :: Thin) (en :: Entry) -> shiftEntryThin (appendThin th1 th2) en :~: shiftEntryThin th2 (shiftEntryThin th1 en)
shiftEntryThinAppend [] _ _ = Refl
shiftEntryThinAppend (c : cs) th2 en = shiftEntryThinAppend cs th2 (shiftEntry c en)

-- | Lifted thinning commutes with @shiftTy Zero@.
shiftTyThinLiftZero :: foreach (th :: Thin) (t :: Ty) -> shiftTyThin (liftThin th) (shiftTy Zero t) :~: shiftTy Zero (shiftTyThin th t)
shiftTyThinLiftZero [] _ = Refl
shiftTyThinLiftZero (c : cs) t = case shiftShiftTy (LEZero :: LE Zero c) t of
    Refl -> shiftTyThinLiftZero cs (shiftTy c t)

-- | Lifted thinning commutes with @shiftE Zero@.
shiftEThinLiftZero :: foreach (th :: Thin) (e :: Expr) -> shiftEThin (liftThin th) (shiftE Zero e) :~: shiftE Zero (shiftEThin th e)
shiftEThinLiftZero [] _ = Refl
shiftEThinLiftZero (c : cs) e = case shiftShiftE (LEZero :: LE Zero c) e of
    Refl -> shiftEThinLiftZero cs (shiftE c e)

-- | Lifted thinning commutes with @shiftCo Zero@.
shiftCoThinLiftZero :: foreach (th :: Thin) (co :: Co) -> shiftCoThin (liftThin th) (shiftCo Zero co) :~: shiftCo Zero (shiftCoThin th co)
shiftCoThinLiftZero [] _ = Refl
shiftCoThinLiftZero (c : cs) co = case shiftShiftCo (LEZero :: LE Zero c) co of
    Refl -> shiftCoThinLiftZero cs (shiftCo c co)

-- | Thinning commutes with retained term instantiation 'instTm'.
shiftTyThinInstTm ::
    foreach (th :: Thin) (b :: Ty) (e :: Expr) ->
    shiftTyThin th (instTm b e) :~: instTm (shiftTyThin (liftThin th) b) (shiftEThin th e)
shiftTyThinInstTm [] _ _ = Refl
shiftTyThinInstTm (c : cs) b e =
    case shiftInstTy Zero c LEZero (Repl (reflect e) (RANom (CoRefl TMatchability)) e) b of
        Refl -> case shiftReflect c e of
            Refl -> shiftTyThinInstTm cs (shiftTy (Succ c) b) (shiftE c e)

-- | Thinning commutes with nominal coercion instantiation 'instCo'.
shiftTyThinInstCo ::
    foreach (th :: Thin) (b :: Ty) (co :: Co) ->
    shiftTyThin th (instCo b co) :~: instCo (shiftTyThin (liftThin th) b) (shiftCoThin th co)
shiftTyThinInstCo [] _ _ = Refl
shiftTyThinInstCo (c : cs) b co =
    case shiftInstTy Zero c LEZero (Repl TMatchability (RANom co) (ETy TMatchability)) b of
        Refl -> shiftTyThinInstCo cs (shiftTy (Succ c) b) (shiftCo c co)

-- | Empty thinning leaves a type list unchanged.
shiftTysThinNil :: foreach (ts :: List Ty) -> shiftTysThin [] ts :~: ts
shiftTysThinNil [] = Refl
shiftTysThinNil (_ : ts) = case shiftTysThinNil ts of Refl -> Refl

-- | Distributivity of 'shiftTysThin' over a cons thinning.
shiftTysThinCons :: foreach (c :: Nat) (cs :: Thin) (ts :: List Ty) -> shiftTysThin cs (shiftTys c ts) :~: shiftTysThin (c : cs) ts
shiftTysThinCons _ _ [] = Refl
shiftTysThinCons c cs (_ : ts) = case shiftTysThinCons c cs ts of Refl -> Refl

-- | Thinning distributes through 'tConApp'.
shiftTyThinConApp :: foreach (th :: Thin) (d :: Nat) (ts :: List Ty) -> shiftTyThin th (tConApp d ts) :~: tConApp d (shiftTysThin th ts)
shiftTyThinConApp [] _ ts = case shiftTysThinNil ts of Refl -> Refl
shiftTyThinConApp (c : cs) d ts =
    case shiftApplyTyArgs c (TCon d) ts of
        Refl -> case shiftTyThinConApp cs d (shiftTys c ts) of
            Refl -> case shiftTysThinCons c cs ts of Refl -> Refl

-- | Thinning leaves every closed fragment-F index kind unchanged.
shiftKindThinIdx :: foreach (th :: Thin) -> IdxKindF sig k -> shiftKindThin th k :~: k
shiftKindThinIdx [] _ = Refl
shiftKindThinIdx (c : cs) ik = case idxKindShift c ik of
    Refl -> shiftKindThinIdx cs ik

-- | Erasure commutes with 'shiftTyThin'.
eraseShiftTyThin :: foreach (th :: Thin) (t :: Ty) -> eraseTy (shiftTyThin th t) :~: shiftUThin th (eraseTy t)
eraseShiftTyThin [] _ = Refl
eraseShiftTyThin (c : cs) t = case eraseShiftTyThin cs (shiftTy c t) of
    Refl -> case eraseShiftTy c t of Refl -> Refl

-- | Erasure commutes with 'shiftEThin'.
eraseShiftEThin :: foreach (th :: Thin) (e :: Expr) -> eraseE (shiftEThin th e) :~: shiftUThin th (eraseE e)
eraseShiftEThin [] _ = Refl
eraseShiftEThin (c : cs) e = case eraseShiftEThin cs (shiftE c e) of
    Refl -> case eraseShiftE c e of Refl -> Refl

-- | 'shiftUThin' is the identity on closed erased terms.
shiftUThinClosed :: foreach (th :: Thin) (u :: U) -> ClosedU u -> shiftUThin th u :~: u
shiftUThinClosed [] _ _ = Refl
shiftUThinClosed (c : cs) u cu = case shiftUClosed c u cu of
    Refl -> shiftUThinClosed cs u cu

-- | Thinning a type with a closed erasure leaves the erasure unchanged.
eraseShiftTyThinClosed :: foreach (th :: Thin) (t :: Ty) -> ClosedU (eraseTy t) -> eraseTy (shiftTyThin th t) :~: eraseTy t
eraseShiftTyThinClosed th t cu = case eraseShiftTyThin th t of
    Refl -> shiftUThinClosed th (eraseTy t) cu

-- | Thinning an expression with a closed erasure leaves the erasure unchanged.
eraseShiftEThinClosed :: foreach (th :: Thin) (e :: Expr) -> ClosedU (eraseE e) -> eraseE (shiftEThin th e) :~: eraseE e
eraseShiftEThinClosed th e cu = case eraseShiftEThin th e of
    Refl -> shiftUThinClosed th (eraseE e) cu

-- | Lift nominal joinability along a thinning sequence.
joinNomShiftThin :: foreach (th :: Thin) (a :: U) (b :: U) -> JoinNom sig a b -> JoinNom sig (shiftUThin th a) (shiftUThin th b)
joinNomShiftThin [] _ _ jab = jab
joinNomShiftThin (c : cs) a b jab = joinNomShiftThin cs (shiftU c a) (shiftU c b) (joinNomShift c a b jab)

--------------------------------------------------------------------------------
-- Part 4: Coercion-only context weakenings
--------------------------------------------------------------------------------

-- | Weakening between contexts by inserting nominal coercion assumptions only.
type CoerWk :: Thin -> List Entry -> List Entry -> Type
data CoerWk th w w' where
    CWId :: CoerWk [] w w
    CWStep ::
        forall w w' cs.
        foreach (c :: Nat) (t1 :: Ty) (t2 :: Ty) (wm :: List Entry) ->
        Insert c (ECoer t1 t2) w wm ->
        CoerWk cs wm w' ->
        CoerWk (c : cs) w w'

-- | Inserting a coercion entry into a coercion-only context preserves 'CoerCtx'.
insertCoerCtx :: CoerCtx w -> Insert c (ECoer t1 t2) w wm -> CoerCtx wm
insertCoerCtx cc InsZ = CoerCtxCons cc
insertCoerCtx (CoerCtxCons cc) (InsS ins) = CoerCtxCons (insertCoerCtx cc ins)

-- | A coercion-only weakening preserves 'CoerCtx'.
coerWkTarget :: CoerCtx w -> CoerWk th w w' -> CoerCtx w'
coerWkTarget cc CWId = cc
coerWkTarget cc (CWStep _ _ _ _ ins rest) = coerWkTarget (insertCoerCtx cc ins) rest

-- | Compose two coercion-only weakenings.
coerWkComp :: CoerWk th1 w1 w2 -> CoerWk th2 w2 w3 -> CoerWk (appendThin th1 th2) w1 w3
coerWkComp CWId wk2 = wk2
coerWkComp (CWStep c t1 t2 wm ins rest) wk2 = CWStep c t1 t2 wm ins (coerWkComp rest wk2)

-- | Lift a coercion-only weakening under an outer context entry.
coerWkLift :: foreach (b :: Entry) -> CoerWk th w w' -> CoerWk (liftThin th) (b : w) (shiftEntryThin th b : w')
coerWkLift _ CWId = CWId
coerWkLift b (CWStep c t1 t2 wm ins rest) = CWStep (Succ c) t1 t2 (shiftEntry c b : wm) (InsS ins) (coerWkLift (shiftEntry c b) rest)

-- | Insert a single coercion entry at index zero.
coerWkTop :: foreach (t1 :: Ty) (t2 :: Ty) (w :: List Entry) -> CoerWk [Zero] w (ECoer t1 t2 : w)
coerWkTop t1 t2 w = CWStep Zero t1 t2 (ECoer t1 t2 : w) InsZ CWId

-- | Existential thinning embedding the empty context into any coercion-only context.
type CoerWkFromEmpty :: List Entry -> Type
data CoerWkFromEmpty w where
    CoerWkFromEmpty :: forall w. foreach (th :: Thin) -> CoerWk th [] w -> CoerWkFromEmpty w

-- | Every coercion-only context is a coercion-only weakening of the empty context.
coerWkFromEmpty :: foreach (w :: List Entry) -> CoerCtx w -> CoerWkFromEmpty w
coerWkFromEmpty [] CoerCtxNil = CoerWkFromEmpty [] CWId
coerWkFromEmpty (ECoer t1 t2 : w) (CoerCtxCons cc) =
    case coerWkFromEmpty w cc of
        CoerWkFromEmpty th wk -> CoerWkFromEmpty (appendThin th [Zero]) (coerWkComp wk (coerWkTop t1 t2 w))

--------------------------------------------------------------------------------
-- Part 5: Judgment weakening and strengthening across CoerWk
--------------------------------------------------------------------------------

-- | Weaken a 'WfKind' derivation across a coercion-only weakening.
coerWkWfKind ::
    foreach (sig :: Sig) (w :: List Entry) (k :: Kind) ->
    CoerWk th w w' ->
    WfKind sig w k ->
    WfKind sig w' (shiftKindThin th k)
coerWkWfKind _ _ _ CWId wk = wk
coerWkWfKind sig w k (CWStep c _ _ wm ins rest) wk =
    coerWkWfKind sig wm (shiftKind c k) rest (wfKindWk sig c w k ins wk)

-- | Weaken a 'HasKind' derivation across a coercion-only weakening.
coerWkKind ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) ->
    CoerWk th w w' ->
    HasKind sig w t k ->
    HasKind sig w' (shiftTyThin th t) (shiftKindThin th k)
coerWkKind _ _ _ CWId hk = hk
coerWkKind sig w t (CWStep c _ _ wm ins rest) hk =
    coerWkKind sig wm (shiftTy c t) rest (kindWk sig c w t ins hk)

-- | Weaken a 'RuntimeType' derivation across a coercion-only weakening.
coerWkRuntime ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) ->
    CoerWk th w w' ->
    RuntimeType sig w h t ->
    RuntimeType sig w' (shiftTyThin th h) (shiftTyThin th t)
coerWkRuntime _ _ _ CWId rt = rt
coerWkRuntime sig w t (CWStep c _ _ wm ins rest) rt =
    coerWkRuntime sig wm (shiftTy c t) rest (runtimeWk sig c w t ins rt)

-- | Weaken a 'HasTypeM' derivation across a coercion-only weakening.
coerWkTy ::
    foreach (sig :: Sig) (w :: List Entry) (e :: Expr) ->
    CoerWk th w w' ->
    HasTypeM m sig w e a ->
    HasTypeM m sig w' (shiftEThin th e) (shiftTyThin th a)
coerWkTy _ _ _ CWId de = de
coerWkTy sig w e (CWStep c _ _ wm ins rest) de =
    coerWkTy sig wm (shiftE c e) rest (tyWk sig c w e ins de)

-- | Weaken a 'CoHas' derivation across a coercion-only weakening.
coerWkCo ::
    foreach (sig :: Sig) (w :: List Entry) (co :: Co) ->
    CoerWk th w w' ->
    CoHas sig w co t1 t2 ->
    CoHas sig w' (shiftCoThin th co) (shiftTyThin th t1) (shiftTyThin th t2)
coerWkCo _ _ _ CWId dc = dc
coerWkCo sig w co (CWStep c _ _ wm ins rest) dc =
    coerWkCo sig wm (shiftCo c co) rest (coWk sig c w co ins dc)

-- | Weaken an 'RCoHas' derivation across a coercion-only weakening.
coerWkRCo ::
    foreach (sig :: Sig) (w :: List Entry) (rco :: RCo) ->
    CoerWk th w w' ->
    RCoHas sig w rco t1 t2 ->
    RCoHas sig w' (shiftRCoThin th rco) (shiftTyThin th t1) (shiftTyThin th t2)
coerWkRCo _ _ _ CWId dr = dr
coerWkRCo sig w rco (CWStep c _ _ wm ins rest) dr =
    coerWkRCo sig wm (shiftRCo c rco) rest (rcoWk sig c w rco ins dr)

-- | Weaken a 'LookupEntry' across a coercion-only weakening.
coerWkLookup ::
    foreach (w :: List Entry) ->
    CoerWk th w w' ->
    LookupEntry w x en ->
    LookupEntry w' (shiftVarThin th x) (shiftEntryThin th en)
coerWkLookup _ CWId l = l
coerWkLookup w (CWStep _ _ _ wm ins rest) l = coerWkLookup wm rest (lookupWk w ins l)

-- | Weaken one 'WfEntry' across a single insertion step.
wfEntryWkOne ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (en :: Entry) ->
    Insert c en0 g g' ->
    WfEntry sig g en ->
    WfEntry sig g' (shiftEntry c en)
wfEntryWkOne sig c g (EType k) ins (TypeEntry wk) = TypeEntry (wfKindWk sig c g k ins wk)
wfEntryWkOne sig c g (ETerm a) ins (TermEntry rt) = TermEntry (someRuntimeWk sig c g a ins rt)
wfEntryWkOne sig c g (ERet a) ins (RetEntry rt) = RetEntry (someRuntimeWk sig c g a ins rt)
wfEntryWkOne sig c g (ETypeR a) ins (RelevantEntry rt) = RelevantEntry (someRuntimeWk sig c g a ins rt)
wfEntryWkOne sig c g (ECoer a b) ins (NomEntry ka kb) = NomEntry (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
wfEntryWkOne sig c g (ECoerR a b) ins (RepEntry ra rb) = RepEntry (runtimeWk sig c g a ins ra) (runtimeWk sig c g b ins rb)
wfEntryWkOne sig c g (ESizeOrd p) ins (SizeOrdEntry isp kp) = SizeOrdEntry (isSizeOrdPredShift @c isp) (kindWk sig c g p ins kp)
wfEntryWkOne sig c g (ESizeSub a b) ins (SizeSubEntry ka kb) = SizeSubEntry (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)

-- | Weaken a 'WfEntry' across a coercion-only weakening.
coerWkWfEntry ::
    foreach (sig :: Sig) (w :: List Entry) (en :: Entry) ->
    CoerWk th w w' ->
    WfEntry sig w en ->
    WfEntry sig w' (shiftEntryThin th en)
coerWkWfEntry _ _ _ CWId we = we
coerWkWfEntry sig w en (CWStep c _ _ wm ins rest) we =
    coerWkWfEntry sig wm (shiftEntry c en) rest (wfEntryWkOne sig c w en ins we)

-- | Result of strengthening a 'HasKind' derivation back along a 'CoerWk'.
type StrengthenedKindThin :: Sig -> Thin -> List Entry -> Ty -> Kind -> Type
data StrengthenedKindThin sig th w t k' where
    StrengthenedKindThin ::
        Is k0 ->
        k' :~: shiftKindThin th k0 ->
        HasKind sig w t k0 ->
        StrengthenedKindThin sig th w t k'

-- | Strengthen a 'HasKind' derivation back across a coercion-only weakening.
coerWkStrengthenKind ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) ->
    CoerWk th w w' ->
    HasKind sig w' (shiftTyThin th t) k' ->
    StrengthenedKindThin sig th w t k'
coerWkStrengthenKind sig w t CWId hk = case kindOfD sig w t hk of
    Is k -> StrengthenedKindThin (Is k) Refl hk
coerWkStrengthenKind sig w t (CWStep c _ _ wm ins rest) hk =
    case coerWkStrengthenKind sig wm (shiftTy c t) rest hk of
        StrengthenedKindThin (Is _) Refl hkMid ->
            case kindStrengthenShift sig c w t ins hkMid of
                StrengthenKind (Is k0) Refl hk0 ->
                    StrengthenedKindThin (Is k0) Refl hk0

-- | Strengthen a closed fragment-F index kinding back across a coercion-only weakening.
coerWkStrengthenIdxKind ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) ->
    CoerWk th w w' ->
    IdxKindF sig k ->
    HasKind sig w' (shiftTyThin th t) k ->
    HasKind sig w t k
coerWkStrengthenIdxKind sig w t wk ik hk =
    case coerWkStrengthenKind sig w t wk hk of
        StrengthenedKindThin (Is k0) eqk hk0 ->
            case closedShiftKindThinInv wk k0 ik eqk of
                Refl -> hk0

-- | If @shiftKind c k0 :~: k@ where @k@ is a closed index kind, then @k0 :~: k@.
closedShiftKindInv ::
    foreach (c :: Nat) (k0 :: Kind) ->
    IdxKindF sig k ->
    k :~: shiftKind c k0 ->
    k0 :~: k
closedShiftKindInv c k0 ik Refl =
    let dummy = coerRepl (CoRefl unitBody)
     in case substShiftK c dummy k0 of
            Refl -> idxKindSubst c dummy ik

-- | If @shiftKindThin th k0 :~: k@ where @k@ is a closed index kind, then @k0 :~: k@.
closedShiftKindThinInv ::
    CoerWk th w w' ->
    foreach (k0 :: Kind) ->
    IdxKindF sig k ->
    k :~: shiftKindThin th k0 ->
    k0 :~: k
closedShiftKindThinInv CWId _ _ Refl = Refl
closedShiftKindThinInv (CWStep c _ _ _ _ rest) k0 ik eq =
    case closedShiftKindThinInv rest (shiftKind c k0) ik eq of
        Refl -> closedShiftKindInv c k0 ik Refl

-- | Strengthen a @KType@ kinding back across a coercion-only weakening.
coerWkStrengthenType ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) ->
    CoerWk th w w' ->
    HasKind sig w' (shiftTyThin th t) KType ->
    HasKind sig w t KType
coerWkStrengthenType sig w t wk hk =
    case coerWkStrengthenKind sig w t wk hk of
        StrengthenedKindThin (Is k0) eqk hk0 ->
            case shiftKindThinToType wk k0 eqk of
                Refl -> hk0

-- | Only 'KType' shifts to 'KType'.
shiftKindToType :: foreach (c :: Nat) (k0 :: Kind) -> KType :~: shiftKind c k0 -> k0 :~: KType
shiftKindToType c k0 Refl = case substShiftK c (coerRepl (CoRefl unitBody)) k0 of
    Refl -> Refl

-- | Only 'KType' thins to 'KType'.
shiftKindThinToType :: CoerWk th w w' -> foreach (k0 :: Kind) -> KType :~: shiftKindThin th k0 -> k0 :~: KType
shiftKindThinToType CWId _ Refl = Refl
shiftKindThinToType (CWStep c _ _ _ _ rest) k0 eq =
    case shiftKindThinToType rest (shiftKind c k0) eq of
        Refl -> shiftKindToType c k0 Refl

--------------------------------------------------------------------------------
-- Part 6: Thinning-based closing substitutions
--------------------------------------------------------------------------------

-- | Lift a thinning by @c@ outer binders.
liftThinN :: Nat -> Thin -> Thin
liftThinN _ [] = []
liftThinN c (c0 : cs) = addNat c c0 : liftThinN c cs

-- | Lifting by zero is the identity on a thinning.
liftThinNZero :: foreach (th :: Thin) -> liftThinN Zero th :~: th
liftThinNZero [] = Refl
liftThinNZero (_ : cs) = case liftThinNZero cs of Refl -> Refl

-- | Lifting by @Succ c@ equals 'liftThin' after 'liftThinN c'.
liftThinNSucc :: foreach (c :: Nat) (th :: Thin) -> liftThinN (Succ c) th :~: liftThin (liftThinN c th)
liftThinNSucc _ [] = Refl
liftThinNSucc c (_ : cs) = case liftThinNSucc c cs of Refl -> Refl

-- | 'liftThinN' distributes over 'appendThin'.
liftThinNAppend :: foreach (c :: Nat) (th1 :: Thin) (th2 :: Thin) -> liftThinN c (appendThin th1 th2) :~: appendThin (liftThinN c th1) (liftThinN c th2)
liftThinNAppend _ [] _ = Refl
liftThinNAppend c (_ : cs) th2 = case liftThinNAppend c cs th2 of Refl -> Refl

-- | Thin a list of expressions.
shiftEsThin :: Thin -> List Expr -> List Expr
shiftEsThin _ [] = []
shiftEsThin th (e : es) = shiftEThin th e : shiftEsThin th es

-- | Thin an 'RArg'.
shiftRArgThin :: Thin -> RArg -> RArg
shiftRArgThin [] r = r
shiftRArgThin (c : cs) r = shiftRArgThin cs (shiftRArg c r)

-- | Composition law for 'shiftRArgThin'.
shiftRArgThinAppend ::
    foreach (th1 :: Thin) (th2 :: Thin) (r :: RArg) ->
    shiftRArgThin th2 (shiftRArgThin th1 r) :~: shiftRArgThin (appendThin th1 th2) r
shiftRArgThinAppend [] _ _ = Refl
shiftRArgThinAppend (c : cs) th2 r = shiftRArgThinAppend cs th2 (shiftRArg c r)

-- | Thin a single 'CloseItem'.
shiftCloseItemThin :: Thin -> CloseItem -> CloseItem
shiftCloseItemThin th (MkCloseItem k0 e0) = MkCloseItem (shiftRArgThin th k0) (shiftEThin th e0)

-- | Thin every item of a closing substitution.
shiftCloseSubThin :: Thin -> List CloseItem -> List CloseItem
shiftCloseSubThin _ [] = []
shiftCloseSubThin th (item : rest) = shiftCloseItemThin th item : shiftCloseSubThin th rest

-- | Helper: @c <= addNat c c0@.
leAddR :: foreach (c :: Nat) (c0 :: Nat) -> LE c (addNat c c0)
leAddR Zero _ = LEZero
leAddR (Succ c) c0 = LESucc (leAddR c c0)

-- | Helper: shifting 'unitBody' at any cutoff is the identity.
shiftUnitBody :: foreach (c :: Nat) -> shiftTy c unitBody :~: unitBody
shiftUnitBody _ = Refl

-- | Helper: thinning @RANom (CoRefl unitBody)@ is the identity.
shiftRArgUnitThin :: foreach (th :: Thin) -> shiftRArgThin th (RANom (CoRefl unitBody)) :~: RANom (CoRefl unitBody)
shiftRArgUnitThin [] = Refl
shiftRArgUnitThin (c : cs) = case shiftUnitBody c of Refl -> shiftRArgUnitThin cs

-- | Helper: thinning @ETy unitBody@ is the identity.
shiftETyUnitThin :: foreach (th :: Thin) -> shiftEThin th (ETy unitBody) :~: ETy unitBody
shiftETyUnitThin [] = Refl
shiftETyUnitThin (c : cs) = case shiftUnitBody c of Refl -> shiftETyUnitThin cs

-- | Predicate detecting the two size sorts @TSize@ and @TExtSize@ (outside fragment F).
isSizeTy :: Ty -> Bool
isSizeTy TSize = True
isSizeTy TExtSize = True
isSizeTy (TTm _) = False
isSizeTy (TPro _ _ _ _) = False
isSizeTy (TVar _) = False
isSizeTy TMultOne = False
isSizeTy TMultMany = False
isSizeTy (TMultMul _ _) = False
isSizeTy TMatchability = False
isSizeTy TMultiplicity = False
isSizeTy (TCon _) = False
isSizeTy (TApp _ _) = False
isSizeTy (TArr _ _ _ _ _ _ _) = False
isSizeTy (TPi _ _ _ _ _) = False
isSizeTy (TCoArr _ _ _ _ _) = False
isSizeTy (TSolo _) = False
isSizeTy (TPrim _) = False
isSizeTy (TAll _ _ _ _) = False
isSizeTy (TExists _ _ _) = False
isSizeTy (TCoArrR _ _ _) = False
isSizeTy (TCApp _ _) = False
isSizeTy (TCast _ _) = False
isSizeTy (THidden _) = False
isSizeTy (TFam _ _) = False
isSizeTy TSize0 = False
isSizeTy (TSizeUp _) = False
isSizeTy (TSizeMax _ _) = False
isSizeTy (TSizeFin _) = False
isSizeTy TSizeInfty = False
isSizeTy (TSizeLt _ _ _) = False
isSizeTy (TSizeLe _ _ _) = False
isSizeTy (TSizeSub _ _) = False
isSizeTy (TDelayed _ _ _ _) = False
isSizeTy (TSizeArr _ _) = False
isSizeTy TSort = False
isSizeTy (TTypeHead _ _) = False
isSizeTy TLevity = True
isSizeTy (TLevVal _) = False
isSizeTy TRuntimeRep = True
isSizeTy (TRepBoxed _) = False
isSizeTy (TRepScalar _) = False
isSizeTy (TRepTuple _) = False
isSizeTy (TRepSum _) = False
isSizeTy (TStatePrim _) = False
isSizeTy (TUnboxedTuple _ _) = False
isSizeTy (TUnboxedSum _ _) = False

-- | Shifting preserves 'isSizeTy'.
isSizeTyShift :: foreach (c :: Nat) (a :: Ty) -> isSizeTy (shiftTy c a) :~: isSizeTy a
isSizeTyShift _ TSize = Refl
isSizeTyShift _ TExtSize = Refl
isSizeTyShift _ (TTm _) = Refl
isSizeTyShift _ (TPro _ _ _ _) = Refl
isSizeTyShift _ (TVar _) = Refl
isSizeTyShift _ TMultOne = Refl
isSizeTyShift _ TMultMany = Refl
isSizeTyShift _ (TMultMul _ _) = Refl
isSizeTyShift _ TMatchability = Refl
isSizeTyShift _ TMultiplicity = Refl
isSizeTyShift _ (TCon _) = Refl
isSizeTyShift _ (TApp _ _) = Refl
isSizeTyShift _ (TArr _ _ _ _ _ _ _) = Refl
isSizeTyShift _ (TPi _ _ _ _ _) = Refl
isSizeTyShift _ (TCoArr _ _ _ _ _) = Refl
isSizeTyShift _ (TSolo _) = Refl
isSizeTyShift _ (TPrim _) = Refl
isSizeTyShift _ (TAll _ _ _ _) = Refl
isSizeTyShift _ (TExists _ _ _) = Refl
isSizeTyShift _ (TCoArrR _ _ _) = Refl
isSizeTyShift _ (TCApp _ _) = Refl
isSizeTyShift _ (TCast _ _) = Refl
isSizeTyShift _ (THidden _) = Refl
isSizeTyShift _ (TFam _ _) = Refl
isSizeTyShift _ TSize0 = Refl
isSizeTyShift _ (TSizeUp _) = Refl
isSizeTyShift _ (TSizeMax _ _) = Refl
isSizeTyShift _ (TSizeFin _) = Refl
isSizeTyShift _ TSizeInfty = Refl
isSizeTyShift _ (TSizeLt _ _ _) = Refl
isSizeTyShift _ (TSizeLe _ _ _) = Refl
isSizeTyShift _ (TSizeSub _ _) = Refl
isSizeTyShift _ (TDelayed _ _ _ _) = Refl
isSizeTyShift _ (TSizeArr _ _) = Refl
isSizeTyShift _ TSort = Refl
isSizeTyShift _ (TTypeHead _ _) = Refl
isSizeTyShift _ TLevity = Refl
isSizeTyShift _ (TLevVal _) = Refl
isSizeTyShift _ TRuntimeRep = Refl
isSizeTyShift _ (TRepBoxed _) = Refl
isSizeTyShift _ (TRepScalar _) = Refl
isSizeTyShift _ (TRepTuple _) = Refl
isSizeTyShift _ (TRepSum _) = Refl
isSizeTyShift _ (TStatePrim _) = Refl
isSizeTyShift _ (TUnboxedTuple _ _) = Refl
isSizeTyShift _ (TUnboxedSum _ _) = Refl

-- | Thinning preserves 'isSizeTy'.
isSizeTyShiftThin :: foreach (th :: Thin) (a :: Ty) -> isSizeTy (shiftTyThin th a) :~: isSizeTy a
isSizeTyShiftThin [] _ = Refl
isSizeTyShiftThin (c : cs) a = case isSizeTyShiftThin cs (shiftTy c a) of
    Refl -> isSizeTyShift c a

-- | Fragment-F closing hit restricted to non-size term, retained, and nominal coercion entries.
type CloseHit :: EvalMode -> Sig -> List Entry -> RArg -> Expr -> Entry -> Type
data CloseHit m sig w k0 e0 en where
    CHTerm :: Is e -> isSizeTy a :~: False -> HasTypeM m sig w e a -> CloseHit m sig w (RANom (CoRefl unitBody)) e (ETerm a)
    CHRet :: Is e -> isSizeTy a :~: False -> HasTypeM m sig w e a -> CloseHit m sig w (RANom (CoRefl unitBody)) e (ERet a)
    CHCoer :: Is co -> CoHas sig w co t1 t2 -> CloseHit m sig w (RANom co) (ETy unitBody) (ECoer t1 t2)

-- | Embed a 'CloseHit' into the kernel 'HitM' judgment.
closeHitToHitM :: CloseHit m sig w k0 e0 en -> HitM m sig w k0 e0 en
closeHitToHitM (CHTerm ie _ de) = HitTerm ie de
closeHitToHitM (CHRet ie _ de) = HitRet ie de
closeHitToHitM (CHCoer ic dc) = HitCoer ic dc

-- | Lift a 'CloseHit' from 'Runtime' to 'Irrel'.
toIrrelCloseHit :: CloseHit Runtime sig w k0 e0 en -> CloseHit Irrel sig w k0 e0 en
toIrrelCloseHit (CHTerm ie ns de) = CHTerm ie ns (toIrrel de)
toIrrelCloseHit (CHRet ie ns de) = CHRet ie ns (toIrrel de)
toIrrelCloseHit (CHCoer ic dc) = CHCoer ic dc

-- | Weaken a 'CloseHit' across a coercion-only weakening.
coerWkCloseHit ::
    foreach (sig :: Sig) (w :: List Entry) (k0 :: RArg) (e0 :: Expr) (en :: Entry) (th :: Thin) ->
    CoerWk th w w' ->
    CloseHit m sig w k0 e0 en ->
    CloseHit m sig w' (shiftRArgThin th k0) (shiftEThin th e0) (shiftEntryThin th en)
coerWkCloseHit sig w _ e (ETerm a) th wk (CHTerm (Is _) ns de) =
    case shiftRArgUnitThin th of
        Refl -> case shiftEntryTermThin th a of
            Refl -> case isSizeTyShiftThin th a of
                Refl -> CHTerm (Is (shiftEThin th e)) ns (coerWkTy sig w e wk de)
coerWkCloseHit sig w _ e (ERet a) th wk (CHRet (Is _) ns de) =
    case shiftRArgUnitThin th of
        Refl -> case shiftEntryRetThin th a of
            Refl -> case isSizeTyShiftThin th a of
                Refl -> CHRet (Is (shiftEThin th e)) ns (coerWkTy sig w e wk de)
coerWkCloseHit sig w (RANom co) _ (ECoer a b) th wk (CHCoer (Is _) dc) =
    case shiftETyUnitThin th of
        Refl -> case shiftRArgNomThin th co of
            Refl -> case shiftEntryCoerThin th a b of
                Refl -> CHCoer (Is (shiftCoThin th co)) (coerWkCo sig w co wk dc)

-- | Recover the thinning list from a 'CoerWk'.
thinOfWk :: CoerWk th w w' -> Is th
thinOfWk CWId = Is []
thinOfWk (CWStep c _ _ _ _ rest) = case thinOfWk rest of Is cs -> Is (c : cs)

-- | Helper: thinning distributes into 'ETerm'.
shiftEntryTermThin :: foreach (th :: Thin) (a :: Ty) -> shiftEntryThin th (ETerm a) :~: ETerm (shiftTyThin th a)
shiftEntryTermThin [] _ = Refl
shiftEntryTermThin (c : cs) a = shiftEntryTermThin cs (shiftTy c a)

-- | Helper: thinning distributes into 'ERet'.
shiftEntryRetThin :: foreach (th :: Thin) (a :: Ty) -> shiftEntryThin th (ERet a) :~: ERet (shiftTyThin th a)
shiftEntryRetThin [] _ = Refl
shiftEntryRetThin (c : cs) a = shiftEntryRetThin cs (shiftTy c a)

-- | Helper: thinning distributes into 'ECoer'.
shiftEntryCoerThin :: foreach (th :: Thin) (a :: Ty) (b :: Ty) -> shiftEntryThin th (ECoer a b) :~: ECoer (shiftTyThin th a) (shiftTyThin th b)
shiftEntryCoerThin [] _ _ = Refl
shiftEntryCoerThin (c : cs) a b = shiftEntryCoerThin cs (shiftTy c a) (shiftTy c b)

-- | Helper: thinning distributes into 'RANom'.
shiftRArgNomThin :: foreach (th :: Thin) (co :: Co) -> shiftRArgThin th (RANom co) :~: RANom (shiftCoThin th co)
shiftRArgNomThin [] _ = Refl
shiftRArgNomThin (c : cs) co = shiftRArgNomThin cs (shiftCo c co)

-- | Concatenate an innermost-first prefix context onto a base context.
appendCtx :: List Entry -> List Entry -> List Entry
appendCtx [] g = g
appendCtx (en : loc) g = en : appendCtx loc g

-- | Associativity of 'appendCtx'.
appendCtxAssoc ::
    foreach (xs :: List Entry) (ys :: List Entry) (zs :: List Entry) ->
    appendCtx (appendCtx xs ys) zs :~: appendCtx xs (appendCtx ys zs)
appendCtxAssoc [] _ _ = Refl
appendCtxAssoc (_ : xs) ys zs = case appendCtxAssoc xs ys zs of Refl -> Refl

-- | Length of @appendCtx loc [en]@ is @Succ (lenCtx loc)@.
lenAppendOne :: foreach (loc :: List Entry) (en :: Entry) -> lenCtx (appendCtx loc [en]) :~: Succ (lenCtx loc)
lenAppendOne [] _ = Refl
lenAppendOne (_ : loc) en = case lenAppendOne loc en of Refl -> Refl

-- | Apply a thinning-based closing substitution to a kind under @c@ binders.
actKindThin :: Thin -> Nat -> List CloseItem -> Kind -> Kind
actKindThin th c [] k = shiftKindThin (liftThinN c th) k
actKindThin th c (item : rest) k = substKind c (shiftReplN c (closeItemRepl item)) (actKindThin th (Succ c) rest k)

-- | Apply a thinning-based closing substitution to a type under @c@ binders.
actTyThin :: Thin -> Nat -> List CloseItem -> Ty -> Ty
actTyThin th c [] t = shiftTyThin (liftThinN c th) t
actTyThin th c (item : rest) t = substTy c (shiftReplN c (closeItemRepl item)) (actTyThin th (Succ c) rest t)

-- | Apply a thinning-based closing substitution to a type list under @c@ binders.
actTysThin :: Thin -> Nat -> List CloseItem -> List Ty -> List Ty
actTysThin _ _ _ [] = []
actTysThin th c sl (t : ts) = actTyThin th c sl t : actTysThin th c sl ts

-- | Apply a thinning-based closing substitution to an expression under @c@ binders.
actEThin :: Thin -> Nat -> List CloseItem -> Expr -> Expr
actEThin th c [] e = shiftEThin (liftThinN c th) e
actEThin th c (item : rest) e = substE c (shiftReplN c (closeItemRepl item)) (actEThin th (Succ c) rest e)

-- | Apply a thinning-based closing substitution to an expression list under @c@ binders.
actEsThin :: Thin -> Nat -> List CloseItem -> List Expr -> List Expr
actEsThin _ _ _ [] = []
actEsThin th c sl (e : es) = actEThin th c sl e : actEsThin th c sl es

-- | Apply a thinning-based closing substitution to a nominal coercion under @c@ binders.
actCoThin :: Thin -> Nat -> List CloseItem -> Co -> Co
actCoThin th c [] co = shiftCoThin (liftThinN c th) co
actCoThin th c (item : rest) co = substCo c (shiftReplN c (closeItemRepl item)) (actCoThin th (Succ c) rest co)

-- | Apply a thinning-based closing substitution to a representational coercion under @c@ binders.
actRCoThin :: Thin -> Nat -> List CloseItem -> RCo -> RCo
actRCoThin th c [] r = shiftRCoThin (liftThinN c th) r
actRCoThin th c (item : rest) r = substRCo c (shiftReplN c (closeItemRepl item)) (actRCoThin th (Succ c) rest r)

-- | Apply a thinning-based closing substitution to a context entry under @c@ binders.
actEntryThin :: Thin -> Nat -> List CloseItem -> Entry -> Entry
actEntryThin th c [] en = shiftEntryThin (liftThinN c th) en
actEntryThin th c (item : rest) en = substEntry c (shiftReplN c (closeItemRepl item)) (actEntryThin th (Succ c) rest en)

-- | Apply a thinning-based erased closing substitution under @c@ binders.
actUThin :: Thin -> Nat -> List U -> U -> U
actUThin th c [] u = shiftUThin (liftThinN c th) u
actUThin th c (s : rest) u = substU c (shiftUN Zero c s) (actUThin th (Succ c) rest u)

-- | Apply a thinning-based closing substitution to an innermost-first local prefix.
actLocThin :: Thin -> List CloseItem -> List Entry -> List Entry
actLocThin _ _ [] = []
actLocThin th sl (en : loc) = actEntryThin th (lenCtx loc) sl en : actLocThin th sl loc

-- | 'actLocThin' preserves context length.
lenActLocThin :: foreach (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) -> lenCtx (actLocThin th sl loc) :~: lenCtx loc
lenActLocThin _ _ [] = Refl
lenActLocThin th sl (_ : loc) = case lenActLocThin th sl loc of Refl -> Refl

-- | Substitute one replacement into an innermost-first prefix immediately below it.
substLocBelow :: List Entry -> Repl -> List Entry
substLocBelow [] _ = []
substLocBelow (en : loc) s = substEntry (lenCtx loc) (shiftReplN (lenCtx loc) s) en : substLocBelow loc s

-- | 'actLocThin' splits at a trailing entry @appendCtx loc [en]@.
actLocAppendOne ::
    foreach (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) (en :: Entry) ->
    actLocThin th sl (appendCtx loc [en]) :~: appendCtx (actLocShift1 th sl loc) [actEntryThin th Zero sl en]
actLocAppendOne _ _ [] _ = Refl
actLocAppendOne th sl (b : loc) en =
    case lenAppendOne loc en of
        Refl -> case actLocAppendOne th sl loc en of Refl -> Refl

-- | Local prefix shifted one binder deeper under @sl@.
actLocShift1 :: Thin -> List CloseItem -> List Entry -> List Entry
actLocShift1 _ _ [] = []
actLocShift1 th sl (en : loc) = actEntryThin th (Succ (lenCtx loc)) sl en : actLocShift1 th sl loc

-- | 'actLocShift1' preserves context length.
lenActLocShift1 :: foreach (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) -> lenCtx (actLocShift1 th sl loc) :~: lenCtx loc
lenActLocShift1 _ _ [] = Refl
lenActLocShift1 th sl (_ : loc) = case lenActLocShift1 th sl loc of Refl -> Refl

-- | Substituting @item@ below @actLocShift1 th rest loc@ produces @actLocThin th (item : rest) loc@.
substLocActShift1 ::
    foreach (th :: Thin) (item :: CloseItem) (rest :: List CloseItem) (loc :: List Entry) ->
    substLocBelow (actLocShift1 th rest loc) (closeItemRepl item) :~: actLocThin th (item : rest) loc
substLocActShift1 _ _ _ [] = Refl
substLocActShift1 th item rest (_ : loc) =
    case lenActLocShift1 th rest loc of
        Refl -> case substLocActShift1 th item rest loc of Refl -> Refl

-- | Distribution laws for 'actTyThin' over fragment-F type formers.
actTyThinMatch :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TMatchability :~: TMatchability
actTyThinMatch th c [] = shiftMatchHelper (liftThinN c th)
  where
    shiftMatchHelper :: foreach (th0 :: Thin) -> shiftTyThin th0 TMatchability :~: TMatchability
    shiftMatchHelper [] = Refl
    shiftMatchHelper (_ : cs) = shiftMatchHelper cs
actTyThinMatch th c (_ : rest) = case actTyThinMatch th (Succ c) rest of Refl -> Refl

-- | Distribution of 'actTyThin' over 'TMultiplicity'.
actTyThinMult :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> actTyThin th c sl TMultiplicity :~: TMultiplicity
actTyThinMult th c [] = shiftMultHelper (liftThinN c th)
  where
    shiftMultHelper :: foreach (th0 :: Thin) -> shiftTyThin th0 TMultiplicity :~: TMultiplicity
    shiftMultHelper [] = Refl
    shiftMultHelper (_ : cs) = shiftMultHelper cs
actTyThinMult th c (_ : rest) = case actTyThinMult th (Succ c) rest of Refl -> Refl

-- | Distribution of 'actTyThin' over 'TCon'.
actTyThinCon :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (d :: Nat) -> actTyThin th c sl (TCon d) :~: TCon d
actTyThinCon th c [] d = shiftConHelper (liftThinN c th) d
  where
    shiftConHelper :: foreach (th0 :: Thin) (d0 :: Nat) -> shiftTyThin th0 (TCon d0) :~: TCon d0
    shiftConHelper [] _ = Refl
    shiftConHelper (_ : cs) d0 = shiftConHelper cs d0
actTyThinCon th c (_ : rest) d = case actTyThinCon th (Succ c) rest d of Refl -> Refl

-- | Distribution of 'actTyThin' over 'TApp'.
actTyThinApp ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (f :: Ty) (a :: Ty) ->
    actTyThin th c sl (TApp f a) :~: TApp (actTyThin th c sl f) (actTyThin th c sl a)
actTyThinApp th c [] f a = shiftAppHelper (liftThinN c th) f a
  where
    shiftAppHelper :: foreach (th0 :: Thin) (f0 :: Ty) (a0 :: Ty) -> shiftTyThin th0 (TApp f0 a0) :~: TApp (shiftTyThin th0 f0) (shiftTyThin th0 a0)
    shiftAppHelper [] _ _ = Refl
    shiftAppHelper (c0 : cs) f0 a0 = shiftAppHelper cs (shiftTy c0 f0) (shiftTy c0 a0)
actTyThinApp th c (_ : rest) f a = case actTyThinApp th (Succ c) rest f a of Refl -> Refl

-- | Distribution of 'actTyThin' over 'TArr'.
actTyThinArr ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (h1 :: Ty) (h2 :: Ty) (a :: Ty) (b :: Ty) ->
    actTyThin th c sl (TArr tm mf mp h1 h2 a b)
        :~: TArr tm (actTyThin th c sl mf) (actTyThin th c sl mp) (actTyThin th c sl h1) (actTyThin th c sl h2) (actTyThin th c sl a) (actTyThin th c sl b)
actTyThinArr th c [] tm mf mp h1 h2 a b = shiftArrHelper (liftThinN c th) tm mf mp h1 h2 a b
  where
    shiftArrHelper ::
        foreach (th0 :: Thin) (tm0 :: TermMode) (mf0 :: Ty) (mp0 :: Ty) (h10 :: Ty) (h20 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        shiftTyThin th0 (TArr tm0 mf0 mp0 h10 h20 a0 b0) :~: TArr tm0 (shiftTyThin th0 mf0) (shiftTyThin th0 mp0) (shiftTyThin th0 h10) (shiftTyThin th0 h20) (shiftTyThin th0 a0) (shiftTyThin th0 b0)
    shiftArrHelper [] _ _ _ _ _ _ _ = Refl
    shiftArrHelper (c0 : cs) tm0 mf0 mp0 h10 h20 a0 b0 = shiftArrHelper cs tm0 (shiftTy c0 mf0) (shiftTy c0 mp0) (shiftTy c0 h10) (shiftTy c0 h20) (shiftTy c0 a0) (shiftTy c0 b0)
actTyThinArr th c (_ : rest) tm mf mp h1 h2 a b = case actTyThinArr th (Succ c) rest tm mf mp h1 h2 a b of Refl -> Refl

-- | Distribution of 'actTyThin' over 'TPi'.
actTyThinPi ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    actTyThin th c sl (TPi tm vis mp a b)
        :~: TPi tm vis (actTyThin th c sl mp) (actTyThin th c sl a) (actTyThin th (Succ c) sl b)
actTyThinPi th c [] tm vis mp a b =
    case liftThinNSucc c th of
        Refl -> shiftPiHelper (liftThinN c th) tm vis mp a b
  where
    shiftPiHelper ::
        foreach (th0 :: Thin) (tm0 :: TermMode) (vis0 :: RetVis) (mp0 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        shiftTyThin th0 (TPi tm0 vis0 mp0 a0 b0) :~: TPi tm0 vis0 (shiftTyThin th0 mp0) (shiftTyThin th0 a0) (shiftTyThin (liftThin th0) b0)
    shiftPiHelper [] _ _ _ _ _ = Refl
    shiftPiHelper (c0 : cs) tm0 vis0 mp0 a0 b0 = shiftPiHelper cs tm0 vis0 (shiftTy c0 mp0) (shiftTy c0 a0) (shiftTy (Succ c0) b0)
actTyThinPi th c (item : rest) tm vis mp a b = case actTyThinPi th (Succ c) rest tm vis mp a b of
    Refl -> case shiftReplNSucc c (closeItemRepl item) of Refl -> Refl

-- | Distribution of 'actTyThin' over 'TCoArr'.
actTyThinCoArr ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (k1 :: Kind) (k2 :: Kind) (l :: Ty) (r :: Ty) (b :: Ty) ->
    actTyThin th c sl (TCoArr k1 k2 l r b)
        :~: TCoArr (actKindThin th c sl k1) (actKindThin th c sl k2) (actTyThin th c sl l) (actTyThin th c sl r) (actTyThin th (Succ c) sl b)
actTyThinCoArr th c [] k1 k2 l r b =
    case liftThinNSucc c th of
        Refl -> shiftCoArrHelper (liftThinN c th) k1 k2 l r b
  where
    shiftCoArrHelper ::
        foreach (th0 :: Thin) (k10 :: Kind) (k20 :: Kind) (l0 :: Ty) (r0 :: Ty) (b0 :: Ty) ->
        shiftTyThin th0 (TCoArr k10 k20 l0 r0 b0) :~: TCoArr (shiftKindThin th0 k10) (shiftKindThin th0 k20) (shiftTyThin th0 l0) (shiftTyThin th0 r0) (shiftTyThin (liftThin th0) b0)
    shiftCoArrHelper [] _ _ _ _ _ = Refl
    shiftCoArrHelper (c0 : cs) k10 k20 l0 r0 b0 = shiftCoArrHelper cs (shiftKind c0 k10) (shiftKind c0 k20) (shiftTy c0 l0) (shiftTy c0 r0) (shiftTy (Succ c0) b0)
actTyThinCoArr th c (item : rest) k1 k2 l r b = case actTyThinCoArr th (Succ c) rest k1 k2 l r b of
    Refl -> case shiftReplNSucc c (closeItemRepl item) of Refl -> Refl

-- | Distribution of 'actEntryThin' over 'ERet'.
actEntryThinRet ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) ->
    actEntryThin th c sl (ERet a) :~: ERet (actTyThin th c sl a)
actEntryThinRet th c [] a = shiftEntryRetThin (liftThinN c th) a
actEntryThinRet th c (_ : rest) a = case actEntryThinRet th (Succ c) rest a of Refl -> Refl

-- | Distribution of 'actEntryThin' over 'ECoer'.
actEntryThinCoer ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) (b :: Ty) ->
    actEntryThin th c sl (ECoer a b) :~: ECoer (actTyThin th c sl a) (actTyThin th c sl b)
actEntryThinCoer th c [] a b = shiftEntryCoerThin (liftThinN c th) a b
actEntryThinCoer th c (_ : rest) a b = case actEntryThinCoer th (Succ c) rest a b of Refl -> Refl

-- | Helper: @shiftRepl Zero (shiftReplN c s) :~: shiftReplN (Succ c) s@.
shiftReplNSucc :: foreach (c :: Nat) (s :: Repl) -> shiftRepl Zero (shiftReplN c s) :~: shiftReplN (Succ c) s
shiftReplNSucc _ _ = Refl

-- | Closed fragment-F index kinds are invariant under 'actKindThin'.
actKindThinIdx :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) -> IdxKindF sig k -> actKindThin th c sl k :~: k
actKindThinIdx th c [] ik = shiftKindThinIdx (liftThinN c th) ik
actKindThinIdx th c (item : rest) ik =
    case actKindThinIdx th (Succ c) rest ik of
        Refl -> idxKindSubst c (shiftReplN c (closeItemRepl item)) ik

-- | Shift a 'Repl' at @addNat c c0@ past @shiftReplN c@.
shiftReplAddN ::
    foreach (c :: Nat) (c0 :: Nat) (s :: Repl) ->
    shiftRepl (addNat c c0) (shiftReplN c s) :~: shiftReplN c (shiftRepl c0 s)
shiftReplAddN Zero _ _ = Refl
shiftReplAddN (Succ c) c0 s =
    case shiftShiftRepl @Zero @(addNat c c0) LEZero (shiftReplN c s) of
        Refl -> case shiftReplAddN c c0 s of Refl -> Refl

-- | Shifting a 'cohEvidence' equals 'cohEvidence' of shifted parts.
shiftCohRepl ::
    foreach (c0 :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    shiftRepl c0 (cohEvidence k0 e0) :~: cohEvidence (shiftRArg c0 k0) (shiftE c0 e0)
shiftCohRepl c0 _ e0 = case shiftReflect c0 e0 of Refl -> Refl

-- | One cutoff shift at @addNat c c0@ commutes with 'actTyThin'.
actTyThinShiftOne ::
    foreach (th :: Thin) (c0 :: Nat) (c :: Nat) (sl :: List CloseItem) (t :: Ty) ->
    shiftTy (addNat c c0) (actTyThin th c sl t)
        :~: actTyThin (appendThin th [c0]) c (shiftCloseSubThin [c0] sl) t
actTyThinShiftOne th c0 c [] t =
    case shiftTyThinAppend (liftThinN c th) [addNat c c0] t of
        Refl -> case liftThinNAppend c th [c0] of Refl -> Refl
actTyThinShiftOne th c0 c (MkCloseItem k0 e0 : rest) t =
    case shiftInstTy c (addNat c c0) (leAddR c c0) (shiftReplN c (cohEvidence k0 e0)) (actTyThin th (Succ c) rest t) of
        Refl -> case shiftReplAddN c c0 (cohEvidence k0 e0) of
            Refl -> case shiftCohRepl c0 k0 e0 of
                Refl -> case actTyThinShiftOne th c0 (Succ c) rest t of Refl -> Refl

-- | Thinning commutes with 'actTyThin'.
actTyThinWk ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (t :: Ty) ->
    shiftTyThin (liftThinN c th2) (actTyThin th1 c sl t)
        :~: actTyThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) t
actTyThinWk th1 [] _ sl t =
    case appendThinNil th1 of
        Refl -> case shiftCloseSubNil sl of Refl -> Refl
actTyThinWk th1 (c0 : cs) c sl t =
    case actTyThinShiftOne th1 c0 c sl t of
        Refl -> case actTyThinWk (appendThin th1 [c0]) cs c (shiftCloseSubThin [c0] sl) t of
            Refl -> case appendThinAssoc th1 [c0] cs of
                Refl -> case shiftCloseSubComp [c0] cs sl of Refl -> Refl

-- | One cutoff shift at @addNat c c0@ commutes with 'actKindThin'.
actKindThinShiftOne ::
    foreach (th :: Thin) (c0 :: Nat) (c :: Nat) (sl :: List CloseItem) (k :: Kind) ->
    shiftKind (addNat c c0) (actKindThin th c sl k)
        :~: actKindThin (appendThin th [c0]) c (shiftCloseSubThin [c0] sl) k
actKindThinShiftOne th c0 c [] k =
    case shiftKindThinAppend (liftThinN c th) [addNat c c0] k of
        Refl -> case liftThinNAppend c th [c0] of Refl -> Refl
actKindThinShiftOne th c0 c (MkCloseItem k0 e0 : rest) k =
    case shiftInstK c (addNat c c0) (leAddR c c0) (shiftReplN c (cohEvidence k0 e0)) (actKindThin th (Succ c) rest k) of
        Refl -> case shiftReplAddN c c0 (cohEvidence k0 e0) of
            Refl -> case shiftCohRepl c0 k0 e0 of
                Refl -> case actKindThinShiftOne th c0 (Succ c) rest k of Refl -> Refl

-- | Thinning commutes with 'actKindThin'.
actKindThinWk ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (k :: Kind) ->
    shiftKindThin (liftThinN c th2) (actKindThin th1 c sl k)
        :~: actKindThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) k
actKindThinWk th1 [] _ sl k =
    case appendThinNil th1 of
        Refl -> case shiftCloseSubNil sl of Refl -> Refl
actKindThinWk th1 (c0 : cs) c sl k =
    case actKindThinShiftOne th1 c0 c sl k of
        Refl -> case actKindThinWk (appendThin th1 [c0]) cs c (shiftCloseSubThin [c0] sl) k of
            Refl -> case appendThinAssoc th1 [c0] cs of
                Refl -> case shiftCloseSubComp [c0] cs sl of Refl -> Refl

-- | One cutoff shift at @addNat c c0@ commutes with 'actEThin'.
actEThinShiftOne ::
    foreach (th :: Thin) (c0 :: Nat) (c :: Nat) (sl :: List CloseItem) (e :: Expr) ->
    shiftE (addNat c c0) (actEThin th c sl e)
        :~: actEThin (appendThin th [c0]) c (shiftCloseSubThin [c0] sl) e
actEThinShiftOne th c0 c [] e =
    case shiftEThinAppend (liftThinN c th) [addNat c c0] e of
        Refl -> case liftThinNAppend c th [c0] of Refl -> Refl
actEThinShiftOne th c0 c (MkCloseItem k0 e0 : rest) e =
    case shiftInstE c (addNat c c0) (leAddR c c0) (shiftReplN c (cohEvidence k0 e0)) (actEThin th (Succ c) rest e) of
        Refl -> case shiftReplAddN c c0 (cohEvidence k0 e0) of
            Refl -> case shiftCohRepl c0 k0 e0 of
                Refl -> case actEThinShiftOne th c0 (Succ c) rest e of Refl -> Refl

-- | Thinning commutes with 'actEThin'.
actEThinWk ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (e :: Expr) ->
    shiftEThin (liftThinN c th2) (actEThin th1 c sl e)
        :~: actEThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) e
actEThinWk th1 [] _ sl e =
    case appendThinNil th1 of
        Refl -> case shiftCloseSubNil sl of Refl -> Refl
actEThinWk th1 (c0 : cs) c sl e =
    case actEThinShiftOne th1 c0 c sl e of
        Refl -> case actEThinWk (appendThin th1 [c0]) cs c (shiftCloseSubThin [c0] sl) e of
            Refl -> case appendThinAssoc th1 [c0] cs of
                Refl -> case shiftCloseSubComp [c0] cs sl of Refl -> Refl

-- | One cutoff shift at @addNat c c0@ commutes with 'actCoThin'.
actCoThinShiftOne ::
    foreach (th :: Thin) (c0 :: Nat) (c :: Nat) (sl :: List CloseItem) (co :: Co) ->
    shiftCo (addNat c c0) (actCoThin th c sl co)
        :~: actCoThin (appendThin th [c0]) c (shiftCloseSubThin [c0] sl) co
actCoThinShiftOne th c0 c [] co =
    case shiftCoThinAppend (liftThinN c th) [addNat c c0] co of
        Refl -> case liftThinNAppend c th [c0] of Refl -> Refl
actCoThinShiftOne th c0 c (MkCloseItem k0 e0 : rest) co =
    case shiftInstCo c (addNat c c0) (leAddR c c0) (shiftReplN c (cohEvidence k0 e0)) (actCoThin th (Succ c) rest co) of
        Refl -> case shiftReplAddN c c0 (cohEvidence k0 e0) of
            Refl -> case shiftCohRepl c0 k0 e0 of
                Refl -> case actCoThinShiftOne th c0 (Succ c) rest co of Refl -> Refl

-- | Thinning commutes with 'actCoThin'.
actCoThinWk ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (co :: Co) ->
    shiftCoThin (liftThinN c th2) (actCoThin th1 c sl co)
        :~: actCoThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) co
actCoThinWk th1 [] _ sl co =
    case appendThinNil th1 of
        Refl -> case shiftCloseSubNil sl of Refl -> Refl
actCoThinWk th1 (c0 : cs) c sl co =
    case actCoThinShiftOne th1 c0 c sl co of
        Refl -> case actCoThinWk (appendThin th1 [c0]) cs c (shiftCloseSubThin [c0] sl) co of
            Refl -> case appendThinAssoc th1 [c0] cs of
                Refl -> case shiftCloseSubComp [c0] cs sl of Refl -> Refl

-- | One cutoff shift at @addNat c c0@ commutes with 'actRCoThin'.
actRCoThinShiftOne ::
    foreach (th :: Thin) (c0 :: Nat) (c :: Nat) (sl :: List CloseItem) (r :: RCo) ->
    shiftRCo (addNat c c0) (actRCoThin th c sl r)
        :~: actRCoThin (appendThin th [c0]) c (shiftCloseSubThin [c0] sl) r
actRCoThinShiftOne th c0 c [] r =
    case shiftRCoThinAppend (liftThinN c th) [addNat c c0] r of
        Refl -> case liftThinNAppend c th [c0] of Refl -> Refl
actRCoThinShiftOne th c0 c (MkCloseItem k0 e0 : rest) r =
    case shiftInstRCo c (addNat c c0) (leAddR c c0) (shiftReplN c (cohEvidence k0 e0)) (actRCoThin th (Succ c) rest r) of
        Refl -> case shiftReplAddN c c0 (cohEvidence k0 e0) of
            Refl -> case shiftCohRepl c0 k0 e0 of
                Refl -> case actRCoThinShiftOne th c0 (Succ c) rest r of Refl -> Refl

-- | Thinning commutes with 'actRCoThin'.
actRCoThinWk ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (r :: RCo) ->
    shiftRCoThin (liftThinN c th2) (actRCoThin th1 c sl r)
        :~: actRCoThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) r
actRCoThinWk th1 [] _ sl r =
    case appendThinNil th1 of
        Refl -> case shiftCloseSubNil sl of Refl -> Refl
actRCoThinWk th1 (c0 : cs) c sl r =
    case actRCoThinShiftOne th1 c0 c sl r of
        Refl -> case actRCoThinWk (appendThin th1 [c0]) cs c (shiftCloseSubThin [c0] sl) r of
            Refl -> case appendThinAssoc th1 [c0] cs of
                Refl -> case shiftCloseSubComp [c0] cs sl of Refl -> Refl

-- | One cutoff shift at @addNat c c0@ commutes with 'actEntryThin'.
actEntryThinShiftOne ::
    foreach (th :: Thin) (c0 :: Nat) (c :: Nat) (sl :: List CloseItem) (en :: Entry) ->
    shiftEntry (addNat c c0) (actEntryThin th c sl en)
        :~: actEntryThin (appendThin th [c0]) c (shiftCloseSubThin [c0] sl) en
actEntryThinShiftOne th c0 c [] en =
    case shiftEntryThinAppend (liftThinN c th) [addNat c c0] en of
        Refl -> case liftThinNAppend c th [c0] of Refl -> Refl
actEntryThinShiftOne th c0 c (MkCloseItem k0 e0 : rest) en =
    case shiftInstEntry c (addNat c c0) (leAddR c c0) (shiftReplN c (cohEvidence k0 e0)) (actEntryThin th (Succ c) rest en) of
        Refl -> case shiftReplAddN c c0 (cohEvidence k0 e0) of
            Refl -> case shiftCohRepl c0 k0 e0 of
                Refl -> case actEntryThinShiftOne th c0 (Succ c) rest en of Refl -> Refl

-- | Entry form of 'shiftInstTy'.
shiftInstEntry ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (en :: Entry) ->
    shiftEntry c (substEntry j s en) :~: substEntry j (shiftRepl c s) (shiftEntry (Succ c) en)
shiftInstEntry j c le s (EType k) = case shiftInstK j c le s k of Refl -> Refl
shiftInstEntry j c le s (ETerm a) = case shiftInstTy j c le s a of Refl -> Refl
shiftInstEntry j c le s (ERet a) = case shiftInstTy j c le s a of Refl -> Refl
shiftInstEntry j c le s (ETypeR a) = case shiftInstTy j c le s a of Refl -> Refl
shiftInstEntry j c le s (ECoer a b) = case shiftInstTy j c le s a of
    Refl -> case shiftInstTy j c le s b of Refl -> Refl
shiftInstEntry j c le s (ECoerR a b) = case shiftInstTy j c le s a of
    Refl -> case shiftInstTy j c le s b of Refl -> Refl
shiftInstEntry j c le s (ESizeOrd p) = case shiftInstTy j c le s p of Refl -> Refl
shiftInstEntry j c le s (ESizeSub a b) = case shiftInstTy j c le s a of
    Refl -> case shiftInstTy j c le s b of Refl -> Refl

-- | Thinning commutes with 'actEntryThin'.
actEntryThinWk ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (en :: Entry) ->
    shiftEntryThin (liftThinN c th2) (actEntryThin th1 c sl en)
        :~: actEntryThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) en
actEntryThinWk th1 [] _ sl en =
    case appendThinNil th1 of
        Refl -> case shiftCloseSubNil sl of Refl -> Refl
actEntryThinWk th1 (c0 : cs) c sl en =
    case actEntryThinShiftOne th1 c0 c sl en of
        Refl -> case actEntryThinWk (appendThin th1 [c0]) cs c (shiftCloseSubThin [c0] sl) en of
            Refl -> case appendThinAssoc th1 [c0] cs of
                Refl -> case shiftCloseSubComp [c0] cs sl of Refl -> Refl

-- | Right identity of 'appendThin'.
appendThinNil :: foreach (th :: Thin) -> appendThin th [] :~: th
appendThinNil [] = Refl
appendThinNil (_ : cs) = case appendThinNil cs of Refl -> Refl

-- | Associativity of 'appendThin'.
appendThinAssoc :: foreach (a :: Thin) (b :: Thin) (c :: Thin) -> appendThin (appendThin a b) c :~: appendThin a (appendThin b c)
appendThinAssoc [] _ _ = Refl
appendThinAssoc (_ : as) b c = case appendThinAssoc as b c of Refl -> Refl

-- | Empty thinning leaves a closing substitution unchanged.
shiftCloseSubNil :: foreach (sl :: List CloseItem) -> shiftCloseSubThin [] sl :~: sl
shiftCloseSubNil [] = Refl
shiftCloseSubNil (MkCloseItem _ _ : rest) = case shiftCloseSubNil rest of Refl -> Refl

-- | Composition of 'shiftCloseSubThin'.
shiftCloseSubComp ::
    foreach (th1 :: Thin) (th2 :: Thin) (sl :: List CloseItem) ->
    shiftCloseSubThin th2 (shiftCloseSubThin th1 sl) :~: shiftCloseSubThin (appendThin th1 th2) sl
shiftCloseSubComp _ _ [] = Refl
shiftCloseSubComp th1 th2 (MkCloseItem k0 e0 : rest) =
    case shiftRArgThinAppend th1 th2 k0 of
        Refl -> case shiftEThinAppend th1 th2 e0 of
            Refl -> case shiftCloseSubComp th1 th2 rest of Refl -> Refl

-- | Erasure commutes with 'shiftEN'.
eraseShiftENLocal :: foreach (n :: Nat) (e :: Expr) -> eraseE (shiftEN n e) :~: shiftUN Zero n (eraseE e)
eraseShiftENLocal Zero _ = Refl
eraseShiftENLocal (Succ n) e = case eraseShiftE Zero (shiftEN n e) of
    Refl -> case eraseShiftENLocal n e of Refl -> Refl

-- | Erasure commutes with 'actTyThin'.
eraseActTyThin ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (t :: Ty) ->
    eraseTy (actTyThin th c sl t) :~: actUThin th c (eraseCloseSub sl) (eraseTy t)
eraseActTyThin th c [] t = eraseShiftTyThin (liftThinN c th) t
eraseActTyThin th c (MkCloseItem k0 e0 : rest) t =
    case shiftReplNCoh c k0 e0 of
        Refl -> case eraseSubstTy c (shiftEvidenceN c k0) (shiftEN c e0) (actTyThin th (Succ c) rest t) of
            Refl -> case eraseShiftENLocal c e0 of
                Refl -> case eraseActTyThin th (Succ c) rest t of Refl -> Refl

-- | Erasure commutes with 'actEThin'.
eraseActEThin ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (e :: Expr) ->
    eraseE (actEThin th c sl e) :~: actUThin th c (eraseCloseSub sl) (eraseE e)
eraseActEThin th c [] e = eraseShiftEThin (liftThinN c th) e
eraseActEThin th c (MkCloseItem k0 e0 : rest) e =
    case shiftReplNCoh c k0 e0 of
        Refl -> case eraseSubstE c (shiftEvidenceN c k0) (shiftEN c e0) (actEThin th (Succ c) rest e) of
            Refl -> case eraseShiftENLocal c e0 of
                Refl -> case eraseActEThin th (Succ c) rest e of Refl -> Refl

-- | Simultaneous nominal joinability through 'actUThin'.
joinNomActUThin ::
    foreach (th :: Thin) (c :: Nat) (us :: List U) (vs :: List U) (a :: U) (b :: U) ->
    All2 (JoinNom sig) us vs ->
    JoinNom sig a b ->
    JoinNom sig (actUThin th c us a) (actUThin th c vs b)
joinNomActUThin th c [] [] a b ANil2 jab = joinNomShiftThin (liftThinN c th) a b jab
joinNomActUThin th c (u : us) (v : vs) a b (ACons2 ju jus) jab =
    joinNomSubst2
        c
        (shiftUN Zero c u)
        (shiftUN Zero c v)
        (actUThin th (Succ c) us a)
        (actUThin th (Succ c) vs b)
        (joinNomShiftUN Zero c u v ju)
        (joinNomActUThin th (Succ c) us vs a b jus jab)

-- | Thinning preserves pairwise nominal joinability of closing substitutions.
joinNomShiftCloseSub ::
    foreach (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    All2 (JoinNom sig) (eraseCloseSub sl1) (eraseCloseSub sl2) ->
    All2 (JoinNom sig) (eraseCloseSub (shiftCloseSubThin th sl1)) (eraseCloseSub (shiftCloseSubThin th sl2))
joinNomShiftCloseSub _ [] [] ANil2 = ANil2
joinNomShiftCloseSub th (MkCloseItem _ e1 : r1) (MkCloseItem _ e2 : r2) (ACons2 j rest) =
    case eraseShiftEThin th e1 of
        Refl -> case eraseShiftEThin th e2 of
            Refl -> ACons2 (joinNomShiftThin th (eraseE e1) (eraseE e2) j) (joinNomShiftCloseSub th r1 r2 rest)

-- | A typed closing substitution mapping @appendCtx g w0@ into a coercion-only context @w@.
type CloseSub :: EvalMode -> Sig -> List Entry -> List Entry -> List Entry -> Thin -> List CloseItem -> Type
data CloseSub m sig g w0 w th sl where
    CSId :: CoerWk th w0 w -> CloseSub m sig [] w0 w th []
    CSCons ::
        forall m sig g w0 w th sl en k0 e0.
        Is en ->
        CloseSub m sig g w0 w th sl ->
        CloseHit m sig w k0 e0 (actEntryThin th Zero sl en) ->
        CloseSub m sig (en : g) w0 w th (MkCloseItem k0 e0 : sl)

-- | Lift a 'CloseSub' from 'Runtime' to 'Irrel'.
toIrrelCloseSub :: CloseSub Runtime sig g w0 w th sl -> CloseSub Irrel sig g w0 w th sl
toIrrelCloseSub (CSId wk) = CSId wk
toIrrelCloseSub (CSCons ie rest hit) = CSCons ie (toIrrelCloseSub rest) (toIrrelCloseHit hit)

-- | Recover the base thinning from a 'CloseSub'.
closeSubThin :: CloseSub m sig g w0 w th sl -> Is th
closeSubThin (CSId wk) = thinOfWk wk
closeSubThin (CSCons _ rest _) = closeSubThin rest

-- | Recover 'CoerCtx w' from a 'CloseSub' whenever the base context @w0@ is coercion-only.
closeSubTarget :: CoerCtx w0 -> CloseSub m sig g w0 w th sl -> CoerCtx w
closeSubTarget cc (CSId wk) = coerWkTarget cc wk
closeSubTarget cc (CSCons _ rest _) = closeSubTarget cc rest

-- | Weaken a 'CloseSub' into an extended coercion-only context @w'@.
closeSubWk ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th1 :: Thin) (sl :: List CloseItem) ->
    CloseSub m sig g w0 w th1 sl ->
    CoerWk th2 w w' ->
    CloseSub m sig g w0 w' (appendThin th1 th2) (shiftCloseSubThin th2 sl)
closeSubWk _ [] _ _ _ [] (CSId wk1) wk2 = CSId (coerWkComp wk1 wk2)
closeSubWk sig (en : g) w0 w th1 (MkCloseItem k0 e0 : sl) (CSCons ie rest hit) wk2 =
    case thinOfWk wk2 of
        Is th2 -> case liftThinNZero th2 of
            Refl -> case actEntryThinWk th1 th2 Zero sl en of
                Refl -> CSCons ie (closeSubWk sig g w0 w th1 sl rest wk2) (coerWkCloseHit sig w k0 e0 (actEntryThin th1 Zero sl en) th2 wk2 hit)

-- | Lift a base 'CoerWk' across an innermost-first prefix @loc@.
coerWkLiftLoc ::
    foreach (loc :: List Entry) (th :: Thin) ->
    CoerWk th w0 w ->
    CoerWk (liftThinN (lenCtx loc) th) (appendCtx loc w0) (appendCtx (actLocThin th [] loc) w)
coerWkLiftLoc [] th wk = case liftThinNZero th of Refl -> wk
coerWkLiftLoc (en : loc) th wk =
    case liftThinNSucc (lenCtx loc) th of
        Refl -> coerWkLift en (coerWkLiftLoc loc th wk)

-- | Lift a 'HitM' past an innermost-first prefix @loc@.
liftHitLoc ::
    foreach (sig :: Sig) (w :: List Entry) (k0 :: RArg) (e0 :: Expr) (loc :: List Entry) ->
    Is h0 ->
    HitM m sig w k0 e0 h0 ->
    SubstAtM
        m
        sig
        (lenCtx loc)
        (appendCtx loc (h0 : w))
        (appendCtx (substLocBelow loc (cohEvidence k0 e0)) w)
        (shiftEvidenceN (lenCtx loc) k0)
        (shiftEN (lenCtx loc) e0)
        (shiftEntryN (lenCtx loc) h0)
liftHitLoc _ _ _ _ [] ih hit = SZ ih hit
liftHitLoc sig w k0 e0 (_ : loc) ih hit =
    case shiftReplNCoh (lenCtx loc) k0 e0 of
        Refl -> under sig (lenCtx loc) (appendCtx (substLocBelow loc (cohEvidence k0 e0)) w) (liftHitLoc sig w k0 e0 loc ih hit)

-- | Shift an entry @n@ times at index zero.
shiftEntryN :: Nat -> Entry -> Entry
shiftEntryN Zero en = en
shiftEntryN (Succ n) en = shiftEntry Zero (shiftEntryN n en)

-- | Apply a 'CloseSub' to 'HasKind' under an arbitrary local prefix @loc@.
closeSubKindLoc ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) (t :: Ty) ->
    CloseSub m sig g w0 w th sl ->
    HasKind sig (appendCtx loc (appendCtx g w0)) t k ->
    HasKind sig (appendCtx (actLocThin th sl loc) w) (actTyThin th (lenCtx loc) sl t) (actKindThin th (lenCtx loc) sl k)
closeSubKindLoc sig [] w0 _ th [] loc t (CSId wk) hk =
    coerWkKind sig (appendCtx loc w0) t (coerWkLiftLoc loc th wk) hk
closeSubKindLoc sig (en : g) w0 w th (MkCloseItem k0 e0 : rest) loc t (CSCons _ sub hit) hk =
    case appendCtxAssoc loc [en] (appendCtx g w0) of
        Refl -> case lenAppendOne loc en of
            Refl ->
                let hk1 = closeSubKindLoc sig g w0 w th rest (appendCtx loc [en]) t sub hk
                 in case actLocAppendOne th rest loc en of
                        Refl -> case appendCtxAssoc (actLocShift1 th rest loc) [actEntryThin th Zero rest en] w of
                            Refl -> case lenActLocShift1 th rest loc of
                                Refl -> case shiftReplNCoh (lenCtx loc) k0 e0 of
                                    Refl -> case substLocActShift1 th (MkCloseItem k0 e0) rest loc of
                                        Refl ->
                                            kindSubst
                                                sig
                                                (lenCtx loc)
                                                (appendCtx (actLocShift1 th rest loc) (actEntryThin th Zero rest en : w))
                                                (appendCtx (actLocThin th (MkCloseItem k0 e0 : rest) loc) w)
                                                (shiftEvidenceN (lenCtx loc) k0)
                                                (shiftEN (lenCtx loc) e0)
                                                (actTyThin th (Succ (lenCtx loc)) rest t)
                                                (liftHitLoc sig w k0 e0 (actLocShift1 th rest loc) (Is (actEntryThin th Zero rest en)) (closeHitToHitM hit))
                                                hk1

-- | Apply a 'CloseSub' to 'HasKind' at depth zero.
closeSubKind ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (t :: Ty) ->
    CloseSub m sig g w0 w th sl ->
    HasKind sig (appendCtx g w0) t k ->
    HasKind sig w (actTyThin th Zero sl t) (actKindThin th Zero sl k)
closeSubKind sig g w0 w th sl t sub hk = closeSubKindLoc sig g w0 w th sl [] t sub hk

-- | Apply a 'CloseSub' to 'HasKind' under one binder @en@.
closeSubKindAt1 ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (en :: Entry) (t :: Ty) ->
    CloseSub m sig g w0 w th sl ->
    HasKind sig (en : appendCtx g w0) t k ->
    HasKind sig (actEntryThin th Zero sl en : w) (actTyThin th (Succ Zero) sl t) (actKindThin th (Succ Zero) sl k)
closeSubKindAt1 sig g w0 w th sl en t sub hk = closeSubKindLoc sig g w0 w th sl [en] t sub hk

-- | Apply a 'CloseSub' to 'HasTypeM' under an arbitrary local prefix @loc@.
closeSubTyLoc ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) (e :: Expr) ->
    CloseSub m sig g w0 w th sl ->
    HasTypeM m sig (appendCtx loc (appendCtx g w0)) e a ->
    HasTypeM m sig (appendCtx (actLocThin th sl loc) w) (actEThin th (lenCtx loc) sl e) (actTyThin th (lenCtx loc) sl a)
closeSubTyLoc sig [] w0 _ th [] loc e (CSId wk) de =
    coerWkTy sig (appendCtx loc w0) e (coerWkLiftLoc loc th wk) de
closeSubTyLoc sig (en : g) w0 w th (MkCloseItem k0 e0 : rest) loc e (CSCons _ sub hit) de =
    case appendCtxAssoc loc [en] (appendCtx g w0) of
        Refl -> case lenAppendOne loc en of
            Refl ->
                let de1 = closeSubTyLoc sig g w0 w th rest (appendCtx loc [en]) e sub de
                 in case actLocAppendOne th rest loc en of
                        Refl -> case appendCtxAssoc (actLocShift1 th rest loc) [actEntryThin th Zero rest en] w of
                            Refl -> case lenActLocShift1 th rest loc of
                                Refl -> case shiftReplNCoh (lenCtx loc) k0 e0 of
                                    Refl -> case substLocActShift1 th (MkCloseItem k0 e0) rest loc of
                                        Refl ->
                                            tySubst
                                                sig
                                                (lenCtx loc)
                                                (appendCtx (actLocShift1 th rest loc) (actEntryThin th Zero rest en : w))
                                                (appendCtx (actLocThin th (MkCloseItem k0 e0 : rest) loc) w)
                                                (shiftEvidenceN (lenCtx loc) k0)
                                                (shiftEN (lenCtx loc) e0)
                                                (actEThin th (Succ (lenCtx loc)) rest e)
                                                (liftHitLoc sig w k0 e0 (actLocShift1 th rest loc) (Is (actEntryThin th Zero rest en)) (closeHitToHitM hit))
                                                de1

-- | Apply a 'CloseSub' to 'HasTypeM' at depth zero.
closeSubTy ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (e :: Expr) ->
    CloseSub m sig g w0 w th sl ->
    HasTypeM m sig (appendCtx g w0) e a ->
    HasTypeM m sig w (actEThin th Zero sl e) (actTyThin th Zero sl a)
closeSubTy sig g w0 w th sl e sub de = closeSubTyLoc sig g w0 w th sl [] e sub de

-- | Apply a 'CloseSub' to 'CoHas' under an arbitrary local prefix @loc@.
closeSubCoLoc ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) (co :: Co) ->
    CloseSub m sig g w0 w th sl ->
    CoHas sig (appendCtx loc (appendCtx g w0)) co t1 t2 ->
    CoHas sig (appendCtx (actLocThin th sl loc) w) (actCoThin th (lenCtx loc) sl co) (actTyThin th (lenCtx loc) sl t1) (actTyThin th (lenCtx loc) sl t2)
closeSubCoLoc sig [] w0 _ th [] loc co (CSId wk) dc =
    coerWkCo sig (appendCtx loc w0) co (coerWkLiftLoc loc th wk) dc
closeSubCoLoc sig (en : g) w0 w th (MkCloseItem k0 e0 : rest) loc co (CSCons _ sub hit) dc =
    case appendCtxAssoc loc [en] (appendCtx g w0) of
        Refl -> case lenAppendOne loc en of
            Refl ->
                let dc1 = closeSubCoLoc sig g w0 w th rest (appendCtx loc [en]) co sub dc
                 in case actLocAppendOne th rest loc en of
                        Refl -> case appendCtxAssoc (actLocShift1 th rest loc) [actEntryThin th Zero rest en] w of
                            Refl -> case lenActLocShift1 th rest loc of
                                Refl -> case shiftReplNCoh (lenCtx loc) k0 e0 of
                                    Refl -> case substLocActShift1 th (MkCloseItem k0 e0) rest loc of
                                        Refl ->
                                            coSubst
                                                sig
                                                (lenCtx loc)
                                                (appendCtx (actLocShift1 th rest loc) (actEntryThin th Zero rest en : w))
                                                (appendCtx (actLocThin th (MkCloseItem k0 e0 : rest) loc) w)
                                                (shiftEvidenceN (lenCtx loc) k0)
                                                (shiftEN (lenCtx loc) e0)
                                                (actCoThin th (Succ (lenCtx loc)) rest co)
                                                (liftHitLoc sig w k0 e0 (actLocShift1 th rest loc) (Is (actEntryThin th Zero rest en)) (closeHitToHitM hit))
                                                dc1

-- | Apply a 'CloseSub' to 'CoHas' at depth zero.
closeSubCo ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (co :: Co) ->
    CloseSub m sig g w0 w th sl ->
    CoHas sig (appendCtx g w0) co t1 t2 ->
    CoHas sig w (actCoThin th Zero sl co) (actTyThin th Zero sl t1) (actTyThin th Zero sl t2)
closeSubCo sig g w0 w th sl co sub dc = closeSubCoLoc sig g w0 w th sl [] co sub dc

-- | Apply a 'CloseSub' to 'RCoHas' under an arbitrary local prefix @loc@.
closeSubRCoLoc ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (loc :: List Entry) (rco :: RCo) ->
    CloseSub m sig g w0 w th sl ->
    RCoHas sig (appendCtx loc (appendCtx g w0)) rco t1 t2 ->
    RCoHas sig (appendCtx (actLocThin th sl loc) w) (actRCoThin th (lenCtx loc) sl rco) (actTyThin th (lenCtx loc) sl t1) (actTyThin th (lenCtx loc) sl t2)
closeSubRCoLoc sig [] w0 _ th [] loc rco (CSId wk) dr =
    coerWkRCo sig (appendCtx loc w0) rco (coerWkLiftLoc loc th wk) dr
closeSubRCoLoc sig (en : g) w0 w th (MkCloseItem k0 e0 : rest) loc rco (CSCons _ sub hit) dr =
    case appendCtxAssoc loc [en] (appendCtx g w0) of
        Refl -> case lenAppendOne loc en of
            Refl ->
                let dr1 = closeSubRCoLoc sig g w0 w th rest (appendCtx loc [en]) rco sub dr
                 in case actLocAppendOne th rest loc en of
                        Refl -> case appendCtxAssoc (actLocShift1 th rest loc) [actEntryThin th Zero rest en] w of
                            Refl -> case lenActLocShift1 th rest loc of
                                Refl -> case shiftReplNCoh (lenCtx loc) k0 e0 of
                                    Refl -> case substLocActShift1 th (MkCloseItem k0 e0) rest loc of
                                        Refl ->
                                            rcoSubst
                                                sig
                                                (lenCtx loc)
                                                (appendCtx (actLocShift1 th rest loc) (actEntryThin th Zero rest en : w))
                                                (appendCtx (actLocThin th (MkCloseItem k0 e0 : rest) loc) w)
                                                (shiftEvidenceN (lenCtx loc) k0)
                                                (shiftEN (lenCtx loc) e0)
                                                (actRCoThin th (Succ (lenCtx loc)) rest rco)
                                                (liftHitLoc sig w k0 e0 (actLocShift1 th rest loc) (Is (actEntryThin th Zero rest en)) (closeHitToHitM hit))
                                                dr1

-- | Apply a 'CloseSub' to 'RCoHas' at depth zero.
closeSubRCo ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl :: List CloseItem) (rco :: RCo) ->
    CloseSub m sig g w0 w th sl ->
    RCoHas sig (appendCtx g w0) rco t1 t2 ->
    RCoHas sig w (actRCoThin th Zero sl rco) (actTyThin th Zero sl t1) (actTyThin th Zero sl t2)
closeSubRCo sig g w0 w th sl rco sub dr = closeSubRCoLoc sig g w0 w th sl [] rco sub dr
