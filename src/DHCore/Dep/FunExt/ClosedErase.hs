{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Closed erased terms, coercion-only contexts, and closing substitutions for
the semantic consistency model of function extensionality.

See Note [Closed erased terms in coercion-only worlds].
-}
module DHCore.Dep.FunExt.ClosedErase (
    -- * Closed erased terms and coercion-only contexts
    ClosedU,
    CoerCtx (..),
    coerCtxAt,
    scopedNoVarDrop,
    scopedCoerOnlyClosed,
    coerCtxClosedWfKind,
    coerCtxClosedKind,
    coerCtxClosedTy,

    -- * Shift and substitution identities on scoped and closed erased terms
    shiftUScoped,
    shiftUsScoped,
    shiftUClosed,
    shiftUNClosed,
    substUScoped,
    substUsScoped,
    substUClosed,

    -- * Nominal parallel reduction star helpers
    parNomStarAppLeft,
    parNomStarAppRight,
    parNomStarApp,
    parNomStarApplyU,
    parNomStarBeta,
    parNomStarCaseScrut,
    parNomStarCaseRScrut,
    parNomStarUnroll,
    parNomStarSubst,
    parNomStarSubstLeft,
    parNomStarSubstRight,

    -- * Single-step instantiation commutation
    substInstTm,
    substInstCo,

    -- * Closing substitutions and simultaneous erasure commutation
    CloseItem (..),
    closeItemRepl (..),
    eraseCloseItem (..),
    eraseCloseSub (..),
    shiftKindNAt (..),
    shiftTyNAt (..),
    shiftTysNAt (..),
    shiftENAt (..),
    shiftEsNAt (..),
    shiftCoNAt (..),
    shiftRCoNAt (..),
    actKindAt (..),
    actTyAt (..),
    actTysAt (..),
    actEAt (..),
    actEsAt (..),
    actCoAt (..),
    actRCoAt (..),
    actUAt (..),
    eraseShiftTyNAt,
    eraseShiftENAt,
    eraseActTyAt,
    eraseActTysAt,
    eraseActEAt,
    eraseActEsAt,
    joinNomShiftUN,
    joinNomActU,
    actInstTm,
    actInstCo,
) where

import DHCore.Arith (LE (..), LTNat, Neq (..), leRefl, leSuccR, ltLeTrans, neqIrrefl, shiftVarLtE, thickLtE)
import DHCore.Dep.AppendixC.Scoping (ScopedU (..), ScopedUs (..), kindTyScopedU, tyExprScopedU, wfKindScopedU)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (
    eraseE (..),
    eraseEs (..),
    eraseKind (..),
    eraseShiftE,
    eraseShiftTy,
    eraseSubstE,
    eraseSubstTy,
    eraseTy (..),
    eraseTys (..),
    shiftUN (..),
 )
import DHCore.Dep.EraseCoerFree (CoerAt (..), NoVarU (..), NoVarUs (..), coerNoVarKind, coerNoVarTy, coerNoVarWfKind)
import DHCore.Dep.Lemmas (shiftInstTy, substSubstTy)
import DHCore.Dep.Par (
    JoinNom,
    ParNom (..),
    ParNomStar,
    joinNomShift,
    joinNomSubst2,
    parNomRefl,
    parNomRefls,
    parNomSubst,
    parNomTarget,
    starNomTarget,
 )
import DHCore.Dep.Params (shiftReplNCoh)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.StepLemmas (substReflect)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    RArg (..),
    RCo,
    Repl (..),
    Ty (..),
    cohEvidence (..),
    instCo (..),
    instTm (..),
    reflect (..),
    shiftCo (..),
    shiftE (..),
    shiftEN (..),
    shiftEvidenceN (..),
    shiftKind (..),
    shiftRCo (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    substCo (..),
    substE (..),
    substKind (..),
    substRCo (..),
    substTy (..),
 )
import DHCore.Dep.Typing (Entry (..), HasKind, HasTypeM, WfKind, lenCtx (..))
import DHCore.Dep.Untyped (U (..), applyU (..), shiftU (..), shiftUs (..), substU (..), substUs (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Closed erased terms in coercion-only worlds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A semantic world contains only nominal coercion entries ('CoerCtx'). Every
well-kinded type and well-typed expression in a coercion-only context has an
erasure with zero free variables ('ClosedU'):

  1. "DHCore.Dep.AppendixC.Scoping" shows that every free variable in the
     erasure is strictly below @lenCtx g@ ('ScopedU').
  2. "DHCore.Dep.EraseCoerFree" shows that no coercion index @c < lenCtx g@
     occurs free in the erasure ('NoVarU').
  3. 'scopedCoerOnlyClosed' combines these two facts to drop the scope bound
     down to 'Zero'.

Because 'ClosedU' erasures have zero free variables, 'shiftU' and 'substU' at
any cutoff act as the identity on them ('shiftUClosed', 'substUClosed'). This
module stays free of consistency imports.
-}

--------------------------------------------------------------------------------
-- Part 1: Closed erased terms and coercion-only contexts
--------------------------------------------------------------------------------

-- | An erased term with zero free variables.
type ClosedU u = ScopedU Zero u

-- | Every entry in the context is a nominal coercion assumption.
type CoerCtx :: List Entry -> Type
data CoerCtx g where
    CoerCtxNil :: CoerCtx []
    CoerCtxCons :: CoerCtx g -> CoerCtx (ECoer t1 t2 : g)

-- | Every in-range index in a coercion-only context points to a coercion entry.
coerCtxAt :: CoerCtx g -> foreach (c :: Nat) -> LTNat c (lenCtx g) -> CoerAt g c
coerCtxAt CoerCtxNil _ lt = case lt of {}
coerCtxAt (CoerCtxCons _) Zero _ = CAHere
coerCtxAt (CoerCtxCons cc) (Succ c) (LESucc lt) = CAThere (coerCtxAt cc c lt)

-- | A strict upper bound @x < Succ n@ with @n /= x@ sharpens to @x < n@.
ltDropTop :: foreach (n :: Nat) (x :: Nat) -> LTNat x (Succ n) -> Neq n x -> LTNat x n
ltDropTop Zero Zero _ neq = case neqIrrefl neq of {}
ltDropTop Zero (Succ _) (LESucc lt) _ = case lt of {}
ltDropTop (Succ _) Zero _ _ = LESucc LEZero
ltDropTop (Succ n) (Succ x) (LESucc lt) (NeqLt (LESucc lt')) = LESucc (ltDropTop n x lt (NeqLt lt'))
ltDropTop (Succ n) (Succ x) (LESucc lt) (NeqGt (LESucc lt')) = LESucc (ltDropTop n x lt (NeqGt lt'))

-- | Drop the top index from 'ScopedU' when that index does not occur free.
scopedNoVarDrop :: foreach (n :: Nat) (u :: U) -> ScopedU (Succ n) u -> NoVarU n u -> ScopedU n u
scopedNoVarDrop n (UVar x) (SUVar lt) (NVVar _ neq) = SUVar (ltDropTop n x lt neq)
scopedNoVarDrop _ (ULit _) SULit NVLit = SULit
scopedNoVarDrop _ (UVisibility _) SUVis NVVisibility = SUVis
scopedNoVarDrop n (ULam b) (SULam sb) (NVLam nb) = SULam (scopedNoVarDrop (Succ n) b sb nb)
scopedNoVarDrop n (UIntAdd _ a b) (SUIntAdd sa sb) (NVIntAdd na nb) =
    SUIntAdd (scopedNoVarDrop n a sa na) (scopedNoVarDrop n b sb nb)
scopedNoVarDrop n (UApp f a) (SUApp sf sa) (NVApp nf na) =
    SUApp (scopedNoVarDrop n f sf nf) (scopedNoVarDrop n a sa na)
scopedNoVarDrop n (UPack w e) (SUPack sw se) (NVPack nw ne) =
    SUPack (scopedNoVarDrop n w sw nw) (scopedNoVarDrop n e se ne)
scopedNoVarDrop n (UOpen p b) (SUOpen sp sb) (NVOpen np nb) =
    SUOpen (scopedNoVarDrop n p sp np) (scopedNoVarDrop (Succ (Succ n)) b sb nb)
scopedNoVarDrop n (UCon _ _ as) (SUCon sas) (NVCon nas) = SUCon (scopedUsNoVarDrop n as sas nas)
scopedNoVarDrop n (UNode _ _ as) (SUNode sas) (NVNode nas) = SUNode (scopedUsNoVarDrop n as sas nas)
scopedNoVarDrop n (UTyApp f a) (SUTyApp sf sa) (NVTyApp nf na) =
    SUTyApp (scopedNoVarDrop n f sf nf) (scopedNoVarDrop n a sa na)
scopedNoVarDrop n (UBind b) (SUBind sb) (NVBind nb) = SUBind (scopedNoVarDrop (Succ n) b sb nb)
scopedNoVarDrop n (UNom u) (SUNom su) (NVNom nu) = SUNom (scopedNoVarDrop n u su nu)
scopedNoVarDrop n (UCase s alts) (SUCase ss sal) (NVCase ns nal) =
    SUCase (scopedNoVarDrop n s ss ns) (scopedUsNoVarDrop n alts sal nal)
scopedNoVarDrop n (UCaseLit e _ arms def) (SUCaseLit se sa sd) (NVCaseLit ne na nd) =
    SUCaseLit (scopedNoVarDrop n e se ne) (scopedUsNoVarDrop (Succ n) arms sa na) (scopedNoVarDrop (Succ n) def sd nd)
scopedNoVarDrop n (UCaseR s alts) (SUCaseR ss sal) (NVCaseR ns nal) =
    SUCaseR (scopedNoVarDrop n s ss ns) (scopedUsNoVarDrop n alts sal nal)
scopedNoVarDrop n (UFam _ args) (SUFam sas) (NVFam nas) = SUFam (scopedUsNoVarDrop n args sas nas)
scopedNoVarDrop n (UFix b) (SUFix sb) (NVFix nb) = SUFix (scopedNoVarDrop (Succ n) b sb nb)
scopedNoVarDrop n (UPrimOp1 _ _ a) (SUPrimOp1 sa) (NVPrimOp1 na) = SUPrimOp1 (scopedNoVarDrop n a sa na)
scopedNoVarDrop n (UPrimOp2 _ _ a b) (SUPrimOp2 sa sb) (NVPrimOp2 na nb) = SUPrimOp2 (scopedNoVarDrop n a sa na) (scopedNoVarDrop n b sb nb)
scopedNoVarDrop n (UUSum _ e) (SUUSum se) (NVUSum ne) = SUUSum (scopedNoVarDrop n e se ne)
scopedNoVarDrop n (UCaseUSum e arms) (SUCaseUSum se sal) (NVCaseUSum ne nal) = SUCaseUSum (scopedNoVarDrop n e se ne) (scopedUsNoVarDrop n arms sal nal)

-- | List form of 'scopedNoVarDrop'.
scopedUsNoVarDrop :: foreach (n :: Nat) (us :: List U) -> ScopedUs (Succ n) us -> NoVarUs n us -> ScopedUs n us
scopedUsNoVarDrop _ [] SUsNil NVNil = SUsNil
scopedUsNoVarDrop n (u : us) (SUsCons su sus) (NVCons nu nus) =
    SUsCons (scopedNoVarDrop n u su nu) (scopedUsNoVarDrop n us sus nus)

-- | If no variable below @m@ occurs free in a term scoped below @m@, the term is closed.
scopedCoerOnlyClosed ::
    foreach (m :: Nat) (u :: U) ->
    ScopedU m u ->
    (foreach (c :: Nat) -> LTNat c m -> NoVarU c u) ->
    ClosedU u
scopedCoerOnlyClosed Zero _ su _ = su
scopedCoerOnlyClosed (Succ m) u su noVar =
    scopedCoerOnlyClosed
        m
        u
        (scopedNoVarDrop m u su (noVar m (leRefl (Succ m))))
        (\c lt -> noVar c (leSuccR lt))

-- | Every well-formed kind in a coercion-only context has a closed erasure.
coerCtxClosedWfKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    CoerCtx g ->
    WfKind sig g k ->
    ClosedU (eraseKind k)
coerCtxClosedWfKind sig g k cc wk =
    scopedCoerOnlyClosed
        (lenCtx g)
        (eraseKind k)
        (wfKindScopedU sig g k wk)
        (\c lt -> coerNoVarWfKind sig c (coerCtxAt cc c lt) wk)

-- | Every well-kinded type in a coercion-only context has a closed erasure.
coerCtxClosedKind ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    CoerCtx g ->
    HasKind sig g t k ->
    ClosedU (eraseTy t)
coerCtxClosedKind sig g t cc hk =
    scopedCoerOnlyClosed
        (lenCtx g)
        (eraseTy t)
        (kindTyScopedU sig g t hk)
        (\c lt -> coerNoVarKind sig c (coerCtxAt cc c lt) hk)

-- | Every well-typed expression in a coercion-only context has a closed erasure.
coerCtxClosedTy ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    CoerCtx g ->
    HasTypeM m sig g e a ->
    ClosedU (eraseE e)
coerCtxClosedTy sig g e cc de =
    scopedCoerOnlyClosed
        (lenCtx g)
        (eraseE e)
        (tyExprScopedU sig g e de)
        (\c lt -> coerNoVarTy sig c (coerCtxAt cc c lt) de)

--------------------------------------------------------------------------------
-- Part 2: Shift and substitution identities on scoped and closed erased terms
--------------------------------------------------------------------------------

-- | Shifting above the scope bound @n <= c@ leaves an erased term unchanged.
shiftUScoped :: foreach (n :: Nat) (c :: Nat) (u :: U) -> LE n c -> ScopedU n u -> shiftU c u :~: u
shiftUScoped _ _ (UVar _) le (SUVar lt) = case shiftVarLtE (ltLeTrans lt le) of Refl -> Refl
shiftUScoped _ _ (ULit _) _ SULit = Refl
shiftUScoped _ _ (UVisibility _) _ SUVis = Refl
shiftUScoped n c (ULam b) le (SULam sb) = case shiftUScoped (Succ n) (Succ c) b (LESucc le) sb of Refl -> Refl
shiftUScoped n c (UIntAdd _ a b) le (SUIntAdd sa sb) =
    case shiftUScoped n c a le sa of
        Refl -> case shiftUScoped n c b le sb of Refl -> Refl
shiftUScoped n c (UApp f a) le (SUApp sf sa) =
    case shiftUScoped n c f le sf of
        Refl -> case shiftUScoped n c a le sa of Refl -> Refl
shiftUScoped n c (UPack w e) le (SUPack sw se) =
    case shiftUScoped n c w le sw of
        Refl -> case shiftUScoped n c e le se of Refl -> Refl
shiftUScoped n c (UOpen p b) le (SUOpen sp sb) =
    case shiftUScoped n c p le sp of
        Refl -> case shiftUScoped (Succ (Succ n)) (Succ (Succ c)) b (LESucc (LESucc le)) sb of Refl -> Refl
shiftUScoped n c (UCon _ _ as) le (SUCon sas) = case shiftUsScoped n c as le sas of Refl -> Refl
shiftUScoped n c (UNode _ _ as) le (SUNode sas) = case shiftUsScoped n c as le sas of Refl -> Refl
shiftUScoped n c (UTyApp f a) le (SUTyApp sf sa) =
    case shiftUScoped n c f le sf of
        Refl -> case shiftUScoped n c a le sa of Refl -> Refl
shiftUScoped n c (UBind b) le (SUBind sb) = case shiftUScoped (Succ n) (Succ c) b (LESucc le) sb of Refl -> Refl
shiftUScoped n c (UNom u) le (SUNom su) = case shiftUScoped n c u le su of Refl -> Refl
shiftUScoped n c (UCase s alts) le (SUCase ss sal) =
    case shiftUScoped n c s le ss of
        Refl -> case shiftUsScoped n c alts le sal of Refl -> Refl
shiftUScoped n c (UCaseLit e _ arms def) le (SUCaseLit se sa sd) =
    case shiftUScoped n c e le se of
        Refl -> case shiftUsScoped (Succ n) (Succ c) arms (LESucc le) sa of
            Refl -> case shiftUScoped (Succ n) (Succ c) def (LESucc le) sd of Refl -> Refl
shiftUScoped n c (UCaseR s alts) le (SUCaseR ss sal) =
    case shiftUScoped n c s le ss of
        Refl -> case shiftUsScoped n c alts le sal of Refl -> Refl
shiftUScoped n c (UFam _ args) le (SUFam sas) = case shiftUsScoped n c args le sas of Refl -> Refl
shiftUScoped n c (UFix b) le (SUFix sb) = case shiftUScoped (Succ n) (Succ c) b (LESucc le) sb of Refl -> Refl
shiftUScoped n c (UPrimOp1 _ _ a) le (SUPrimOp1 sa) = case shiftUScoped n c a le sa of Refl -> Refl
shiftUScoped n c (UPrimOp2 _ _ a b) le (SUPrimOp2 sa sb) =
    case shiftUScoped n c a le sa of
        Refl -> case shiftUScoped n c b le sb of Refl -> Refl
shiftUScoped n c (UUSum _ e) le (SUUSum se) = case shiftUScoped n c e le se of Refl -> Refl
shiftUScoped n c (UCaseUSum e arms) le (SUCaseUSum se sal) =
    case shiftUScoped n c e le se of
        Refl -> case shiftUsScoped n c arms le sal of Refl -> Refl

-- | List form of 'shiftUScoped'.
shiftUsScoped :: foreach (n :: Nat) (c :: Nat) (us :: List U) -> LE n c -> ScopedUs n us -> shiftUs c us :~: us
shiftUsScoped _ _ [] _ SUsNil = Refl
shiftUsScoped n c (u : us) le (SUsCons su sus) =
    case shiftUScoped n c u le su of
        Refl -> case shiftUsScoped n c us le sus of Refl -> Refl

-- | Shifting a closed erased term at any cutoff is the identity.
shiftUClosed :: foreach (c :: Nat) (u :: U) -> ClosedU u -> shiftU c u :~: u
shiftUClosed c u cu = shiftUScoped Zero c u LEZero cu

-- | Iterated shifting of a closed erased term at any cutoff is the identity.
shiftUNClosed :: foreach (c :: Nat) (k :: Nat) (u :: U) -> ClosedU u -> shiftUN c k u :~: u
shiftUNClosed _ Zero _ _ = Refl
shiftUNClosed c (Succ k) u cu = case shiftUNClosed c k u cu of
    Refl -> shiftUClosed c u cu

-- | Substituting above the scope bound @n <= c@ leaves an erased term unchanged.
substUScoped :: foreach (n :: Nat) (c :: Nat) (s :: U) (u :: U) -> LE n c -> ScopedU n u -> substU c s u :~: u
substUScoped _ _ _ (UVar _) le (SUVar lt) = case thickLtE (ltLeTrans lt le) of Refl -> Refl
substUScoped _ _ _ (ULit _) _ SULit = Refl
substUScoped _ _ _ (UVisibility _) _ SUVis = Refl
substUScoped n c s (ULam b) le (SULam sb) =
    case substUScoped (Succ n) (Succ c) (shiftU Zero s) b (LESucc le) sb of Refl -> Refl
substUScoped n c s (UIntAdd _ a b) le (SUIntAdd sa sb) =
    case substUScoped n c s a le sa of
        Refl -> case substUScoped n c s b le sb of Refl -> Refl
substUScoped n c s (UApp f a) le (SUApp sf sa) =
    case substUScoped n c s f le sf of
        Refl -> case substUScoped n c s a le sa of Refl -> Refl
substUScoped n c s (UPack w e) le (SUPack sw se) =
    case substUScoped n c s w le sw of
        Refl -> case substUScoped n c s e le se of Refl -> Refl
substUScoped n c s (UOpen p b) le (SUOpen sp sb) =
    case substUScoped n c s p le sp of
        Refl -> case substUScoped (Succ (Succ n)) (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b (LESucc (LESucc le)) sb of Refl -> Refl
substUScoped n c s (UCon _ _ as) le (SUCon sas) = case substUsScoped n c s as le sas of Refl -> Refl
substUScoped n c s (UNode _ _ as) le (SUNode sas) = case substUsScoped n c s as le sas of Refl -> Refl
substUScoped n c s (UTyApp f a) le (SUTyApp sf sa) =
    case substUScoped n c s f le sf of
        Refl -> case substUScoped n c s a le sa of Refl -> Refl
substUScoped n c s (UBind b) le (SUBind sb) =
    case substUScoped (Succ n) (Succ c) (shiftU Zero s) b (LESucc le) sb of Refl -> Refl
substUScoped n c s (UNom u) le (SUNom su) = case substUScoped n c s u le su of Refl -> Refl
substUScoped n c s (UCase scr alts) le (SUCase ss sal) =
    case substUScoped n c s scr le ss of
        Refl -> case substUsScoped n c s alts le sal of Refl -> Refl
substUScoped n c s (UCaseLit e _ arms def) le (SUCaseLit se sa sd) =
    case substUScoped n c s e le se of
        Refl -> case substUsScoped (Succ n) (Succ c) (shiftU Zero s) arms (LESucc le) sa of
            Refl -> case substUScoped (Succ n) (Succ c) (shiftU Zero s) def (LESucc le) sd of Refl -> Refl
substUScoped n c s (UCaseR scr alts) le (SUCaseR ss sal) =
    case substUScoped n c s scr le ss of
        Refl -> case substUsScoped n c s alts le sal of Refl -> Refl
substUScoped n c s (UFam _ args) le (SUFam sas) = case substUsScoped n c s args le sas of Refl -> Refl
substUScoped n c s (UFix b) le (SUFix sb) =
    case substUScoped (Succ n) (Succ c) (shiftU Zero s) b (LESucc le) sb of Refl -> Refl
substUScoped n c s (UPrimOp1 _ _ a) le (SUPrimOp1 sa) = case substUScoped n c s a le sa of Refl -> Refl
substUScoped n c s (UPrimOp2 _ _ a b) le (SUPrimOp2 sa sb) =
    case substUScoped n c s a le sa of
        Refl -> case substUScoped n c s b le sb of Refl -> Refl
substUScoped n c s (UUSum _ e) le (SUUSum se) = case substUScoped n c s e le se of Refl -> Refl
substUScoped n c s (UCaseUSum e arms) le (SUCaseUSum se sal) =
    case substUScoped n c s e le se of
        Refl -> case substUsScoped n c s arms le sal of Refl -> Refl

-- | List form of 'substUScoped'.
substUsScoped :: foreach (n :: Nat) (c :: Nat) (s :: U) (us :: List U) -> LE n c -> ScopedUs n us -> substUs c s us :~: us
substUsScoped _ _ _ [] _ SUsNil = Refl
substUsScoped n c s (u : us) le (SUsCons su sus) =
    case substUScoped n c s u le su of
        Refl -> case substUsScoped n c s us le sus of Refl -> Refl

-- | Substituting into a closed erased term at any cutoff is the identity.
substUClosed :: foreach (c :: Nat) (s :: U) (u :: U) -> ClosedU u -> substU c s u :~: u
substUClosed c s u cu = substUScoped Zero c s u LEZero cu

--------------------------------------------------------------------------------
-- Part 3: Nominal parallel reduction star helpers
--------------------------------------------------------------------------------

-- | Lift multi-step nominal reduction to the left of an application.
parNomStarAppLeft :: foreach (a :: U) -> ParNomStar sig f g -> ParNomStar sig (UApp f a) (UApp g a)
parNomStarAppLeft _ StarRefl = StarRefl
parNomStarAppLeft a (StarStep p rest) = StarStep (PNApp p (parNomRefl a)) (parNomStarAppLeft a rest)

-- | Lift multi-step nominal reduction to the right of an application.
parNomStarAppRight :: foreach (f :: U) -> ParNomStar sig a b -> ParNomStar sig (UApp f a) (UApp f b)
parNomStarAppRight _ StarRefl = StarRefl
parNomStarAppRight f (StarStep p rest) = StarStep (PNApp (parNomRefl f) p) (parNomStarAppRight f rest)

-- | Lift multi-step nominal reduction through both sides of an application.
parNomStarApp ::
    foreach (f1 :: U) (a1 :: U) ->
    ParNomStar sig f1 f2 ->
    ParNomStar sig a1 a2 ->
    ParNomStar sig (UApp f1 a1) (UApp f2 a2)
parNomStarApp f1 a1 sf sa = case starNomTarget f1 sf of
    Is f2 -> starTrans (parNomStarAppLeft a1 sf) (parNomStarAppRight f2 sa)

-- | Lift multi-step nominal reduction through a curried 'applyU' head.
parNomStarApplyU ::
    foreach (as :: List U) ->
    ParNomStar sig f g ->
    ParNomStar sig (applyU f as) (applyU g as)
parNomStarApplyU [] sf = sf
parNomStarApplyU (a : as) sf = parNomStarApplyU as (parNomStarAppLeft a sf)

-- | Single beta step in 'ParNomStar'.
parNomStarBeta :: foreach (b :: U) (a :: U) -> ParNomStar sig (UApp (ULam b) a) (substU Zero a b)
parNomStarBeta b a = starSingle (PNBeta (parNomRefl b) (parNomRefl a))

-- | Lift multi-step nominal reduction to the scrutinee of 'UCase'.
parNomStarCaseScrut :: foreach (alts :: List U) -> ParNomStar sig s s' -> ParNomStar sig (UCase s alts) (UCase s' alts)
parNomStarCaseScrut _ StarRefl = StarRefl
parNomStarCaseScrut alts (StarStep p rest) = StarStep (PNCase p (parNomRefls alts)) (parNomStarCaseScrut alts rest)

-- | Lift multi-step nominal reduction to the scrutinee of 'UCaseR'.
parNomStarCaseRScrut :: foreach (alts :: List U) -> ParNomStar sig s s' -> ParNomStar sig (UCaseR s alts) (UCaseR s' alts)
parNomStarCaseRScrut _ StarRefl = StarRefl
parNomStarCaseRScrut alts (StarStep p rest) = StarStep (PNCaseR p (parNomRefls alts)) (parNomStarCaseRScrut alts rest)

-- | Single fixed-point unrolling step in 'ParNomStar'.
parNomStarUnroll :: foreach (b :: U) -> ParNomStar sig (UFix b) (substU Zero (UFix b) b)
parNomStarUnroll b = starSingle (PNUnroll (parNomRefl b))

-- | Lift multi-step nominal reduction on the substituted term only.
parNomStarSubstLeft :: foreach (c :: Nat) (s :: U) (a :: U) -> ParNomStar sig s s' -> ParNomStar sig (substU c s a) (substU c s' a)
parNomStarSubstLeft _ _ _ StarRefl = StarRefl
parNomStarSubstLeft c s a (StarStep p rest) = case parNomTarget s p of
    Is s1 -> StarStep (parNomSubst c s p a (parNomRefl a)) (parNomStarSubstLeft c s1 a rest)

-- | Lift multi-step nominal reduction on the target term only.
parNomStarSubstRight :: foreach (c :: Nat) (s :: U) (a :: U) -> ParNomStar sig a a' -> ParNomStar sig (substU c s a) (substU c s a')
parNomStarSubstRight _ _ _ StarRefl = StarRefl
parNomStarSubstRight c s a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomSubst c s (parNomRefl s) a p) (parNomStarSubstRight c s a1 rest)

-- | Lift multi-step nominal reduction through both sides of 'substU'.
parNomStarSubst ::
    foreach (c :: Nat) (s :: U) (a :: U) ->
    ParNomStar sig s s' ->
    ParNomStar sig a a' ->
    ParNomStar sig (substU c s a) (substU c s' a')
parNomStarSubst c s a ps pa = case starNomTarget s ps of
    Is s' -> starTrans (parNomStarSubstLeft c s a ps) (parNomStarSubstRight c s' a pa)

--------------------------------------------------------------------------------
-- Part 4: Single-step instantiation commutation
--------------------------------------------------------------------------------

-- | A coherent substitution commutes with retained term instantiation 'instTm'.
substInstTm ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (b :: Ty) (e :: Expr) ->
    substTy c (cohEvidence k0 e0) (instTm b e)
        :~: instTm (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (substE c (cohEvidence k0 e0) e)
substInstTm c k0 e0 b e =
    case substSubstTy Zero c LEZero (cohEvidence k0 e0) (Repl (reflect e) (RANom (CoRefl TMatchability)) e) b of
        Refl -> case substReflect c k0 e0 e of Refl -> Refl

-- | Any substitution commutes with nominal coercion instantiation 'instCo'.
substInstCo ::
    foreach (c :: Nat) (s :: Repl) (b :: Ty) (co :: Co) ->
    substTy c s (instCo b co)
        :~: instCo (substTy (Succ c) (shiftRepl Zero s) b) (substCo c s co)
substInstCo c s b co =
    substSubstTy Zero c LEZero s (Repl TMatchability (RANom co) (ETy TMatchability)) b

--------------------------------------------------------------------------------
-- Part 5: Closing substitutions and simultaneous erasure commutation
--------------------------------------------------------------------------------

-- | One coherent replacement item of a closing substitution.
data CloseItem = MkCloseItem RArg Expr

-- | Replacement triple carried by a 'CloseItem'.
closeItemRepl :: CloseItem -> Repl
closeItemRepl (MkCloseItem k0 e0) = cohEvidence k0 e0

-- | Erased term carried by a 'CloseItem'.
eraseCloseItem :: CloseItem -> U
eraseCloseItem (MkCloseItem _ e0) = eraseE e0

-- | Erase each item of a closing substitution.
eraseCloseSub :: List CloseItem -> List U
eraseCloseSub [] = []
eraseCloseSub (item : rest) = eraseCloseItem item : eraseCloseSub rest

-- | Shift a kind @n@ times at cutoff @c@.
shiftKindNAt :: Nat -> Nat -> Kind -> Kind
shiftKindNAt _ Zero k = k
shiftKindNAt c (Succ n) k = shiftKind c (shiftKindNAt c n k)

-- | Shift a type @n@ times at cutoff @c@.
shiftTyNAt :: Nat -> Nat -> Ty -> Ty
shiftTyNAt _ Zero t = t
shiftTyNAt c (Succ n) t = shiftTy c (shiftTyNAt c n t)

-- | Shift a type list @n@ times at cutoff @c@.
shiftTysNAt :: Nat -> Nat -> List Ty -> List Ty
shiftTysNAt _ _ [] = []
shiftTysNAt c n (t : ts) = shiftTyNAt c n t : shiftTysNAt c n ts

-- | Shift an expression @n@ times at cutoff @c@.
shiftENAt :: Nat -> Nat -> Expr -> Expr
shiftENAt _ Zero e = e
shiftENAt c (Succ n) e = shiftE c (shiftENAt c n e)

-- | Shift an expression list @n@ times at cutoff @c@.
shiftEsNAt :: Nat -> Nat -> List Expr -> List Expr
shiftEsNAt _ _ [] = []
shiftEsNAt c n (e : es) = shiftENAt c n e : shiftEsNAt c n es

-- | Shift a nominal coercion @n@ times at cutoff @c@.
shiftCoNAt :: Nat -> Nat -> Co -> Co
shiftCoNAt _ Zero co = co
shiftCoNAt c (Succ n) co = shiftCo c (shiftCoNAt c n co)

-- | Shift a representational coercion @n@ times at cutoff @c@.
shiftRCoNAt :: Nat -> Nat -> RCo -> RCo
shiftRCoNAt _ Zero r = r
shiftRCoNAt c (Succ n) r = shiftRCo c (shiftRCoNAt c n r)

-- | Apply a closing substitution @sl@ into a target context of length @n@ under @c@ binders to a kind.
actKindAt :: Nat -> Nat -> List CloseItem -> Kind -> Kind
actKindAt n c [] k = shiftKindNAt c n k
actKindAt n c (item : rest) k = substKind c (shiftReplN c (closeItemRepl item)) (actKindAt n (Succ c) rest k)

-- | Apply a closing substitution @sl@ into a target context of length @n@ under @c@ binders to a type.
actTyAt :: Nat -> Nat -> List CloseItem -> Ty -> Ty
actTyAt n c [] t = shiftTyNAt c n t
actTyAt n c (item : rest) t = substTy c (shiftReplN c (closeItemRepl item)) (actTyAt n (Succ c) rest t)

-- | List form of 'actTyAt'.
actTysAt :: Nat -> Nat -> List CloseItem -> List Ty -> List Ty
actTysAt _ _ _ [] = []
actTysAt n c sl (t : ts) = actTyAt n c sl t : actTysAt n c sl ts

-- | Apply a closing substitution @sl@ into a target context of length @n@ under @c@ binders to an expression.
actEAt :: Nat -> Nat -> List CloseItem -> Expr -> Expr
actEAt n c [] e = shiftENAt c n e
actEAt n c (item : rest) e = substE c (shiftReplN c (closeItemRepl item)) (actEAt n (Succ c) rest e)

-- | List form of 'actEAt'.
actEsAt :: Nat -> Nat -> List CloseItem -> List Expr -> List Expr
actEsAt _ _ _ [] = []
actEsAt n c sl (e : es) = actEAt n c sl e : actEsAt n c sl es

-- | Apply a closing substitution @sl@ into a target context of length @n@ under @c@ binders to a nominal coercion.
actCoAt :: Nat -> Nat -> List CloseItem -> Co -> Co
actCoAt n c [] co = shiftCoNAt c n co
actCoAt n c (item : rest) co = substCo c (shiftReplN c (closeItemRepl item)) (actCoAt n (Succ c) rest co)

-- | Apply a closing substitution @sl@ into a target context of length @n@ under @c@ binders to a representational coercion.
actRCoAt :: Nat -> Nat -> List CloseItem -> RCo -> RCo
actRCoAt n c [] r = shiftRCoNAt c n r
actRCoAt n c (item : rest) r = substRCo c (shiftReplN c (closeItemRepl item)) (actRCoAt n (Succ c) rest r)

-- | Apply an erased closing substitution @us@ into a target context of length @n@ under @c@ binders.
actUAt :: Nat -> Nat -> List U -> U -> U
actUAt n c [] u = shiftUN c n u
actUAt n c (s : rest) u = substU c (shiftUN Zero c s) (actUAt n (Succ c) rest u)

-- | Erasure commutes with 'shiftTyNAt'.
eraseShiftTyNAt :: foreach (c :: Nat) (n :: Nat) (t :: Ty) -> eraseTy (shiftTyNAt c n t) :~: shiftUN c n (eraseTy t)
eraseShiftTyNAt _ Zero _ = Refl
eraseShiftTyNAt c (Succ n) t = case eraseShiftTy c (shiftTyNAt c n t) of
    Refl -> case eraseShiftTyNAt c n t of Refl -> Refl

-- | Erasure commutes with 'shiftENAt'.
eraseShiftENAt :: foreach (c :: Nat) (n :: Nat) (e :: Expr) -> eraseE (shiftENAt c n e) :~: shiftUN c n (eraseE e)
eraseShiftENAt _ Zero _ = Refl
eraseShiftENAt c (Succ n) e = case eraseShiftE c (shiftENAt c n e) of
    Refl -> case eraseShiftENAt c n e of Refl -> Refl

-- | Erasure commutes with 'shiftEN'.
eraseShiftEN :: foreach (n :: Nat) (e :: Expr) -> eraseE (shiftEN n e) :~: shiftUN Zero n (eraseE e)
eraseShiftEN Zero _ = Refl
eraseShiftEN (Succ n) e = case eraseShiftE Zero (shiftEN n e) of
    Refl -> case eraseShiftEN n e of Refl -> Refl

-- | Erasure commutes with 'actTyAt'.
eraseActTyAt ::
    foreach (n :: Nat) (c :: Nat) (sl :: List CloseItem) (t :: Ty) ->
    eraseTy (actTyAt n c sl t) :~: actUAt n c (eraseCloseSub sl) (eraseTy t)
eraseActTyAt n c [] t = eraseShiftTyNAt c n t
eraseActTyAt n c (MkCloseItem k0 e0 : rest) t =
    case shiftReplNCoh c k0 e0 of
        Refl -> case eraseSubstTy c (shiftEvidenceN c k0) (shiftEN c e0) (actTyAt n (Succ c) rest t) of
            Refl -> case eraseShiftEN c e0 of
                Refl -> case eraseActTyAt n (Succ c) rest t of Refl -> Refl

-- | Erasure commutes with 'actTysAt'.
eraseActTysAt ::
    foreach (n :: Nat) (c :: Nat) (sl :: List CloseItem) (ts :: List Ty) ->
    eraseTys (actTysAt n c sl ts) :~: mapActUAt n c (eraseCloseSub sl) (eraseTys ts)
eraseActTysAt _ _ _ [] = Refl
eraseActTysAt n c sl (t : ts) = case eraseActTyAt n c sl t of
    Refl -> case eraseActTysAt n c sl ts of Refl -> Refl

-- | Map 'actUAt' over a list of erased terms.
mapActUAt :: Nat -> Nat -> List U -> List U -> List U
mapActUAt _ _ _ [] = []
mapActUAt n c us (u : rest) = actUAt n c us u : mapActUAt n c us rest

-- | Erasure commutes with 'actEAt'.
eraseActEAt ::
    foreach (n :: Nat) (c :: Nat) (sl :: List CloseItem) (e :: Expr) ->
    eraseE (actEAt n c sl e) :~: actUAt n c (eraseCloseSub sl) (eraseE e)
eraseActEAt n c [] e = eraseShiftENAt c n e
eraseActEAt n c (MkCloseItem k0 e0 : rest) e =
    case shiftReplNCoh c k0 e0 of
        Refl -> case eraseSubstE c (shiftEvidenceN c k0) (shiftEN c e0) (actEAt n (Succ c) rest e) of
            Refl -> case eraseShiftEN c e0 of
                Refl -> case eraseActEAt n (Succ c) rest e of Refl -> Refl

-- | Erasure commutes with 'actEsAt'.
eraseActEsAt ::
    foreach (n :: Nat) (c :: Nat) (sl :: List CloseItem) (es :: List Expr) ->
    eraseEs (actEsAt n c sl es) :~: mapActUAt n c (eraseCloseSub sl) (eraseEs es)
eraseActEsAt _ _ _ [] = Refl
eraseActEsAt n c sl (e : es) = case eraseActEAt n c sl e of
    Refl -> case eraseActEsAt n c sl es of Refl -> Refl

-- | Lift 'JoinNom' under 'shiftUN'.
joinNomShiftUN :: foreach (c :: Nat) (k :: Nat) (a :: U) (b :: U) -> JoinNom sig a b -> JoinNom sig (shiftUN c k a) (shiftUN c k b)
joinNomShiftUN _ Zero _ _ jab = jab
joinNomShiftUN c (Succ k) a b jab =
    joinNomShift c (shiftUN c k a) (shiftUN c k b) (joinNomShiftUN c k a b jab)

-- | Simultaneous nominal joinability through 'actUAt'.
joinNomActU ::
    foreach (n :: Nat) (c :: Nat) (us :: List U) (vs :: List U) (a :: U) (b :: U) ->
    All2 (JoinNom sig) us vs ->
    JoinNom sig a b ->
    JoinNom sig (actUAt n c us a) (actUAt n c vs b)
joinNomActU n c [] [] a b ANil2 jab = joinNomShiftUN c n a b jab
joinNomActU n c (u : us) (v : vs) a b (ACons2 ju jus) jab =
    joinNomSubst2
        c
        (shiftUN Zero c u)
        (shiftUN Zero c v)
        (actUAt n (Succ c) us a)
        (actUAt n (Succ c) vs b)
        (joinNomShiftUN Zero c u v ju)
        (joinNomActU n (Succ c) us vs a b jus jab)

-- | Shift a 'shiftTyNAt' through 'instTm' at cutoff @c@.
shiftInstTmAt ::
    foreach (c :: Nat) (n :: Nat) (b :: Ty) (e :: Expr) ->
    shiftTyNAt c n (instTm b e) :~: instTm (shiftTyNAt (Succ c) n b) (shiftENAt c n e)
shiftInstTmAt _ Zero _ _ = Refl
shiftInstTmAt c (Succ n) b e =
    case shiftInstTmAt c n b e of
        Refl -> case shiftInstTy Zero c LEZero (Repl (reflect (shiftENAt c n e)) (RANom (CoRefl TMatchability)) (shiftENAt c n e)) (shiftTyNAt (Succ c) n b) of
            Refl -> case shiftReflect c (shiftENAt c n e) of Refl -> Refl

-- | Shift a 'shiftTyNAt' through 'instCo' at cutoff @c@.
shiftInstCoAt ::
    foreach (c :: Nat) (n :: Nat) (b :: Ty) (co :: Co) ->
    shiftTyNAt c n (instCo b co) :~: instCo (shiftTyNAt (Succ c) n b) (shiftCoNAt c n co)
shiftInstCoAt _ Zero _ _ = Refl
shiftInstCoAt c (Succ n) b co =
    case shiftInstCoAt c n b co of
        Refl -> shiftInstTy Zero c LEZero (Repl TMatchability (RANom (shiftCoNAt c n co)) (ETy TMatchability)) (shiftTyNAt (Succ c) n b)

-- | Commute 'actTyAt' past retained term instantiation 'instTm'.
actInstTm ::
    foreach (n :: Nat) (c :: Nat) (sl :: List CloseItem) (b :: Ty) (e :: Expr) ->
    actTyAt n c sl (instTm b e) :~: instTm (actTyAt n (Succ c) sl b) (actEAt n c sl e)
actInstTm n c [] b e = shiftInstTmAt c n b e
actInstTm n c (MkCloseItem k0 e0 : rest) b e =
    case actInstTm n (Succ c) rest b e of
        Refl -> case shiftReplNCoh c k0 e0 of
            Refl -> substInstTm c (shiftEvidenceN c k0) (shiftEN c e0) (actTyAt n (Succ (Succ c)) rest b) (actEAt n (Succ c) rest e)

-- | Commute 'actTyAt' past nominal coercion instantiation 'instCo'.
actInstCo ::
    foreach (n :: Nat) (c :: Nat) (sl :: List CloseItem) (b :: Ty) (co :: Co) ->
    actTyAt n c sl (instCo b co) :~: instCo (actTyAt n (Succ c) sl b) (actCoAt n c sl co)
actInstCo n c [] b co = shiftInstCoAt c n b co
actInstCo n c (item : rest) b co =
    case actInstCo n (Succ c) rest b co of
        Refl -> substInstCo c (shiftReplN c (closeItemRepl item)) (actTyAt n (Succ (Succ c)) rest b) (actCoAt n (Succ c) rest co)
