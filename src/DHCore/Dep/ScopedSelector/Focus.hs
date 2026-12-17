{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Follow one demanded existential field through every evaluation context
from "DHCore.Dep.ScopedSelector.Occurrence", including cast-headed consumers,
retained matches, and strict constructor fields preceded by silent casts.
-}
module DHCore.Dep.ScopedSelector.Focus (
    FieldPath (..),
    fillField (..),
    FieldReady (..),
    Context (..),
    fill (..),
    CtxReady (..),
    runtimeFieldAtAt (..),
    runtimeFieldAt (..),
    runtimeAtAt (..),
    runtimeAt (..),
    dropBindersAt (..),
    dropBindersListAt (..),
    dropBindersLit,
    dropBindersIntAdd,
    dropBindersPrimOp1,
    dropBindersPrimOp2,
    dropBindersApp,
    dropBindersUnbox,
    dropBindersCoApp,
    dropBindersCase,
    dropBindersCaseR,
    dropBindersCaseLit,
    dropBindersCon,
    dropBindersListCons,
    dropBindersListNil,
    openFieldPathAt (..),
    openContextAt (..),
    openFocusAt,
    openFieldReadyAt,
    openCtxReadyAt,
    runtimeStep,
    initialRuntime,
    FieldTyped (..),
    fieldTyping,
    eraseFieldCtx (..),
    eraseCtx (..),
    eraseFillField,
    eraseFill,
    preserveStepsOpen,
    LiftedStep (..),
    liftStepsOpen,
    FromActive (..),
    fromActiveContext,
    observedSteps,
    FocusCursor (..),
    EnteredFocus (..),
    fromActive,
    AdvancedFocus (..),
    advance,
    AdvancedFocusSteps (..),
    advanceSteps,
    ReleasedFocus (..),
    finish,
    stripLitCasts,
    StrippedLit (..),
) where

import DHCore.Arith (LE (..), invLESucc, leSuccR, leTrans, ltLeTrans, plusAssoc, plusComm, plusSucc)
import DHCore.Dep.Complete (NonPrimHead (..), rClosedPrimEq, rClosedPrimNotHead)
import DHCore.Dep.Context (Insert (InsZ), NoCoer (..), noSizeSubLookup)
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Lemmas (shiftSubstE)
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Par (ParNom (..), stepParNom)
import DHCore.Dep.Preserve (preserve, preserveOpen)
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.Preserve.Package (pushedPackageTyping)
import DHCore.Dep.Prim (Signed)
import DHCore.Dep.Reflect (shiftCohRepl)
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.ScopedSelector.Occurrence (Active (..), Edge (..), Field (..))
import DHCore.Dep.ScopedSelector.OpenReflect (OpenCtx (..), OpenStrippedLit (..), extendSizeCtx, openNoCoer, stripLitCastsOpenCtx)
import DHCore.Dep.ScopedSelector.Release (OpenAt (..), OpenExprAt, OpenedExpr (..), applyOpen, openUnder)
import DHCore.Dep.Sig (Is (..), lookupVal, slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), under)
import DHCore.Dep.Syntax hiding (RCoApp)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (algConsVal, stepWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starSnoc, starTrans)
import Data.Type.Equality (sym, (:~:) (Refl))
import GHC.List (List)

{- Note [Exhaustive lexical focus via typed step lifting]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Erased existentials ('TExists', 'EPack', 'EUnpackCase') extend the Pico
(Eisenberg 2016, PhD thesis, Ch. 5; arXiv:1610.07978) and System DC
(Weirich et al. 2017, ICFP; DOI: 10.1145/3110275) core calculus with lazy
package opening while preserving the System DC type-erasure contract
('DHCore.Dep.EraseThm').

'Occurrence.active' lifts every runtime demand path into one of the 17
source evaluation edges (including nominal and representational casts,
retained matches, nested package cases, and strict constructor fields
preceded by literal-erasing expressions).

'FocusCursor' mirrors those 17 contexts in a first-order 'Context'
datatype so 'fill' and 'runtimeAt' reduce in types. While the active
occurrence steps from @orig@ to @cur@, 'advance' updates only the active
position in 'runtimeAt', leaving every inactive sibling copy untouched at
@orig@.

Once @cur@ reaches a checked 'PackedWitness' @terminal@, 'finish' opens
the entire body with the authenticated witness @w@ and suspended field
@old = EObservedField schema orig terminal@, then lifts the typed steps
@StepsTo sig old (EObservedField schema terminal terminal)@ through the
opened 'Context'. For strict constructor fields whose preceding primitive
fields carry silent casts, 'stripLitCasts' drops those casts first via
'PrimFieldReduction' ('FieldReduces' and 'FieldDropsCast'). Preservation
('preserveStar') then types the final closed expression uniformly across
all 17 contexts while preserving the exact runtime term @runtimeAt orig q (eraseTerm terminal)@.
-}

-- | First-order position of a demanded strict field inside a constructor argument list.
data FieldPath
    = FHere (List Expr)
    | FAfterPrim Expr FieldPath
    | FAfterLazy Expr FieldPath
    | FAfterErased FieldPath

-- | Plug an expression into the selected strict constructor slot.
fillField :: FieldPath -> Expr -> List Expr
fillField (FHere rest) h = h : rest
fillField (FAfterPrim x fp) h = x : fillField fp h
fillField (FAfterLazy x fp) h = x : fillField fp h
fillField (FAfterErased fp) h = fillField fp h

-- | Proof that a 'FieldPath' aligns with @ord@ and every preceding strict field erases to a literal.
data FieldReady (ord :: List SlotTag) (fp :: FieldPath) where
    FRHere :: FieldReady (TagPrim : ord) (FHere rest)
    FRAfterPrim :: eraseTerm x :~: RLit l -> FieldReady ord fp -> FieldReady (TagPrim : ord) (FAfterPrim x fp)
    FRAfterLazy :: LazySlot t -> FieldReady ord fp -> FieldReady (t : ord) (FAfterLazy x fp)
    FRAfterErased :: ErasedSlot t -> FieldReady ord fp -> FieldReady (t : ord) (FAfterErased fp)

-- | First-order representation of all 17 source evaluation contexts from 'Occurrence.Edge'.
data Context
    = Hole
    | CtxIntAddLeft IntWidth Context Expr
    | CtxIntAddRight IntWidth Expr Context
    | CtxPrimOp1Arg IntWidth PrimOp1 Context
    | CtxPrimOp2Left IntWidth PrimOp2 Context Expr
    | CtxPrimOp2Right IntWidth PrimOp2 Expr Context
    | Fun Context Expr
    | CtxTApp Context Ty
    | CtxCoApp Context Co
    | CtxCoAppR Context RCo
    | CtxSizeOrdApp Context SizeOrdEv
    | CtxSizeSubApp Context SizeSubEv
    | CtxForce Ty SizeOrdEv Context
    | Cast Context Co
    | CastR Context RCo
    | SubMult Context SubMultCo
    | CoerceSize Context SizeSubEv
    | CloseCo CloseCoTarget Context
    | Pack Ty Ty Context
    | PrivateField Ty Expr Context
    | ObservedField Ty Context Expr
    | ObservedCase Ty Expr Context Ty (List Expr)
    | UnpackNested Ty Context Ty (List Expr)
    | UnpackCase Ty Context Ty (List Expr)
    | Match Context Ty Expr Expr
    | Solo Context Expr
    | UTuple Context Ty Expr
    | USum Context Ty (List Expr)
    | CaseLit Context Ty (List PrimLit) (List Expr) Expr
    | Case Ty Context Ty (List Expr)
    | CaseR Ty Ty Context Co Ty (List Expr)
    | ConField Nat Nat (List Ty) (List SlotTag) (List Ty) (List RArg) FieldPath Context

-- | Plug an expression into the unique active focus of a 'Context'.
fill :: Context -> Expr -> Expr
fill Hole e = e
fill (CtxIntAddLeft w q b) e = EIntAdd w (fill q e) b
fill (CtxIntAddRight w a q) e = EIntAdd w a (fill q e)
fill (CtxPrimOp1Arg w op q) e = EPrimOp1 w op (fill q e)
fill (CtxPrimOp2Left w op q b) e = EPrimOp2 w op (fill q e) b
fill (CtxPrimOp2Right w op a q) e = EPrimOp2 w op a (fill q e)
fill (Fun q arg) e = EApp (fill q e) arg
fill (Solo q arg) e = ECaseSolo (fill q e) arg
fill (UTuple q r arm) e = ECaseUTuple (fill q e) r arm
fill (USum q r arms) e = ECaseUSum (fill q e) r arms
fill (CtxTApp q t) e = ETApp (fill q e) t
fill (CtxCoApp q co) e = ECoApp (fill q e) co
fill (CtxCoAppR q rco) e = ECoAppR (fill q e) rco
fill (CtxSizeOrdApp q ev) e = ESizeOrdApp (fill q e) ev
fill (CtxSizeSubApp q ev) e = ESizeSubApp (fill q e) ev
fill (CtxForce j ev q) e = EForce j ev (fill q e)
fill (Cast q co) e = ECast (fill q e) co
fill (CastR q rco) e = ECastR (fill q e) rco
fill (SubMult q sc) e = ESubMult (fill q e) sc
fill (CoerceSize q sc) e = ECoerceSize (fill q e) sc
fill (CloseCo tgt q) e = ECloseCo tgt (fill q (shiftE Zero e))
fill (Pack s w q) e = EPack s w (fill q e)
fill (PrivateField s orig q) e = EPrivateField s orig (fill q e)
fill (ObservedField s q end) e = EObservedField s (fill q e) end
fill (ObservedCase s orig q r arms) e = EObservedCase s orig (fill q e) r arms
fill (UnpackNested s q r arms) e = EUnpackNested s (fill q e) r arms
fill (UnpackCase s q r arms) e = EUnpackCase s (fill q e) r arms
fill (Match q r m u) e = ECaseMatch (fill q e) r m u
fill (CaseLit q r ks arms def) e = ECaseLit (fill q e) r ks arms def
fill (Case qm q r arms) e = ECase qm (fill q e) r arms
fill (CaseR qm i q co r arms) e = ECaseR qm i (fill q e) co r arms
fill (ConField d j ts ord xs ks fp q) e = ECon d j ts ord xs ks (fillField fp (fill q e))

-- | Proof that every 'ConField' node inside a 'Context' satisfies 'FieldReady'.
data CtxReady (q :: Context) where
    CRHole :: CtxReady Hole
    CRIntAddLeft :: CtxReady q -> CtxReady (CtxIntAddLeft w q b)
    CRIntAddRight :: Is (n :: Signed) -> eraseTerm a :~: RLit (LInt n) -> CtxReady q -> CtxReady (CtxIntAddRight w a q)
    CRPrimOp1Arg :: CtxReady q -> CtxReady (CtxPrimOp1Arg w op q)
    CRPrimOp2Left :: CtxReady q -> CtxReady (CtxPrimOp2Left w op q b)
    CRPrimOp2Right :: Is (l :: PrimLit) -> eraseTerm a :~: RLit l -> CtxReady q -> CtxReady (CtxPrimOp2Right w op a q)
    CRFun :: CtxReady q -> CtxReady (Fun q arg)
    CRTApp :: CtxReady q -> CtxReady (CtxTApp q t)
    CRCoApp :: CtxReady q -> CtxReady (CtxCoApp q co)
    CRCoAppR :: CtxReady q -> CtxReady (CtxCoAppR q rco)
    CRSizeOrdApp :: CtxReady q -> CtxReady (CtxSizeOrdApp q ev)
    CRSizeSubApp :: CtxReady q -> CtxReady (CtxSizeSubApp q ev)
    CRForce :: CtxReady q -> CtxReady (CtxForce j ev q)
    CRCast :: CtxReady q -> CtxReady (Cast q co)
    CRCastR :: CtxReady q -> CtxReady (CastR q rco)
    CRSubMult :: CtxReady q -> CtxReady (SubMult q sc)
    CRCoerceSize :: CtxReady q -> CtxReady (CoerceSize q sc)
    CRCloseCo :: CtxReady q -> CtxReady (CloseCo tgt q)
    CRPack :: CtxReady q -> CtxReady (Pack s w q)
    CRPrivateField :: CtxReady q -> CtxReady (PrivateField s orig q)
    CRObservedField :: CtxReady q -> CtxReady (ObservedField s q end)
    CRObservedCase :: CtxReady q -> CtxReady (ObservedCase s orig q r arms)
    CRUnpackNested :: CtxReady q -> CtxReady (UnpackNested s q r arms)
    CRUnpackCase :: CtxReady q -> CtxReady (UnpackCase s q r arms)
    CRMatch :: CtxReady q -> CtxReady (Match q r m u)
    CRCaseLit :: CtxReady q -> CtxReady (CaseLit q r ks arms def)
    CRCase :: CtxReady q -> CtxReady (Case qm q r arms)
    CRCaseR :: CtxReady q -> CtxReady (CaseR qm i q co r arms)
    CRConField :: FieldReady ord fp -> CtxReady q -> CtxReady (ConField d j ts ord xs ks fp q)
    CRSolo :: CtxReady q -> CtxReady (Solo q arg)
    CRUTuple :: CtxReady q -> CtxReady (UTuple q r arm)
    CRUSum :: CtxReady q -> CtxReady (USum q r arms)

-- | Drop @k@ erased binders at de Bruijn depth @d@ by substituting 'RAbsurd'.
dropBindersAt :: Nat -> Nat -> RTerm -> RTerm
dropBindersAt _ Zero r = r
dropBindersAt d (Succ k) r = dropBindersAt d k (substRTerm d RAbsurd r)

-- | Drop @k@ erased binders across a list of runtime terms.
dropBindersListAt :: Nat -> Nat -> List RTerm -> List RTerm
dropBindersListAt _ Zero rs = rs
dropBindersListAt d (Succ k) rs = dropBindersListAt d k (substRTerms d RAbsurd rs)

dropBindersLit :: foreach (d :: Nat) (k :: Nat) (l :: PrimLit) -> dropBindersAt d k (RLit l) :~: RLit l
dropBindersLit _ Zero _ = Refl
dropBindersLit d (Succ k) l = dropBindersLit d k l

litValOf :: foreach (r :: RTerm) -> r :~: RLit l -> Is l
litValOf (RLit l) Refl = Is l

dropBindersIntAdd ::
    foreach (d :: Nat) (k :: Nat) (w :: IntWidth) (a :: RTerm) (b :: RTerm) ->
    dropBindersAt d k (RIntAdd w a b) :~: RIntAdd w (dropBindersAt d k a) (dropBindersAt d k b)
dropBindersIntAdd _ Zero _ _ _ = Refl
dropBindersIntAdd d (Succ k) w a b = dropBindersIntAdd d k w (substRTerm d RAbsurd a) (substRTerm d RAbsurd b)

dropBindersPrimOp1 ::
    foreach (d :: Nat) (k :: Nat) (w :: IntWidth) (op :: PrimOp1) (a :: RTerm) ->
    dropBindersAt d k (RPrimOp1 w op a) :~: RPrimOp1 w op (dropBindersAt d k a)
dropBindersPrimOp1 _ Zero _ _ _ = Refl
dropBindersPrimOp1 d (Succ k) w op a = dropBindersPrimOp1 d k w op (substRTerm d RAbsurd a)

dropBindersPrimOp2 ::
    foreach (d :: Nat) (k :: Nat) (w :: IntWidth) (op :: PrimOp2) (a :: RTerm) (b :: RTerm) ->
    dropBindersAt d k (RPrimOp2 w op a b) :~: RPrimOp2 w op (dropBindersAt d k a) (dropBindersAt d k b)
dropBindersPrimOp2 _ Zero _ _ _ _ = Refl
dropBindersPrimOp2 d (Succ k) w op a b = dropBindersPrimOp2 d k w op (substRTerm d RAbsurd a) (substRTerm d RAbsurd b)

dropBindersApp ::
    foreach (d :: Nat) (k :: Nat) (f :: RTerm) (a :: RTerm) ->
    dropBindersAt d k (RApp f a) :~: RApp (dropBindersAt d k f) (dropBindersAt d k a)
dropBindersApp _ Zero _ _ = Refl
dropBindersApp d (Succ k) f a = dropBindersApp d k (substRTerm d RAbsurd f) (substRTerm d RAbsurd a)

dropBindersUnbox ::
    foreach (d :: Nat) (k :: Nat) (f :: RTerm) ->
    dropBindersAt d k (RUnbox f) :~: RUnbox (dropBindersAt d k f)
dropBindersUnbox _ Zero _ = Refl
dropBindersUnbox d (Succ k) f = dropBindersUnbox d k (substRTerm d RAbsurd f)

dropBindersCoApp ::
    foreach (d :: Nat) (k :: Nat) (f :: RTerm) ->
    dropBindersAt d k (RCoApp f) :~: RCoApp (dropBindersAt d k f)
dropBindersCoApp _ Zero _ = Refl
dropBindersCoApp d (Succ k) f = dropBindersCoApp d k (substRTerm d RAbsurd f)

dropBindersCase ::
    foreach (d :: Nat) (k :: Nat) (s :: RTerm) (as :: List RTerm) ->
    dropBindersAt d k (RCase s as) :~: RCase (dropBindersAt d k s) (dropBindersListAt d k as)
dropBindersCase _ Zero _ _ = Refl
dropBindersCase d (Succ k) s as = dropBindersCase d k (substRTerm d RAbsurd s) (substRTerms d RAbsurd as)

dropBindersCaseR ::
    foreach (d :: Nat) (k :: Nat) (s :: RTerm) (as :: List RTerm) ->
    dropBindersAt d k (RCaseR s as) :~: RCaseR (dropBindersAt d k s) (dropBindersListAt d k as)
dropBindersCaseR _ Zero _ _ = Refl
dropBindersCaseR d (Succ k) s as = dropBindersCaseR d k (substRTerm d RAbsurd s) (substRTerms d RAbsurd as)

dropBindersCaseLit ::
    foreach (d :: Nat) (k :: Nat) (s :: RTerm) (ks :: List PrimLit) (as :: List RTerm) (def :: RTerm) ->
    dropBindersAt d k (RCaseLit s ks as def)
        :~: RCaseLit (dropBindersAt d k s) ks (dropBindersListAt (Succ d) k as) (dropBindersAt (Succ d) k def)
dropBindersCaseLit _ Zero _ _ _ _ = Refl
dropBindersCaseLit d (Succ k) s ks as def =
    dropBindersCaseLit d k (substRTerm d RAbsurd s) ks (substRTerms (Succ d) RAbsurd as) (substRTerm (Succ d) RAbsurd def)

dropBindersCon ::
    foreach (d :: Nat) (k :: Nat) (dc :: Nat) (j :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    dropBindersAt d k (RCon dc j ord es) :~: RCon dc j ord (dropBindersListAt d k es)
dropBindersCon _ Zero _ _ _ _ = Refl
dropBindersCon d (Succ k) dc j ord es = dropBindersCon d k dc j ord (substRTerms d RAbsurd es)

dropBindersListCons ::
    foreach (d :: Nat) (k :: Nat) (x :: RTerm) (xs :: List RTerm) ->
    dropBindersListAt d k (x : xs) :~: (dropBindersAt d k x : dropBindersListAt d k xs)
dropBindersListCons _ Zero _ _ = Refl
dropBindersListCons d (Succ k) x xs = dropBindersListCons d k (substRTerm d RAbsurd x) (substRTerms d RAbsurd xs)

dropBindersListNil :: foreach (d :: Nat) (k :: Nat) -> dropBindersListAt d k [] :~: []
dropBindersListNil _ Zero = Refl
dropBindersListNil d (Succ k) = dropBindersListNil d k

-- | Close an inactive runtime expression using the original package @p@.
type CloseSibling p r = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd r)

-- | Close a list of inactive runtime expressions using the original package @p@.
type CloseSiblings p rs = substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd rs)

-- | Runtime constructor arguments beneath @k@ erased size binders with @h@ at the active strict slot and inactive copies at @p@.
runtimeFieldAtAt :: Nat -> Expr -> FieldPath -> RTerm -> List RTerm
runtimeFieldAtAt k p (FHere rest) h = h : substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (dropBindersListAt Zero k (eraseTerms rest)))
runtimeFieldAtAt k p (FAfterPrim x fp) h = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm x))) : runtimeFieldAtAt k p fp h
runtimeFieldAtAt k p (FAfterLazy x fp) h = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm x))) : runtimeFieldAtAt k p fp h
runtimeFieldAtAt k p (FAfterErased fp) h = runtimeFieldAtAt k p fp h

-- | Runtime constructor arguments with @h@ at the active strict slot and inactive copies at @p@.
runtimeFieldAt :: Expr -> FieldPath -> RTerm -> List RTerm
runtimeFieldAt p fp h = runtimeFieldAtAt Zero p fp h

-- | Runtime term beneath @k@ erased size binders with @h@ at the active focus and every inactive sibling at @p@.
runtimeAtAt :: Nat -> Expr -> Context -> RTerm -> RTerm
runtimeAtAt _ _ Hole h = h
runtimeAtAt k p (CtxIntAddLeft w q b) h =
    RIntAdd w (runtimeAtAt k p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm b))))
runtimeAtAt k p (CtxIntAddRight w a q) h =
    RIntAdd w (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm a)))) (runtimeAtAt k p q h)
runtimeAtAt k p (CtxPrimOp1Arg w op q) h = RPrimOp1 w op (runtimeAtAt k p q h)
runtimeAtAt k p (CtxPrimOp2Left w op q b) h =
    RPrimOp2 w op (runtimeAtAt k p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm b))))
runtimeAtAt k p (CtxPrimOp2Right w op a q) h =
    RPrimOp2 w op (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm a)))) (runtimeAtAt k p q h)
runtimeAtAt k p (Fun q arg) h = RApp (runtimeAtAt k p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm arg))))
runtimeAtAt k p (Solo q arg) h = RApp (runtimeAtAt k p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm arg))))
runtimeAtAt k p (UTuple q _ arm) h = RApp (runtimeAtAt k p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm arm))))
runtimeAtAt k p (USum q _ arms) h = RCase (runtimeAtAt k p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (dropBindersListAt Zero k (eraseTerms arms))))
runtimeAtAt k p (CtxTApp q _) h = RUnbox (runtimeAtAt k p q h)
runtimeAtAt k p (CtxCoApp q _) h = RCoApp (runtimeAtAt k p q h)
runtimeAtAt k p (CtxCoAppR q _) h = RCoApp (runtimeAtAt k p q h)
runtimeAtAt k p (CtxSizeOrdApp q _) h = RCoApp (runtimeAtAt k p q h)
runtimeAtAt k p (CtxSizeSubApp q _) h = RCoApp (runtimeAtAt k p q h)
runtimeAtAt k p (CtxForce _ _ q) h = RCoApp (RUnbox (RUnbox (runtimeAtAt k p q h)))
runtimeAtAt k p (Cast q _) h = runtimeAtAt k p q h
runtimeAtAt k p (CastR q _) h = runtimeAtAt k p q h
runtimeAtAt k p (SubMult q _) h = runtimeAtAt k p q h
runtimeAtAt k p (CoerceSize q _) h = runtimeAtAt k p q h
runtimeAtAt k p (CloseCo _ q) h = runtimeAtAt (Succ k) p q h
runtimeAtAt k p (Pack _ _ q) h = runtimeAtAt k p q h
runtimeAtAt k p (PrivateField _ _ q) h = runtimeAtAt k p q h
runtimeAtAt k p (ObservedField _ q _) h = runtimeAtAt k p q h
runtimeAtAt k p (ObservedCase _ orig q _ arms) h =
    RCase (runtimeAtAt k p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (dropBindersListAt Zero k (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))))))
runtimeAtAt k p (UnpackNested _ q _ arms) h =
    RCase (runtimeAtAt k p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (dropBindersListAt Zero k (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))))))
runtimeAtAt k p (UnpackCase _ q _ arms) h =
    RCase (runtimeAtAt k p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (dropBindersListAt Zero k (substRTerms Zero RAbsurd (eraseTerms arms)))))
runtimeAtAt k p (Match q _ m u) h =
    RCase (runtimeAtAt k p q h) (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm m))) : substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (dropBindersAt Zero k (eraseTerm u))) : [])
runtimeAtAt k p (CaseLit q _ ks arms def) h =
    RCaseLit
        (runtimeAtAt k p q h)
        ks
        (substRTerms (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerms (Succ (Succ Zero)) RAbsurd (dropBindersListAt (Succ Zero) k (eraseTerms arms))))
        (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerm (Succ (Succ Zero)) RAbsurd (dropBindersAt (Succ Zero) k (eraseTerm def))))
runtimeAtAt k p (Case _ q _ arms) h = RCase (runtimeAtAt k p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (dropBindersListAt Zero k (eraseTerms arms))))
runtimeAtAt k p (CaseR _ _ q _ _ arms) h = RCaseR (runtimeAtAt k p q h) (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd (dropBindersListAt Zero k (eraseTerms arms))))
runtimeAtAt k p (ConField d j _ ord _ _ fp q) h = RCon (Succ d) j ord (runtimeFieldAtAt k p fp (runtimeAtAt k p q h))

-- | Runtime term with @h@ at the active focus and every inactive sibling at @p@.
runtimeAt :: Expr -> Context -> RTerm -> RTerm
runtimeAt p q h = runtimeAtAt Zero p q h

-- | Lift a runtime step through a constructor field path beneath @k@ erased binders.
runtimeFieldStepAt ::
    foreach (k :: Nat) (p :: Expr) (ord :: List SlotTag) (fp :: FieldPath) ->
    FieldReady ord fp ->
    RStep x y ->
    FieldStep RLit RStep ord (runtimeFieldAtAt k p fp x) (runtimeFieldAtAt k p fp y)
runtimeFieldStepAt _ _ _ (FHere _) FRHere st = FieldHere st
runtimeFieldStepAt k p (_ : ord) (FAfterPrim x fp) (FRAfterPrim eq rest) st =
    case litValOf (eraseTerm x) eq of
        Is l -> case eq of
            Refl -> case dropBindersLit Zero k l of
                Refl -> FieldPastPrim (runtimeFieldStepAt k p ord fp rest st)
runtimeFieldStepAt k p (_ : ord) (FAfterLazy _ fp) (FRAfterLazy tag rest) st =
    FieldPastLazy tag (runtimeFieldStepAt k p ord fp rest st)
runtimeFieldStepAt k p (_ : ord) (FAfterErased fp) (FRAfterErased tag rest) st =
    FieldPastErased tag (runtimeFieldStepAt k p ord fp rest st)

-- | Lift a real runtime step at the unique active focus of any 'Context' beneath @k@ erased binders.
runtimeStepAt ::
    foreach (k :: Nat) (p :: Expr) (q :: Context) ->
    CtxReady q ->
    RStep x y ->
    RStep (runtimeAtAt k p q x) (runtimeAtAt k p q y)
runtimeStepAt _ _ Hole CRHole st = st
runtimeStepAt k p (CtxIntAddLeft _ q _) (CRIntAddLeft rq) st = RSIntAddLeft (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxIntAddRight _ _ q) (CRIntAddRight (Is n) Refl rq) st =
    case dropBindersLit Zero k (LInt n) of
        Refl -> RSIntAddRight (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxPrimOp1Arg _ _ q) (CRPrimOp1Arg rq) st = RSPrimOp1Arg (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxPrimOp2Left _ _ q _) (CRPrimOp2Left rq) st = RSPrimOp2Left (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxPrimOp2Right _ _ _ q) (CRPrimOp2Right (Is l) Refl rq) st =
    case dropBindersLit Zero k l of
        Refl -> RSPrimOp2Right (runtimeStepAt k p q rq st)
runtimeStepAt k p (Fun q _) (CRFun rq) st = RSAppL (runtimeStepAt k p q rq st)
runtimeStepAt k p (Solo q _) (CRSolo rq) st = RSAppL (runtimeStepAt k p q rq st)
runtimeStepAt k p (UTuple q _ _) (CRUTuple rq) st = RSAppL (runtimeStepAt k p q rq st)
runtimeStepAt k p (USum q _ _) (CRUSum rq) st = RSCaseScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxTApp q _) (CRTApp rq) st = RSUnboxCong (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxCoApp q _) (CRCoApp rq) st = RSCoAppCong (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxCoAppR q _) (CRCoAppR rq) st = RSCoAppCong (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxSizeOrdApp q _) (CRSizeOrdApp rq) st = RSCoAppCong (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxSizeSubApp q _) (CRSizeSubApp rq) st = RSCoAppCong (runtimeStepAt k p q rq st)
runtimeStepAt k p (CtxForce _ _ q) (CRForce rq) st = RSCoAppCong (RSUnboxCong (RSUnboxCong (runtimeStepAt k p q rq st)))
runtimeStepAt k p (Cast q _) (CRCast rq) st = runtimeStepAt k p q rq st
runtimeStepAt k p (CastR q _) (CRCastR rq) st = runtimeStepAt k p q rq st
runtimeStepAt k p (SubMult q _) (CRSubMult rq) st = runtimeStepAt k p q rq st
runtimeStepAt k p (CoerceSize q _) (CRCoerceSize rq) st = runtimeStepAt k p q rq st
runtimeStepAt k p (CloseCo _ q) (CRCloseCo rq) st = runtimeStepAt (Succ k) p q rq st
runtimeStepAt k p (Pack _ _ q) (CRPack rq) st = runtimeStepAt k p q rq st
runtimeStepAt k p (PrivateField _ _ q) (CRPrivateField rq) st = runtimeStepAt k p q rq st
runtimeStepAt k p (ObservedField _ q _) (CRObservedField rq) st = runtimeStepAt k p q rq st
runtimeStepAt k p (ObservedCase _ _ q _ _) (CRObservedCase rq) st = RSCaseScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (UnpackNested _ q _ _) (CRUnpackNested rq) st = RSCaseScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (UnpackCase _ q _ _) (CRUnpackCase rq) st = RSCaseScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (Match q _ _ _) (CRMatch rq) st = RSCaseScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (CaseLit q _ _ _ _) (CRCaseLit rq) st = RSCaseLitScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (Case _ q _ _) (CRCase rq) st = RSCaseScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (CaseR _ _ q _ _ _) (CRCaseR rq) st = RSCaseRScrut (runtimeStepAt k p q rq st)
runtimeStepAt k p (ConField _ _ _ ord _ _ fp q) (CRConField fr rq) st =
    RSConField (runtimeFieldStepAt k p ord fp fr (runtimeStepAt k p q rq st))

-- | Lift a real runtime step at the unique active focus of any 'Context'.
runtimeStep ::
    foreach (p :: Expr) (q :: Context) ->
    CtxReady q ->
    RStep x y ->
    RStep (runtimeAt p q x) (runtimeAt p q y)
runtimeStep = runtimeStepAt Zero

-- | Distribute 'CloseSibling' and 'dropBindersListAt' across 'eraseFieldCtx'.
closeSiblingEraseFieldCtxAt ::
    foreach (p :: Expr) (k :: Nat) (fp :: FieldPath) (h :: RTerm) ->
    CloseSiblings p (dropBindersListAt Zero k (eraseFieldCtx fp h))
        :~: runtimeFieldAtAt k p fp (CloseSibling p (dropBindersAt Zero k h))
closeSiblingEraseFieldCtxAt _ k (FHere rest) h = case dropBindersListCons Zero k h (eraseTerms rest) of Refl -> Refl
closeSiblingEraseFieldCtxAt p k (FAfterPrim x fp) h =
    case dropBindersListCons Zero k (eraseTerm x) (eraseFieldCtx fp h) of
        Refl -> case closeSiblingEraseFieldCtxAt p k fp h of Refl -> Refl
closeSiblingEraseFieldCtxAt p k (FAfterLazy x fp) h =
    case dropBindersListCons Zero k (eraseTerm x) (eraseFieldCtx fp h) of
        Refl -> case closeSiblingEraseFieldCtxAt p k fp h of Refl -> Refl
closeSiblingEraseFieldCtxAt p k (FAfterErased fp) h = closeSiblingEraseFieldCtxAt p k fp h

-- | Distribute 'CloseSibling' and 'dropBindersAt' across 'eraseCtx'.
closeSiblingEraseCtxAt ::
    foreach (p :: Expr) (k :: Nat) (q :: Context) (h :: RTerm) ->
    CloseSibling p (dropBindersAt Zero k (eraseCtx q h))
        :~: runtimeAtAt k p q (CloseSibling p (dropBindersAt Zero k h))
closeSiblingEraseCtxAt _ _ Hole _ = Refl
closeSiblingEraseCtxAt p k (CtxIntAddLeft w q b) h =
    case dropBindersIntAdd Zero k w (eraseCtx q h) (eraseTerm b) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxIntAddRight w a q) h =
    case dropBindersIntAdd Zero k w (eraseTerm a) (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxPrimOp1Arg w op q) h =
    case dropBindersPrimOp1 Zero k w op (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxPrimOp2Left w op q b) h =
    case dropBindersPrimOp2 Zero k w op (eraseCtx q h) (eraseTerm b) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxPrimOp2Right w op a q) h =
    case dropBindersPrimOp2 Zero k w op (eraseTerm a) (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (Fun q arg) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arg) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (Solo q arg) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arg) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (UTuple q _ arm) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arm) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (USum q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxTApp q _) h =
    case dropBindersUnbox Zero k (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxCoApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxCoAppR q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxSizeOrdApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxSizeSubApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CtxForce _ _ q) h =
    case dropBindersCoApp Zero k (RUnbox (RUnbox (eraseCtx q h))) of
        Refl -> case dropBindersUnbox Zero k (RUnbox (eraseCtx q h)) of
            Refl -> case dropBindersUnbox Zero k (eraseCtx q h) of
                Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (Cast q _) h = closeSiblingEraseCtxAt p k q h
closeSiblingEraseCtxAt p k (CastR q _) h = closeSiblingEraseCtxAt p k q h
closeSiblingEraseCtxAt p k (SubMult q _) h = closeSiblingEraseCtxAt p k q h
closeSiblingEraseCtxAt p k (CoerceSize q _) h = closeSiblingEraseCtxAt p k q h
closeSiblingEraseCtxAt p k (CloseCo _ q) h =
    case closeSiblingEraseCtxAt p (Succ k) q (shiftRTerm Zero h) of
        Refl -> case substShiftRTerm Zero RAbsurd h of Refl -> Refl
closeSiblingEraseCtxAt p k (Pack _ _ q) h = closeSiblingEraseCtxAt p k q h
closeSiblingEraseCtxAt p k (PrivateField _ _ q) h = closeSiblingEraseCtxAt p k q h
closeSiblingEraseCtxAt p k (ObservedField _ q _) h = closeSiblingEraseCtxAt p k q h
closeSiblingEraseCtxAt p k (ObservedCase _ orig q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (UnpackNested _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (UnpackCase _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero RAbsurd (eraseTerms arms)) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (Match q _ m u) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerm m : eraseTerm u : []) of
        Refl -> case dropBindersListCons Zero k (eraseTerm m) (eraseTerm u : []) of
            Refl -> case dropBindersListCons Zero k (eraseTerm u) [] of
                Refl -> case dropBindersListNil Zero k of
                    Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CaseLit q _ ks arms def) h =
    case dropBindersCaseLit Zero k (eraseCtx q h) ks (eraseTerms arms) (eraseTerm def) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (Case _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (CaseR _ _ q _ _ arms) h =
    case dropBindersCaseR Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl
closeSiblingEraseCtxAt p k (ConField d j _ ord _ _ fp q) h =
    case dropBindersCon Zero k (Succ d) j ord (eraseFieldCtx fp (eraseCtx q h)) of
        Refl -> case closeSiblingEraseFieldCtxAt p k fp (eraseCtx q h) of
            Refl -> case closeSiblingEraseCtxAt p k q h of Refl -> Refl

-- | Entering any 'Context' preserves the exact closed runtime term.
initialRuntime ::
    foreach (p :: Expr) (q :: Context) ->
    CloseSibling p (eraseTerm (fill q (EVar Zero))) :~: runtimeAt p q (eraseTerm p)
initialRuntime p q = case eraseFill q (EVar Zero) of
    Refl -> closeSiblingEraseCtxAt p Zero q (RVar Zero)

-- | Open inactive siblings in a 'FieldPath' at depth @c@.
openFieldPathAt :: Nat -> Repl -> Repl -> FieldPath -> FieldPath
openFieldPathAt c rW rO (FHere rest) = FHere (substEs c rO (substEs (Succ c) rW rest))
openFieldPathAt c rW rO (FAfterPrim x fp) = FAfterPrim (substE c rO (substE (Succ c) rW x)) (openFieldPathAt c rW rO fp)
openFieldPathAt c rW rO (FAfterLazy x fp) = FAfterLazy (substE c rO (substE (Succ c) rW x)) (openFieldPathAt c rW rO fp)
openFieldPathAt c rW rO (FAfterErased fp) = FAfterErased (openFieldPathAt c rW rO fp)

-- | Open all inactive annotations and siblings in a 'Context' at depth @c@.
openContextAt :: Nat -> Repl -> Repl -> Context -> Context
openContextAt _ _ _ Hole = Hole
openContextAt c rW rO (CtxIntAddLeft w q b) = CtxIntAddLeft w (openContextAt c rW rO q) (substE c rO (substE (Succ c) rW b))
openContextAt c rW rO (CtxIntAddRight w a q) = CtxIntAddRight w (substE c rO (substE (Succ c) rW a)) (openContextAt c rW rO q)
openContextAt c rW rO (CtxPrimOp1Arg w op q) = CtxPrimOp1Arg w op (openContextAt c rW rO q)
openContextAt c rW rO (CtxPrimOp2Left w op q b) = CtxPrimOp2Left w op (openContextAt c rW rO q) (substE c rO (substE (Succ c) rW b))
openContextAt c rW rO (CtxPrimOp2Right w op a q) = CtxPrimOp2Right w op (substE c rO (substE (Succ c) rW a)) (openContextAt c rW rO q)
openContextAt c rW rO (Fun q arg) = Fun (openContextAt c rW rO q) (substE c rO (substE (Succ c) rW arg))
openContextAt c rW rO (Solo q arg) = Solo (openContextAt c rW rO q) (substE c rO (substE (Succ c) rW arg))
openContextAt c rW rO (UTuple q r arm) = UTuple (openContextAt c rW rO q) (substTy c rO (substTy (Succ c) rW r)) (substE c rO (substE (Succ c) rW arm))
openContextAt c rW rO (USum q r arms) = USum (openContextAt c rW rO q) (substTy c rO (substTy (Succ c) rW r)) (substEs c rO (substEs (Succ c) rW arms))
openContextAt c rW rO (CtxTApp q t) = CtxTApp (openContextAt c rW rO q) (substTy c rO (substTy (Succ c) rW t))
openContextAt c rW rO (CtxCoApp q co) = CtxCoApp (openContextAt c rW rO q) (substCo c rO (substCo (Succ c) rW co))
openContextAt c rW rO (CtxCoAppR q rco) = CtxCoAppR (openContextAt c rW rO q) (substRCo c rO (substRCo (Succ c) rW rco))
openContextAt c rW rO (CtxSizeOrdApp q ev) = CtxSizeOrdApp (openContextAt c rW rO q) (substSizeOrd c rO (substSizeOrd (Succ c) rW ev))
openContextAt c rW rO (CtxSizeSubApp q ev) = CtxSizeSubApp (openContextAt c rW rO q) (substSizeSub c rO (substSizeSub (Succ c) rW ev))
openContextAt c rW rO (CtxForce j ev q) =
    CtxForce
        (substTy c rO (substTy (Succ c) rW j))
        (substSizeOrd c rO (substSizeOrd (Succ c) rW ev))
        (openContextAt c rW rO q)
openContextAt c rW rO (Cast q co) = Cast (openContextAt c rW rO q) (substCo c rO (substCo (Succ c) rW co))
openContextAt c rW rO (CastR q rco) = CastR (openContextAt c rW rO q) (substRCo c rO (substRCo (Succ c) rW rco))
openContextAt c rW rO (SubMult q sc) = SubMult (openContextAt c rW rO q) (substSubMultCo c rO (substSubMultCo (Succ c) rW sc))
openContextAt c rW rO (CoerceSize q sc) = CoerceSize (openContextAt c rW rO q) (substSizeSub c rO (substSizeSub (Succ c) rW sc))
openContextAt c rW rO (CloseCo tgt q) =
    CloseCo
        (substCloseCoTarget c rO (substCloseCoTarget (Succ c) rW tgt))
        (openContextAt (Succ c) (shiftRepl Zero rW) (shiftRepl Zero rO) q)
openContextAt c rW rO (Pack ty tw q) =
    Pack (substTy c rO (substTy (Succ c) rW ty)) (substTy c rO (substTy (Succ c) rW tw)) (openContextAt c rW rO q)
openContextAt c rW rO (PrivateField ty orig q) =
    PrivateField (substTy c rO (substTy (Succ c) rW ty)) (substE c rO (substE (Succ c) rW orig)) (openContextAt c rW rO q)
openContextAt c rW rO (ObservedField ty q end) =
    ObservedField (substTy c rO (substTy (Succ c) rW ty)) (openContextAt c rW rO q) (substE c rO (substE (Succ c) rW end))
openContextAt c rW rO (ObservedCase ty orig q r arms) =
    ObservedCase
        (substTy c rO (substTy (Succ c) rW ty))
        (substE c rO (substE (Succ c) rW orig))
        (openContextAt c rW rO q)
        (substTy c rO (substTy (Succ c) rW r))
        (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero rO)) (substEs (Succ (Succ (Succ c))) (shiftRepl Zero (shiftRepl Zero rW)) arms))
openContextAt c rW rO (UnpackNested ty q r arms) =
    UnpackNested
        (substTy c rO (substTy (Succ c) rW ty))
        (openContextAt c rW rO q)
        (substTy c rO (substTy (Succ c) rW r))
        (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero rO)) (substEs (Succ (Succ (Succ c))) (shiftRepl Zero (shiftRepl Zero rW)) arms))
openContextAt c rW rO (UnpackCase ty q r arms) =
    UnpackCase
        (substTy c rO (substTy (Succ c) rW ty))
        (openContextAt c rW rO q)
        (substTy c rO (substTy (Succ c) rW r))
        (substEs (Succ c) (shiftRepl Zero rO) (substEs (Succ (Succ c)) (shiftRepl Zero rW) arms))
openContextAt c rW rO (Match q r m u) =
    Match
        (openContextAt c rW rO q)
        (substTy c rO (substTy (Succ c) rW r))
        (substE c rO (substE (Succ c) rW m))
        (substE c rO (substE (Succ c) rW u))
openContextAt c rW rO (CaseLit q r ks arms def) =
    CaseLit
        (openContextAt c rW rO q)
        (substTy c rO (substTy (Succ c) rW r))
        ks
        (substEs (Succ c) (shiftRepl Zero rO) (substEs (Succ (Succ c)) (shiftRepl Zero rW) arms))
        (substE (Succ c) (shiftRepl Zero rO) (substE (Succ (Succ c)) (shiftRepl Zero rW) def))
openContextAt c rW rO (Case qm q r arms) =
    Case (substTy c rO (substTy (Succ c) rW qm)) (openContextAt c rW rO q) (substTy c rO (substTy (Succ c) rW r)) (substEs c rO (substEs (Succ c) rW arms))
openContextAt c rW rO (CaseR qm ix q co r arms) =
    CaseR
        (substTy c rO (substTy (Succ c) rW qm))
        (substTy c rO (substTy (Succ c) rW ix))
        (openContextAt c rW rO q)
        (substCo c rO (substCo (Succ c) rW co))
        (substTy c rO (substTy (Succ c) rW r))
        (substEs c rO (substEs (Succ c) rW arms))
openContextAt c rW rO (ConField d j ts ord xs ks fp q) =
    ConField
        d
        j
        (substTys c rO (substTys (Succ c) rW ts))
        ord
        (substTys c rO (substTys (Succ c) rW xs))
        (substRArgs c rO (substRArgs (Succ c) rW ks))
        (openFieldPathAt c rW rO fp)
        (openContextAt c rW rO q)

-- | Opening at depth @c@ commutes with 'fillField'.
openFieldFocusAt ::
    foreach (c :: Nat) (rW :: Repl) (rO :: Repl) (fp :: FieldPath) (q :: Context) (x :: Expr) ->
    substEs c rO (substEs (Succ c) rW (fillField fp (fill q x)))
        :~: fillField (openFieldPathAt c rW rO fp) (fill (openContextAt c rW rO q) (OpenExprAt c rW rO x))
openFieldFocusAt c rW rO (FHere _) q x = case openFocusAt c rW rO q x of Refl -> Refl
openFieldFocusAt c rW rO (FAfterPrim _ fp) q x = case openFieldFocusAt c rW rO fp q x of Refl -> Refl
openFieldFocusAt c rW rO (FAfterLazy _ fp) q x = case openFieldFocusAt c rW rO fp q x of Refl -> Refl
openFieldFocusAt c rW rO (FAfterErased fp) q x = openFieldFocusAt c rW rO fp q x

-- | Opening at depth @c@ commutes with 'fill' for any hole expression @x@.
openFocusAt ::
    foreach (c :: Nat) (rW :: Repl) (rO :: Repl) (q :: Context) (x :: Expr) ->
    OpenExprAt c rW rO (fill q x) :~: fill (openContextAt c rW rO q) (OpenExprAt c rW rO x)
openFocusAt _ _ _ Hole _ = Refl
openFocusAt c rW rO (CtxIntAddLeft _ q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxIntAddRight _ _ q) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxPrimOp1Arg _ _ q) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxPrimOp2Left _ _ q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxPrimOp2Right _ _ _ q) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (Fun q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (Solo q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (UTuple q _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (USum q _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxTApp q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxCoApp q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxCoAppR q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxSizeOrdApp q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxSizeSubApp q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CtxForce _ _ q) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (Cast q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CastR q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (SubMult q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CoerceSize q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CloseCo _ q) x =
    case openFocusAt (Succ c) (shiftRepl Zero rW) (shiftRepl Zero rO) q (shiftE Zero x) of
        Refl -> case shiftSubstE Zero (Succ c) LEZero rW x of
            Refl -> case shiftSubstE Zero c LEZero rO (substE (Succ c) rW x) of
                Refl -> Refl
openFocusAt c rW rO (Pack _ _ q) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (PrivateField _ _ q) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (ObservedField _ q _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (ObservedCase _ _ q _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (UnpackNested _ q _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (UnpackCase _ q _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (Match q _ _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CaseLit q _ _ _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (Case _ q _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (CaseR _ _ q _ _ _) x = case openFocusAt c rW rO q x of Refl -> Refl
openFocusAt c rW rO (ConField _ _ _ _ _ _ fp q) x = case openFieldFocusAt c rW rO fp q x of Refl -> Refl

-- | Opening at depth @c@ preserves 'FieldReady'.
openFieldReadyAt ::
    foreach (sig :: Sig) (c :: Nat) (src :: List Entry) (dst :: List Entry) (rW :: Repl) (rO :: Repl) (rObs :: RTerm) (slots :: List Slot) (fp :: FieldPath) (e0 :: Expr) ->
    OpenAt sig c src dst rW rO rObs ->
    FieldReady (slotOrder slots) fp ->
    SlotsOk sig src slots xs kos (fillField fp e0) env ->
    FieldReady (slotOrder slots) (openFieldPathAt c rW rO fp)
openFieldReadyAt _ _ _ _ _ _ _ [] _ _ _ fr _ = case fr of {}
openFieldReadyAt sig c src dst rW rO rObs (slot : slots) fp e0 op fr ok = case slot of
    SPrimField _ -> case fp of
        FHere _ -> case fr of FRHere -> FRHere
        FAfterPrim x restFp -> case fr of
            FRAfterPrim eq restFr -> case ok of
                SlotsPrim dx srest -> case applyOpen sig c src dst rW rO rObs x op dx of
                    OpenedExpr _ eqOpen -> case eq of
                        Refl -> case eqOpen of
                            Refl -> FRAfterPrim Refl (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> case l of {}
        FAfterErased _ -> case fr of FRAfterErased er _ -> case er of {}
    SField _ _ -> case fp of
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
        FAfterLazy _ restFp -> case fr of
            FRAfterLazy tag restFr -> case ok of
                SlotsField _ _ srest -> FRAfterLazy tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
        FAfterErased _ -> case fr of FRAfterErased er _ -> disjointFields er LazyTm
    SEx k -> case k of
        KTy KClassSort h -> case isLiftedTypeHead h of
            True -> case fp of
                FAfterErased restFp -> case fr of
                    FRAfterErased tag restFr -> case ok of
                        SlotsEx _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
                FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
                FHere _ -> case fr of {}
                FAfterPrim _ _ -> case fr of {}
            False -> case fp of
                FAfterErased restFp -> case fr of
                    FRAfterErased tag restFr -> case ok of
                        SlotsEx _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
                FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
                FHere _ -> case fr of {}
                FAfterPrim _ _ -> case fr of {}
        KTy (KClassVal _) _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyK l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KCoFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
    SEq _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEq _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEqR _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEqR _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SSizeOrd _ _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsSizeOrd _ srest -> FRAfterErased tag (openFieldReadyAt sig c src dst rW rO rObs slots restFp e0 op restFr srest)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}

-- | Opening at depth @c@ preserves 'CtxReady' for any well-typed context @fill q x@.
openCtxReadyAt ::
    foreach (sig :: Sig) (c :: Nat) (src :: List Entry) (dst :: List Entry) (rW :: Repl) (rO :: Repl) (rObs :: RTerm) (q :: Context) (x :: Expr) ->
    OpenAt sig c src dst rW rO rObs ->
    CtxReady q ->
    HasType sig src (fill q x) b ->
    CtxReady (openContextAt c rW rO q)
openCtxReadyAt _ _ _ _ _ _ _ Hole _ _ CRHole _ = CRHole
openCtxReadyAt sig c src dst rW rO rObs (CtxIntAddLeft _ q _) x op (CRIntAddLeft rq) (TyIntAdd da _) =
    CRIntAddLeft (openCtxReadyAt sig c src dst rW rO rObs q x op rq da)
openCtxReadyAt sig c src dst rW rO rObs (CtxIntAddRight _ a q) x op (CRIntAddRight n eq rq) (TyIntAdd da db) =
    case applyOpen sig c src dst rW rO rObs a op da of
        OpenedExpr _ eqOpen -> case eq of
            Refl -> case eqOpen of
                Refl -> CRIntAddRight n Refl (openCtxReadyAt sig c src dst rW rO rObs q x op rq db)
openCtxReadyAt sig c src dst rW rO rObs (CtxPrimOp1Arg _ _ q) x op (CRPrimOp1Arg rq) (TyPrimOp1 da) =
    CRPrimOp1Arg (openCtxReadyAt sig c src dst rW rO rObs q x op rq da)
openCtxReadyAt sig c src dst rW rO rObs (CtxPrimOp2Left _ _ q _) x op (CRPrimOp2Left rq) (TyPrimOp2 da _) =
    CRPrimOp2Left (openCtxReadyAt sig c src dst rW rO rObs q x op rq da)
openCtxReadyAt sig c src dst rW rO rObs (CtxPrimOp2Right _ _ a q) x op (CRPrimOp2Right l eq rq) (TyPrimOp2 da db) =
    case applyOpen sig c src dst rW rO rObs a op da of
        OpenedExpr _ eqOpen -> case eq of
            Refl -> case eqOpen of
                Refl -> CRPrimOp2Right l Refl (openCtxReadyAt sig c src dst rW rO rObs q x op rq db)
openCtxReadyAt sig c src dst rW rO rObs (Solo q _) x op (CRSolo rq) (TyCaseSolo _ df _ _) = CRSolo (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (UTuple q _ _) x op (CRUTuple rq) (TyCaseUTuple de _ _ _) = CRUTuple (openCtxReadyAt sig c src dst rW rO rObs q x op rq de)
openCtxReadyAt sig c src dst rW rO rObs (USum q _ _) x op (CRUSum rq) (TyCaseUSum de _ _ _) = CRUSum (openCtxReadyAt sig c src dst rW rO rObs q x op rq de)
openCtxReadyAt sig c src dst rW rO rObs (Fun q _) x op (CRFun rq) (TyApp df _) = CRFun (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (Fun q _) x op (CRFun rq) (TyAppR df _) = CRFun (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CtxTApp q _) x op (CRTApp rq) (TyTApp df _) = CRTApp (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CtxCoApp q _) x op (CRCoApp rq) (TyCoApp df _) = CRCoApp (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CtxCoAppR q _) x op (CRCoAppR rq) (TyCoAppR df _) = CRCoAppR (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CtxSizeOrdApp q _) x op (CRSizeOrdApp rq) (TySizeOrdApp df _) = CRSizeOrdApp (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CtxSizeSubApp q _) x op (CRSizeSubApp rq) (TySizeSubApp df _) = CRSizeSubApp (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CtxForce _ _ q) x op (CRForce rq) (TyForce df _ _) = CRForce (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (Cast q _) x op (CRCast rq) d = case nominalOperand d of
    CastOperand df -> CRCast (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CastR q _) x op (CRCastR rq) d = case representationalOperand d of
    CastOperand df -> CRCastR (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (SubMult q _) x op (CRSubMult rq) (TySubMult df _) = CRSubMult (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CoerceSize q _) x op (CRCoerceSize rq) (TyCoerceSize df _) = CRCoerceSize (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CloseCo _ q) x op (CRCloseCo rq) (TyCloseCo _ dBody) =
    CRCloseCo
        ( openCtxReadyAt
            sig
            (Succ c)
            (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) : src)
            (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) : dst)
            (shiftRepl Zero rW)
            (shiftRepl Zero rO)
            (shiftRTerm Zero rObs)
            q
            (shiftE Zero x)
            (openUnder (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize)) sig c dst op)
            rq
            dBody
        )
openCtxReadyAt sig c src dst rW rO rObs (Pack _ _ q) x op (CRPack rq) (TyPack _ _ df) = CRPack (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (PrivateField _ _ q) x op (CRPrivateField rq) (TyPrivateField _ _ _ df _) = CRPrivateField (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (ObservedField _ q _) x op (CRObservedField rq) (TyObservedField _ df _ _) = CRObservedField (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (ObservedCase _ _ q _ _) x op (CRObservedCase rq) (TyObservedCase _ _ _ _ df _ _ _ _ _) = CRObservedCase (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (UnpackNested _ q _ _) x op (CRUnpackNested rq) (TyUnpackNested _ _ _ df _ _ _ _) = CRUnpackNested (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (UnpackCase _ q _ _) x op (CRUnpackCase rq) (TyUnpackCase _ _ _ df _ _ _ _) = CRUnpackCase (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (Match q _ _ _) x op (CRMatch rq) (TyCaseMatch df _ _ _) = CRMatch (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CaseLit q _ _ _ _) x op (CRCaseLit rq) (TyCaseLit df _ _ _ _) = CRCaseLit (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (Case _ q _ _) x op (CRCase rq) (TyCase _ df _ _ _ _) = CRCase (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (CaseR _ _ q _ _ _) x op (CRCaseR rq) (TyCaseR _ df _ _ _ _ _ _) = CRCaseR (openCtxReadyAt sig c src dst rW rO rObs q x op rq df)
openCtxReadyAt sig c src dst rW rO rObs (ConField _ _ _ _ _ _ fp q) x op (CRConField fr rq) (TyCon ld lc _ ok) =
    case algConsVal sig ld of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldTyping sig slots fp (fill q x) fr ok of
                FieldTyped dq ->
                    CRConField
                        (openFieldReadyAt sig c src dst rW rO rObs slots fp (fill q x) op fr ok)
                        (openCtxReadyAt sig c src dst rW rO rObs q x op rq dq)

-- | Typing derivation of the selected strict constructor field.
data FieldTyped sig g e where
    FieldTyped :: HasType sig g e (TPrim p) -> FieldTyped sig g e

-- | Extract the typing derivation of the selected strict field from 'SlotsOk'.
fieldTyping ::
    foreach (sig :: Sig) (slots :: List Slot) (fp :: FieldPath) (e0 :: Expr) ->
    FieldReady (slotOrder slots) fp ->
    SlotsOk sig g slots xs kos (fillField fp e0) env ->
    FieldTyped sig g e0
fieldTyping _ [] _ _ fr _ = case fr of {}
fieldTyping sig (slot : slots) fp e0 fr ok = case slot of
    SPrimField _ -> case fp of
        FHere _ -> case fr of
            FRHere -> case ok of SlotsPrim de _ -> FieldTyped de
        FAfterPrim _ restFp -> case fr of
            FRAfterPrim _ restFr -> case ok of SlotsPrim _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> case l of {}
        FAfterErased _ -> case fr of FRAfterErased e _ -> case e of {}
    SField _ _ -> case fp of
        FAfterLazy _ restFp -> case fr of
            FRAfterLazy _ restFr -> case ok of SlotsField _ _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterErased _ -> case fr of FRAfterErased e _ -> disjointFields e LazyTm
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEx k -> case k of
        KTy KClassSort h -> case isLiftedTypeHead h of
            True -> case fp of
                FAfterErased restFp -> case fr of
                    FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
                FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
                FHere _ -> case fr of {}
                FAfterPrim _ _ -> case fr of {}
            False -> case fp of
                FAfterErased restFp -> case fr of
                    FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
                FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
                FHere _ -> case fr of {}
                FAfterPrim _ _ -> case fr of {}
        KTy (KClassVal _) _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyK l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KCoFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased _ restFr -> case ok of SlotsEx _ srest -> fieldTyping sig slots restFp e0 restFr srest
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
    SEq _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased _ restFr -> case ok of SlotsEq _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEqR _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased _ restFr -> case ok of SlotsEqR _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SSizeOrd _ _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased _ restFr -> case ok of SlotsSizeOrd _ srest -> fieldTyping sig slots restFp e0 restFr srest
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}

-- | Runtime erasure of a constructor argument list parameterized by the focus slot.
eraseFieldCtx :: FieldPath -> RTerm -> List RTerm
eraseFieldCtx (FHere rest) h = h : eraseTerms rest
eraseFieldCtx (FAfterPrim x fp) h = eraseTerm x : eraseFieldCtx fp h
eraseFieldCtx (FAfterLazy x fp) h = eraseTerm x : eraseFieldCtx fp h
eraseFieldCtx (FAfterErased fp) h = eraseFieldCtx fp h

-- | Runtime erasure of a 'Context' parameterized by its active focus.
eraseCtx :: Context -> RTerm -> RTerm
eraseCtx Hole h = h
eraseCtx (CtxIntAddLeft w q b) h = RIntAdd w (eraseCtx q h) (eraseTerm b)
eraseCtx (CtxIntAddRight w a q) h = RIntAdd w (eraseTerm a) (eraseCtx q h)
eraseCtx (CtxPrimOp1Arg w op q) h = RPrimOp1 w op (eraseCtx q h)
eraseCtx (CtxPrimOp2Left w op q b) h = RPrimOp2 w op (eraseCtx q h) (eraseTerm b)
eraseCtx (CtxPrimOp2Right w op a q) h = RPrimOp2 w op (eraseTerm a) (eraseCtx q h)
eraseCtx (Fun q arg) h = RApp (eraseCtx q h) (eraseTerm arg)
eraseCtx (Solo q arg) h = RApp (eraseCtx q h) (eraseTerm arg)
eraseCtx (UTuple q _ arm) h = RApp (eraseCtx q h) (eraseTerm arm)
eraseCtx (USum q _ arms) h = RCase (eraseCtx q h) (eraseTerms arms)
eraseCtx (CtxTApp q _) h = RUnbox (eraseCtx q h)
eraseCtx (CtxCoApp q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxCoAppR q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxSizeOrdApp q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxSizeSubApp q _) h = RCoApp (eraseCtx q h)
eraseCtx (CtxForce _ _ q) h = RCoApp (RUnbox (RUnbox (eraseCtx q h)))
eraseCtx (Cast q _) h = eraseCtx q h
eraseCtx (CastR q _) h = eraseCtx q h
eraseCtx (SubMult q _) h = eraseCtx q h
eraseCtx (CoerceSize q _) h = eraseCtx q h
eraseCtx (CloseCo _ q) h = substRTerm Zero RAbsurd (eraseCtx q (shiftRTerm Zero h))
eraseCtx (Pack _ _ q) h = eraseCtx q h
eraseCtx (PrivateField _ _ q) h = eraseCtx q h
eraseCtx (ObservedField _ q _) h = eraseCtx q h
eraseCtx (ObservedCase _ orig q _ arms) h =
    RCase (eraseCtx q h) (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseCtx (UnpackNested _ q _ arms) h =
    RCase (eraseCtx q h) (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseCtx (UnpackCase _ q _ arms) h =
    RCase (eraseCtx q h) (substRTerms Zero RAbsurd (eraseTerms arms))
eraseCtx (Match q _ m u) h = RCase (eraseCtx q h) (eraseTerm m : eraseTerm u : [])
eraseCtx (CaseLit q _ ks arms def) h = RCaseLit (eraseCtx q h) ks (eraseTerms arms) (eraseTerm def)
eraseCtx (Case _ q _ arms) h = RCase (eraseCtx q h) (eraseTerms arms)
eraseCtx (CaseR _ _ q _ _ arms) h = RCaseR (eraseCtx q h) (eraseTerms arms)
eraseCtx (ConField d j _ ord _ _ fp q) h = RCon (Succ d) j ord (eraseFieldCtx fp (eraseCtx q h))

-- | 'eraseTerms' distributes over 'fillField'.
eraseFillField :: foreach (fp :: FieldPath) (e :: Expr) -> eraseTerms (fillField fp e) :~: eraseFieldCtx fp (eraseTerm e)
eraseFillField (FHere _) _ = Refl
eraseFillField (FAfterPrim _ fp) e = case eraseFillField fp e of Refl -> Refl
eraseFillField (FAfterLazy _ fp) e = case eraseFillField fp e of Refl -> Refl
eraseFillField (FAfterErased fp) e = eraseFillField fp e

-- | 'eraseTerm' distributes over 'fill'.
eraseFill :: foreach (q :: Context) (e :: Expr) -> eraseTerm (fill q e) :~: eraseCtx q (eraseTerm e)
eraseFill Hole _ = Refl
eraseFill (CtxIntAddLeft _ q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxIntAddRight _ _ q) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxPrimOp1Arg _ _ q) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxPrimOp2Left _ _ q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxPrimOp2Right _ _ _ q) e = case eraseFill q e of Refl -> Refl
eraseFill (Fun q _) e = case eraseFill q e of Refl -> Refl
eraseFill (Solo q _) e = case eraseFill q e of Refl -> Refl
eraseFill (UTuple q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (USum q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxTApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxCoApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxCoAppR q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxSizeOrdApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxSizeSubApp q _) e = case eraseFill q e of Refl -> Refl
eraseFill (CtxForce _ _ q) e = case eraseFill q e of Refl -> Refl
eraseFill (Cast q _) e = eraseFill q e
eraseFill (CastR q _) e = eraseFill q e
eraseFill (SubMult q _) e = eraseFill q e
eraseFill (CoerceSize q _) e = eraseFill q e
eraseFill (CloseCo _ q) e = case eraseFill q (shiftE Zero e) of
    Refl -> case eraseShift Zero e of Refl -> Refl
eraseFill (Pack _ _ q) e = eraseFill q e
eraseFill (PrivateField _ _ q) e = eraseFill q e
eraseFill (ObservedField _ q _) e = eraseFill q e
eraseFill (ObservedCase _ _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (UnpackNested _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (UnpackCase _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (Match q _ _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (CaseLit q _ _ _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (Case _ q _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (CaseR _ _ q _ _ _) e = case eraseFill q e of Refl -> Refl
eraseFill (ConField _ _ _ _ _ _ fp q) e = case eraseFillField fp (fill q e) of
    Refl -> case eraseFill q e of Refl -> Refl

-- | Runtime erasure of a constructor argument list beneath @k@ erased binders.
eraseFieldCtxAt :: Nat -> FieldPath -> RTerm -> List RTerm
eraseFieldCtxAt k (FHere rest) h = h : dropBindersListAt Zero k (eraseTerms rest)
eraseFieldCtxAt k (FAfterPrim x fp) h = dropBindersAt Zero k (eraseTerm x) : eraseFieldCtxAt k fp h
eraseFieldCtxAt k (FAfterLazy x fp) h = dropBindersAt Zero k (eraseTerm x) : eraseFieldCtxAt k fp h
eraseFieldCtxAt k (FAfterErased fp) h = eraseFieldCtxAt k fp h

-- | Runtime erasure of a 'Context' beneath @k@ erased binders.
eraseCtxAt :: Nat -> Context -> RTerm -> RTerm
eraseCtxAt _ Hole h = h
eraseCtxAt k (CtxIntAddLeft w q b) h = RIntAdd w (eraseCtxAt k q h) (dropBindersAt Zero k (eraseTerm b))
eraseCtxAt k (CtxIntAddRight w a q) h = RIntAdd w (dropBindersAt Zero k (eraseTerm a)) (eraseCtxAt k q h)
eraseCtxAt k (CtxPrimOp1Arg w op q) h = RPrimOp1 w op (eraseCtxAt k q h)
eraseCtxAt k (CtxPrimOp2Left w op q b) h = RPrimOp2 w op (eraseCtxAt k q h) (dropBindersAt Zero k (eraseTerm b))
eraseCtxAt k (CtxPrimOp2Right w op a q) h = RPrimOp2 w op (dropBindersAt Zero k (eraseTerm a)) (eraseCtxAt k q h)
eraseCtxAt k (Fun q arg) h = RApp (eraseCtxAt k q h) (dropBindersAt Zero k (eraseTerm arg))
eraseCtxAt k (Solo q arg) h = RApp (eraseCtxAt k q h) (dropBindersAt Zero k (eraseTerm arg))
eraseCtxAt k (UTuple q _ arm) h = RApp (eraseCtxAt k q h) (dropBindersAt Zero k (eraseTerm arm))
eraseCtxAt k (USum q _ arms) h = RCase (eraseCtxAt k q h) (dropBindersListAt Zero k (eraseTerms arms))
eraseCtxAt k (CtxTApp q _) h = RUnbox (eraseCtxAt k q h)
eraseCtxAt k (CtxCoApp q _) h = RCoApp (eraseCtxAt k q h)
eraseCtxAt k (CtxCoAppR q _) h = RCoApp (eraseCtxAt k q h)
eraseCtxAt k (CtxSizeOrdApp q _) h = RCoApp (eraseCtxAt k q h)
eraseCtxAt k (CtxSizeSubApp q _) h = RCoApp (eraseCtxAt k q h)
eraseCtxAt k (CtxForce _ _ q) h = RCoApp (RUnbox (RUnbox (eraseCtxAt k q h)))
eraseCtxAt k (Cast q _) h = eraseCtxAt k q h
eraseCtxAt k (CastR q _) h = eraseCtxAt k q h
eraseCtxAt k (SubMult q _) h = eraseCtxAt k q h
eraseCtxAt k (CoerceSize q _) h = eraseCtxAt k q h
eraseCtxAt k (CloseCo _ q) h = eraseCtxAt (Succ k) q h
eraseCtxAt k (Pack _ _ q) h = eraseCtxAt k q h
eraseCtxAt k (PrivateField _ _ q) h = eraseCtxAt k q h
eraseCtxAt k (ObservedField _ q _) h = eraseCtxAt k q h
eraseCtxAt k (ObservedCase _ orig q _ arms) h =
    RCase (eraseCtxAt k q h) (dropBindersListAt Zero k (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))))
eraseCtxAt k (UnpackNested _ q _ arms) h =
    RCase (eraseCtxAt k q h) (dropBindersListAt Zero k (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))))
eraseCtxAt k (UnpackCase _ q _ arms) h =
    RCase (eraseCtxAt k q h) (dropBindersListAt Zero k (substRTerms Zero RAbsurd (eraseTerms arms)))
eraseCtxAt k (Match q _ m u) h = RCase (eraseCtxAt k q h) (dropBindersAt Zero k (eraseTerm m) : dropBindersAt Zero k (eraseTerm u) : [])
eraseCtxAt k (CaseLit q _ ks arms def) h =
    RCaseLit (eraseCtxAt k q h) ks (dropBindersListAt (Succ Zero) k (eraseTerms arms)) (dropBindersAt (Succ Zero) k (eraseTerm def))
eraseCtxAt k (Case _ q _ arms) h = RCase (eraseCtxAt k q h) (dropBindersListAt Zero k (eraseTerms arms))
eraseCtxAt k (CaseR _ _ q _ _ arms) h = RCaseR (eraseCtxAt k q h) (dropBindersListAt Zero k (eraseTerms arms))
eraseCtxAt k (ConField d j _ ord _ _ fp q) h = RCon (Succ d) j ord (eraseFieldCtxAt k fp (eraseCtxAt k q h))

dropBindersEraseFieldCtxAt ::
    foreach (k :: Nat) (fp :: FieldPath) (h :: RTerm) ->
    dropBindersListAt Zero k (eraseFieldCtx fp h) :~: eraseFieldCtxAt k fp (dropBindersAt Zero k h)
dropBindersEraseFieldCtxAt k (FHere rest) h = dropBindersListCons Zero k h (eraseTerms rest)
dropBindersEraseFieldCtxAt k (FAfterPrim x fp) h =
    case dropBindersListCons Zero k (eraseTerm x) (eraseFieldCtx fp h) of
        Refl -> case dropBindersEraseFieldCtxAt k fp h of Refl -> Refl
dropBindersEraseFieldCtxAt k (FAfterLazy x fp) h =
    case dropBindersListCons Zero k (eraseTerm x) (eraseFieldCtx fp h) of
        Refl -> case dropBindersEraseFieldCtxAt k fp h of Refl -> Refl
dropBindersEraseFieldCtxAt k (FAfterErased fp) h = dropBindersEraseFieldCtxAt k fp h

dropBindersEraseCtxAt ::
    foreach (k :: Nat) (q :: Context) (h :: RTerm) ->
    dropBindersAt Zero k (eraseCtx q h) :~: eraseCtxAt k q (dropBindersAt Zero k h)
dropBindersEraseCtxAt _ Hole _ = Refl
dropBindersEraseCtxAt k (CtxIntAddLeft w q b) h =
    case dropBindersIntAdd Zero k w (eraseCtx q h) (eraseTerm b) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxIntAddRight w a q) h =
    case dropBindersIntAdd Zero k w (eraseTerm a) (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxPrimOp1Arg w op q) h =
    case dropBindersPrimOp1 Zero k w op (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxPrimOp2Left w op q b) h =
    case dropBindersPrimOp2 Zero k w op (eraseCtx q h) (eraseTerm b) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxPrimOp2Right w op a q) h =
    case dropBindersPrimOp2 Zero k w op (eraseTerm a) (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (Fun q arg) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arg) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (Solo q arg) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arg) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (UTuple q _ arm) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arm) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (USum q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxTApp q _) h =
    case dropBindersUnbox Zero k (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxCoApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxCoAppR q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxSizeOrdApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxSizeSubApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CtxForce _ _ q) h =
    case dropBindersCoApp Zero k (RUnbox (RUnbox (eraseCtx q h))) of
        Refl -> case dropBindersUnbox Zero k (RUnbox (eraseCtx q h)) of
            Refl -> case dropBindersUnbox Zero k (eraseCtx q h) of
                Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (Cast q _) h = dropBindersEraseCtxAt k q h
dropBindersEraseCtxAt k (CastR q _) h = dropBindersEraseCtxAt k q h
dropBindersEraseCtxAt k (SubMult q _) h = dropBindersEraseCtxAt k q h
dropBindersEraseCtxAt k (CoerceSize q _) h = dropBindersEraseCtxAt k q h
dropBindersEraseCtxAt k (CloseCo _ q) h =
    case dropBindersEraseCtxAt (Succ k) q (shiftRTerm Zero h) of
        Refl -> case substShiftRTerm Zero RAbsurd h of Refl -> Refl
dropBindersEraseCtxAt k (Pack _ _ q) h = dropBindersEraseCtxAt k q h
dropBindersEraseCtxAt k (PrivateField _ _ q) h = dropBindersEraseCtxAt k q h
dropBindersEraseCtxAt k (ObservedField _ q _) h = dropBindersEraseCtxAt k q h
dropBindersEraseCtxAt k (ObservedCase _ orig q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (UnpackNested _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (UnpackCase _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero RAbsurd (eraseTerms arms)) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (Match q _ m u) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerm m : eraseTerm u : []) of
        Refl -> case dropBindersListCons Zero k (eraseTerm m) (eraseTerm u : []) of
            Refl -> case dropBindersListCons Zero k (eraseTerm u) [] of
                Refl -> case dropBindersListNil Zero k of
                    Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CaseLit q _ ks arms def) h =
    case dropBindersCaseLit Zero k (eraseCtx q h) ks (eraseTerms arms) (eraseTerm def) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (Case _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (CaseR _ _ q _ _ arms) h =
    case dropBindersCaseR Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl
dropBindersEraseCtxAt k (ConField d j _ ord _ _ fp q) h =
    case dropBindersCon Zero k (Succ d) j ord (eraseFieldCtx fp (eraseCtx q h)) of
        Refl -> case dropBindersEraseFieldCtxAt k fp (eraseCtx q h) of
            Refl -> case dropBindersEraseCtxAt k q h of Refl -> Refl

-- | Constructor injectivity transfers sibling equality from focus @r0@ to any focus @h@.
sameFieldSiblingsAt ::
    foreach (k :: Nat) (p :: Expr) (c :: Nat) (rW :: Repl) (rO :: Repl) (fp :: FieldPath) (q :: Context) (r0 :: RTerm) (h :: RTerm) ->
    runtimeFieldAtAt k p fp (runtimeAtAt k p q r0) :~: eraseFieldCtxAt k (openFieldPathAt c rW rO fp) (eraseCtxAt k (openContextAt c rW rO q) r0) ->
    runtimeFieldAtAt k p fp (runtimeAtAt k p q h) :~: eraseFieldCtxAt k (openFieldPathAt c rW rO fp) (eraseCtxAt k (openContextAt c rW rO q) h)
sameFieldSiblingsAt k p c rW rO (FHere _) q r0 h eq = case eq of
    Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameFieldSiblingsAt k p c rW rO (FAfterPrim _ fp) q r0 h eq = case eq of
    Refl -> case sameFieldSiblingsAt k p c rW rO fp q r0 h Refl of Refl -> Refl
sameFieldSiblingsAt k p c rW rO (FAfterLazy _ fp) q r0 h eq = case eq of
    Refl -> case sameFieldSiblingsAt k p c rW rO fp q r0 h Refl of Refl -> Refl
sameFieldSiblingsAt k p c rW rO (FAfterErased fp) q r0 h eq = sameFieldSiblingsAt k p c rW rO fp q r0 h eq

-- | Matching closed siblings at @r0@ implies matching siblings at any focus @h@.
sameSiblingsAt ::
    foreach (k :: Nat) (p :: Expr) (c :: Nat) (rW :: Repl) (rO :: Repl) (q :: Context) (r0 :: RTerm) (h :: RTerm) ->
    runtimeAtAt k p q r0 :~: eraseCtxAt k (openContextAt c rW rO q) r0 ->
    runtimeAtAt k p q h :~: eraseCtxAt k (openContextAt c rW rO q) h
sameSiblingsAt _ _ _ _ _ Hole _ _ _ = Refl
sameSiblingsAt k p c rW rO (CtxIntAddLeft _ q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxIntAddRight _ _ q) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxPrimOp1Arg _ _ q) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxPrimOp2Left _ _ q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxPrimOp2Right _ _ _ q) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (Fun q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (Solo q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (UTuple q _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (USum q _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxTApp q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxCoApp q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxCoAppR q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxSizeOrdApp q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxSizeSubApp q _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CtxForce _ _ q) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (Cast q _) r0 h eq = sameSiblingsAt k p c rW rO q r0 h eq
sameSiblingsAt k p c rW rO (CastR q _) r0 h eq = sameSiblingsAt k p c rW rO q r0 h eq
sameSiblingsAt k p c rW rO (SubMult q _) r0 h eq = sameSiblingsAt k p c rW rO q r0 h eq
sameSiblingsAt k p c rW rO (CoerceSize q _) r0 h eq = sameSiblingsAt k p c rW rO q r0 h eq
sameSiblingsAt k p c rW rO (CloseCo _ q) r0 h eq = sameSiblingsAt (Succ k) p (Succ c) (shiftRepl Zero rW) (shiftRepl Zero rO) q r0 h eq
sameSiblingsAt k p c rW rO (Pack _ _ q) r0 h eq = sameSiblingsAt k p c rW rO q r0 h eq
sameSiblingsAt k p c rW rO (PrivateField _ _ q) r0 h eq = sameSiblingsAt k p c rW rO q r0 h eq
sameSiblingsAt k p c rW rO (ObservedField _ q _) r0 h eq = sameSiblingsAt k p c rW rO q r0 h eq
sameSiblingsAt k p c rW rO (ObservedCase _ _ q _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (UnpackNested _ q _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (UnpackCase _ q _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (Match q _ _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CaseLit q _ _ _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (Case _ q _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (CaseR _ _ q _ _ _) r0 h eq = case eq of Refl -> case sameSiblingsAt k p c rW rO q r0 h Refl of Refl -> Refl
sameSiblingsAt k p c rW rO (ConField _ _ _ _ _ _ fp q) r0 h eq = case eq of
    Refl -> case sameFieldSiblingsAt k p c rW rO fp q r0 h Refl of Refl -> Refl

-- | Preservation across a multi-step typed trace in any context @g@.
preserveStepsOpen ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Expr) (b :: Expr) ->
    WfSig sig ->
    HasType sig g a r ->
    StepsTo sig g a b ->
    HasType sig g b r
preserveStepsOpen _ _ _ _ _ da StarRefl = da
preserveStepsOpen sig g a b ws da (StarStep st rest) = case stepTarget sig g a st of
    Is mid -> preserveStepsOpen sig g mid b ws (preserveOpen sig g ws a da st) rest

-- | Preservation across a multi-step typed trace.
preserveSteps ::
    foreach (sig :: Sig) (a :: Expr) (b :: Expr) ->
    WfSig sig ->
    HasType sig [] a r ->
    StepsTo sig [] a b ->
    HasType sig [] b r
preserveSteps sig a b ws = preserveStepsOpen sig [] a b ws

-- | Convert a multi-step typed trace into parallel nominal steps.
stepsParNom ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Expr) (b :: Expr) ->
    StepsTo sig g a b ->
    Star (ParNom sig) (eraseE a) (eraseE b)
stepsParNom _ _ _ _ StarRefl = StarRefl
stepsParNom sig g a b (StarStep st rest) = case stepTarget sig g a st of
    Is mid -> starTrans (stepParNom sig a st) (stepsParNom sig g mid b rest)

-- | A closed literal-erasing strict field reduced to a bare literal via 'PrimFieldReduction'.
data StrippedLit sig x l where
    StrippedLit ::
        Star (PrimFieldReduction sig []) x (ELit l) ->
        StrippedLit sig x l

-- | Strip silent casts from a closed primitive expression whose erasure is @RLit l@.
stripLitBound ::
    foreach (sig :: Sig) (n :: Nat) (x :: Expr) ->
    WfSig sig ->
    LE (headCastWeight x) n ->
    HasType sig [] x (TPrim p) ->
    eraseTerm x :~: RLit l ->
    StrippedLit sig x l
stripLitBound sig n x ws bound dx eq = case progress sig ws x dx of
    Done v -> case v of
        VLit -> case eq of Refl -> StrippedLit StarRefl
        VCastR CRVLit -> case x of
            ECastR (ELit _) rco -> case dx of
                TyCastR TyLit drco _ -> case eq of
                    Refl -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> case rClosedPrimEq sig rt rco ws lr drco of
                            Refl -> StrippedLit (StarStep (FieldDropsCast drco) StarRefl)
        VMatch -> case eq of {}
        VMultOne -> case eq of {}
        VMultMany -> case eq of {}
        VMultMul -> case eq of {}
        VSize0 -> case eq of {}
        VSizeUp -> case eq of {}
        VSizeMax -> case eq of {}
        VSizeFin -> case eq of {}
        VSizeInfty -> case eq of {}
        VLam -> case eq of {}
        VLamR -> case eq of {}
        VTLam -> case eq of {}
        VCoLam -> case eq of {}
        VCoLamR -> case eq of {}
        VSizeOrdLam -> case eq of {}
        VSizeSubLam -> case eq of {}
        VSolo -> case eq of {}
        VUTuple -> case eq of {}
        VUSum -> case eq of {}
        VDelay -> case eq of {}
        VCoerceSize eq' _ -> case dx of
            TyCoerceSize _ dsc -> case dsc of
                SSubVarEv l -> case l of {}
                SSubCast{} -> case eq' of {}
                SSubRefl _ -> case eq' of {}
                SSubTrans _ _ -> case eq' of {}
                SSubCov{} -> case eq' of {}
                SSubContra{} -> case eq' of {}
        VCloseCo iv _ -> case iv of
            ICCVArr -> case dx of {}
            ICCVDelay -> case dx of {}
        VCon _ -> case eq of {}
        VPack _ -> case dx of {}
        VSubMult eq' _ -> case dx of
            TySubMult _ dsc -> case dsc of
                SMRefl -> case eq' of {}
                SMTrans _ _ -> case eq' of {}
        VCastR (CRVLam lv) -> case lv of
            LVLam -> case eq of {}
            LVLamR -> case eq of {}
            LVTLam -> case eq of {}
            LVCoLam -> case eq of {}
            LVCoLamR -> case eq of {}
            LVSizeOrdLam -> case eq of {}
            LVSizeSubLam -> case eq of {}
        VCastR CRVMatch -> case eq of {}
        VCastR CRVMultOne -> case eq of {}
        VCastR CRVMultMany -> case eq of {}
        VCastR CRVMultMul -> case eq of {}
        VCastR CRVSize0 -> case eq of {}
        VCastR CRVSizeUp -> case eq of {}
        VCastR CRVSizeMax -> case eq of {}
        VCastR CRVSizeFin -> case eq of {}
        VCastR CRVSizeInfty -> case eq of {}
        VCastR CRVSolo -> case eq of {}
        VCastR CRVUTuple -> case eq of {}
        VCastR CRVUSum -> case eq of {}
        VCastR CRVDelay -> case eq of {}
        VCastR (CRVCoerceSize eq' _) -> case dx of
            TyCastR dv dco _ -> case x of
                ECastR _ rco -> case dv of
                    TyCoerceSize _ dsc -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> case dsc of
                            SSubVarEv l -> case l of {}
                            SSubCast{} -> case eq' of {}
                            SSubRefl _ -> case eq' of {}
                            SSubTrans _ _ -> case eq' of {}
                            SSubFun{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPArr
                            SSubDelay{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPDelayed
                            SSubCov{} -> case eq' of {}
                            SSubContra{} -> case eq' of {}
        VCastR (CRVCloseCo iv _) -> case dx of
            TyCastR dv dco _ -> case x of
                ECastR _ rco -> case dv of
                    TyCloseCo{} -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> case iv of
                            ICCVArr -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPArr
                            ICCVDelay -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPDelayed
        VCastR (CRVPack _) -> case dx of
            TyCastR dv dco _ -> case x of
                ECastR _ rco -> case dv of
                    TyPack{} -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPExists
        VCastR (CRVSubMult eq' _) -> case dx of
            TyCastR dv dco _ -> case x of
                ECastR _ rco -> case dv of
                    TySubMult _ dsc -> case inferLeastRoles sig ws of
                        HasLeastRoles rt lr -> case dsc of
                            SMRefl -> case eq' of {}
                            SMTrans _ _ -> case eq' of {}
                            SMOne{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPArr
                            SMArr{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPArr
                            SMAll{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPAll
                            SMPi{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym dco) NPPi
        VCastR (CRVNew _ _ _ _) -> case eq of {}
        VCastR (CRVCast _ _ _) -> case eq of {}
    Next x' st -> case eraseStepW sig x dx st of
        SimOneW rs -> case eq of Refl -> case rValueNoStep RVLit rs of {}
        SimZeroW eq' lt -> case n of
            Zero -> case notLtZero (ltLeTrans lt bound) of {}
            Succ n' -> case eq' of
                Refl -> case stripLitBound sig n' x' ws (ltSuccToLe (ltLeTrans lt bound)) (preserve sig ws x dx st) eq of
                    StrippedLit rest -> StrippedLit (StarStep (FieldReduces st) rest)

-- | Every closed expression of primitive type erasing to @RLit l@ reduces to @ELit l@ in strict fields.
stripLitCasts ::
    foreach (sig :: Sig) (x :: Expr) ->
    WfSig sig ->
    HasType sig [] x (TPrim p) ->
    eraseTerm x :~: RLit l ->
    StrippedLit sig x l
stripLitCasts sig x ws = stripLitBound sig (headCastWeight x) x ws (leRefl (headCastWeight x))

-- | Proof that every preceding strict slot in a 'FieldPath' is already a bare 'ELit'.
data FieldBare (ord :: List SlotTag) (fp :: FieldPath) where
    FBHere :: FieldBare (TagPrim : ord) (FHere rest)
    FBAfterPrim :: FieldBare ord fp -> FieldBare (TagPrim : ord) (FAfterPrim (ELit l) fp)
    FBAfterLazy :: LazySlot t -> FieldBare ord fp -> FieldBare (t : ord) (FAfterLazy x fp)
    FBAfterErased :: ErasedSlot t -> FieldBare ord fp -> FieldBare (t : ord) (FAfterErased fp)

-- | Lift a 'FieldBare' witness back to 'FieldReady'.
bareToReady :: FieldBare ord fp -> FieldReady ord fp
bareToReady FBHere = FRHere
bareToReady (FBAfterPrim rest) = FRAfterPrim Refl (bareToReady rest)
bareToReady (FBAfterLazy tag rest) = FRAfterLazy tag (bareToReady rest)
bareToReady (FBAfterErased tag rest) = FRAfterErased tag (bareToReady rest)

-- | Lift a single 'Step' at the focus of a bare 'FieldPath' into a 'FieldStep'.
bareFieldStep ::
    FieldBare ord fp ->
    Step sig g e e' ->
    FieldStep ELit (PrimFieldReduction sig g) ord (fillField fp e) (fillField fp e')
bareFieldStep FBHere st = FieldHere (FieldReduces st)
bareFieldStep (FBAfterPrim rest) st = FieldPastPrim (bareFieldStep rest st)
bareFieldStep (FBAfterLazy tag rest) st = FieldPastLazy tag (bareFieldStep rest st)
bareFieldStep (FBAfterErased tag rest) st = FieldPastErased tag (bareFieldStep rest st)

-- | Result of stripping silent casts from preceding strict fields of a constructor.
data BarePrefix sig g d j ts ord xs kos fp e0 where
    BarePrefix ::
        Is fp' ->
        FieldBare ord fp' ->
        StepsTo sig g (ECon d j ts ord xs kos (fillField fp e0)) (ECon d j ts ord xs kos (fillField fp' e0)) ->
        (foreach (h :: RTerm) -> eraseFieldCtx fp h :~: eraseFieldCtx fp' h) ->
        BarePrefix sig g d j ts ord xs kos fp e0

-- | Apply a 'PrimFieldReduction' trace at the head of a 'TagPrim' field list.
liftHeadPrim ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (x :: Expr) (y :: Expr) (rest :: List Expr) ->
    Star (PrimFieldReduction sig g) x y ->
    StepsTo sig g (ECon d j ts (TagPrim : ord) xs kos (x : rest)) (ECon d j ts (TagPrim : ord) xs kos (y : rest))
liftHeadPrim _ _ _ _ _ _ _ _ _ _ _ StarRefl = StarRefl
liftHeadPrim sig g d j ts ord xs kos x y rest (StarStep red more) = case red of
    FieldReduces st -> case stepTarget sig g x st of
        Is mid -> StarStep (SConField (FieldHere (FieldReduces st))) (liftHeadPrim sig g d j ts ord xs kos mid y rest more)
    FieldDropsCast drco -> case x of
        ECastR (ELit l) _ -> StarStep (SConField (FieldHere (FieldDropsCast drco))) (liftHeadPrim sig g d j ts ord xs kos (ELit l) y rest more)

-- | Lift constructor field steps past one leading primitive literal slot.
liftConPastPrim ::
    StepsTo sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2) ->
    StepsTo sig g (ECon d j ts (TagPrim : ord) xs kos (ELit l : es1)) (ECon d j ts (TagPrim : ord) xs kos (ELit l : es2))
liftConPastPrim StarRefl = StarRefl
liftConPastPrim (StarStep (SConField fs) more) = StarStep (SConField (FieldPastPrim fs)) (liftConPastPrim more)

-- | Lift constructor field steps past one leading lazy field slot.
liftConPastLazy ::
    LazySlot t ->
    StepsTo sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2) ->
    StepsTo sig g (ECon d j ts (t : ord) xs kos (x : es1)) (ECon d j ts (t : ord) xs kos (x : es2))
liftConPastLazy _ StarRefl = StarRefl
liftConPastLazy tag (StarStep (SConField fs) more) = StarStep (SConField (FieldPastLazy tag fs)) (liftConPastLazy tag more)

-- | Lift constructor field steps past one leading erased type or coercion slot.
liftConPastErased ::
    ErasedSlot t ->
    StepsTo sig g (ECon d j ts ord xs1 kos1 es1) (ECon d j ts ord xs1 kos1 es2) ->
    StepsTo sig g (ECon d j ts (t : ord) xs2 kos2 es1) (ECon d j ts (t : ord) xs2 kos2 es2)
liftConPastErased _ StarRefl = StarRefl
liftConPastErased tag (StarStep (SConField fs) more) = StarStep (SConField (FieldPastErased tag fs)) (liftConPastErased tag more)

-- | Strip silent casts from every 'FAfterPrim' field preceding the active slot in any coercion-free context.
stripFieldPrefixOpen ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (j :: Nat) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (fp :: FieldPath) (e0 :: Expr) ->
    WfSig sig ->
    OpenCtx sig g ->
    FieldReady (slotOrder slots) fp ->
    SlotsOk sig g slots xs kos (fillField fp e0) env ->
    BarePrefix sig g d j ts (slotOrder slots) xs kos fp e0
stripFieldPrefixOpen _ _ _ _ _ [] _ _ _ _ _ _ fr _ = case fr of {}
stripFieldPrefixOpen sig g d j ts (slot : slots) xs kos fp e0 ws nc fr ok = case slot of
    SPrimField _ -> case fp of
        FHere rest -> case fr of
            FRHere -> BarePrefix (Is (FHere rest)) FBHere StarRefl (\_ -> Refl)
        FAfterPrim x restFp -> case fr of
            FRAfterPrim eq restFr -> case ok of
                SlotsPrim dx srest -> case litVal x eq of
                    Is l -> case stripLitCastsOpenCtx sig g x ws nc dx eq of
                        OpenStrippedLit reds ->
                            let headSteps = liftHeadPrim sig g d j ts (slotOrder slots) xs kos x (ELit l) (fillField restFp e0) reds
                             in case stripFieldPrefixOpen sig g d j ts slots xs kos restFp e0 ws nc restFr srest of
                                    BarePrefix (Is fp') fb' tailSteps eqTail ->
                                        let allSteps = starTrans headSteps (liftConPastPrim tailSteps)
                                         in case eq of
                                                Refl ->
                                                    BarePrefix
                                                        (Is (FAfterPrim (ELit l) fp'))
                                                        (FBAfterPrim fb')
                                                        allSteps
                                                        (\h -> case eqTail h of Refl -> Refl)
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> case l of {}
        FAfterErased _ -> case fr of FRAfterErased e' _ -> case e' of {}
    SField _ _ -> case fp of
        FAfterLazy x restFp -> case fr of
            FRAfterLazy tag restFr -> case ok of
                SlotsField _ _ srest -> case stripFieldPrefixOpen sig g d j ts slots xs kos restFp e0 ws nc restFr srest of
                    BarePrefix (Is fp') fb' tailSteps eqTail ->
                        BarePrefix
                            (Is (FAfterLazy x fp'))
                            (FBAfterLazy tag fb')
                            (liftConPastLazy tag tailSteps)
                            (\h -> case eqTail h of Refl -> Refl)
        FAfterErased _ -> case fr of FRAfterErased e' _ -> disjointFields e' LazyTm
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEx k -> case k of
        KTy KClassSort h -> case isLiftedTypeHead h of
            True -> case fp of
                FAfterErased restFp -> case fr of
                    FRAfterErased tag restFr -> case ok of
                        SlotsEx _ srest -> case xs of
                            _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                                BarePrefix (Is fp') fb' tailSteps eqTail ->
                                    BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
                FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTy l
                FHere _ -> case fr of {}
                FAfterPrim _ _ -> case fr of {}
            False -> case fp of
                FAfterErased restFp -> case fr of
                    FRAfterErased tag restFr -> case ok of
                        SlotsEx _ srest -> case xs of
                            _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                                BarePrefix (Is fp') fb' tailSteps eqTail ->
                                    BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
                FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
                FHere _ -> case fr of {}
                FAfterPrim _ _ -> case fr of {}
        KTy (KClassVal _) _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyK l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
        KCoFun _ _ _ -> case fp of
            FAfterErased restFp -> case fr of
                FRAfterErased tag restFr -> case ok of
                    SlotsEx _ srest -> case xs of
                        _ : xs' -> case stripFieldPrefixOpen sig g d j ts slots xs' kos restFp e0 ws nc restFr srest of
                            BarePrefix (Is fp') fb' tailSteps eqTail ->
                                BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
            FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseTyArr l
            FHere _ -> case fr of {}
            FAfterPrim _ _ -> case fr of {}
    SEq _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEq _ srest -> case kos of
                    _ : kos' -> case stripFieldPrefixOpen sig g d j ts slots xs kos' restFp e0 ws nc restFr srest of
                        BarePrefix (Is fp') fb' tailSteps eqTail ->
                            BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SEqR _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsEqR _ srest -> case kos of
                    _ : kos' -> case stripFieldPrefixOpen sig g d j ts slots xs kos' restFp e0 ws nc restFr srest of
                        BarePrefix (Is fp') fb' tailSteps eqTail ->
                            BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
    SSizeOrd _ _ _ _ -> case fp of
        FAfterErased restFp -> case fr of
            FRAfterErased tag restFr -> case ok of
                SlotsSizeOrd _ srest -> case kos of
                    _ : kos' -> case stripFieldPrefixOpen sig g d j ts slots xs kos' restFp e0 ws nc restFr srest of
                        BarePrefix (Is fp') fb' tailSteps eqTail ->
                            BarePrefix (Is (FAfterErased fp')) (FBAfterErased tag fb') (liftConPastErased tag tailSteps) eqTail
        FAfterLazy _ _ -> case fr of FRAfterLazy l _ -> disjointFields EraseCo l
        FHere _ -> case fr of {}
        FAfterPrim _ _ -> case fr of {}
  where
    litVal :: foreach (y :: Expr) -> eraseTerm y :~: RLit l -> Is l
    litVal y eq = goLit (eraseTerm y) eq

    goLit :: foreach (r :: RTerm) -> r :~: RLit l -> Is l
    goLit (RLit l) Refl = Is l
    goLit (RVar _) eq = case eq of {}
    goLit (RLam _) eq = case eq of {}
    goLit (RApp _ _) eq = case eq of {}
    goLit (RBox _) eq = case eq of {}
    goLit (RUnbox _) eq = case eq of {}
    goLit (RCoLam _) eq = case eq of {}
    goLit (RCoApp _) eq = case eq of {}
    goLit (RCon _ _ _ _) eq = case eq of {}
    goLit (RCase _ _) eq = case eq of {}
    goLit (RCaseR _ _) eq = case eq of {}
    goLit (RCaseLit _ _ _ _) eq = case eq of {}
    goLit (RLet _ _) eq = case eq of {}
    goLit (RFix _) eq = case eq of {}
    goLit RAbsurd eq = case eq of {}

-- | Result of lifting one or more focus steps through a 'Context'.
data LiftedStep sig g q e e' where
    LiftedStep ::
        Is q' ->
        CtxReady q' ->
        StepsTo sig g (fill q e) (fill q' e') ->
        (foreach (h :: RTerm) -> eraseCtx q h :~: eraseCtx q' h) ->
        LiftedStep sig g q e e'

-- | Result of lifting one or more focus steps through a non-cast 'Context'.
data LiftedNonCast sig g q e e' where
    LiftedNonCast ::
        Is q' ->
        CtxReady q' ->
        NonCastSteps sig g (fill q e) (fill q' e') ->
        (foreach (h :: RTerm) -> eraseCtx q h :~: eraseCtx q' h) ->
        LiftedNonCast sig g q e e'

-- | Convert a 'NonCastSteps' trace into a plain 'StepsTo' trace.
ncsToSteps :: NonCastSteps sig g a b -> StepsTo sig g a b
ncsToSteps NCSRefl = StarRefl
ncsToSteps (NCSStep _ st rest) = StarStep st (ncsToSteps rest)

-- | Concatenate two 'NonCastSteps' traces.
ncsTrans :: NonCastSteps sig g a b -> NonCastSteps sig g b c -> NonCastSteps sig g a c
ncsTrans NCSRefl rest = rest
ncsTrans (NCSStep eq st more) rest = NCSStep eq st (ncsTrans more rest)

-- | Wrap every non-cast step of a trace in a nominal cast via 'SCastCong'.
liftCastNonCast :: foreach (co :: Co) -> NonCastSteps sig g a b -> StepsTo sig g (ECast a co) (ECast b co)
liftCastNonCast _ NCSRefl = StarRefl
liftCastNonCast co (NCSStep eq st rest) = StarStep (SCastCong eq st) (liftCastNonCast co rest)

-- | Wrap every non-cast step of a trace in a representational cast via 'SCastRCong'.
liftCastRNonCast :: foreach (rco :: RCo) -> NonCastSteps sig g a b -> StepsTo sig g (ECastR a rco) (ECastR b rco)
liftCastRNonCast _ NCSRefl = StarRefl
liftCastRNonCast rco (NCSStep eq st rest) = StarStep (SCastRCong eq st) (liftCastRNonCast rco rest)

-- | Every step from a constructor expression stays a constructor expression ('SConField').
conStepsNonCast ::
    StepsTo sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2) ->
    NonCastSteps sig g (ECon d j ts ord xs kos es1) (ECon d j ts ord xs kos es2)
conStepsNonCast StarRefl = NCSRefl
conStepsNonCast (StarStep st@(SConField _) rest) = NCSStep Refl st (conStepsNonCast rest)

-- | Apply a list of sub-multiplicity coercions from left to right.
applySubMults :: List SubMultCo -> Expr -> Expr
applySubMults [] x = x
applySubMults (c : cs) x = applySubMults cs (ESubMult x c)

-- | Outcome of normalizing the outer non-atomic sub-multiplicity wrappers of @ESubMult x sc@.
data TopSubMult sig g x sc r where
    TopSubMultNone ::
        HasType sig g x r ->
        NonCastSteps sig g (ESubMult x sc) x ->
        TopSubMult sig g x sc r
    TopSubMultAtom ::
        Is cs ->
        Is scAtom ->
        isAtomSubMult scAtom :~: True ->
        HasType sig g (ESubMult (applySubMults cs x) scAtom) r ->
        NonCastSteps sig g (ESubMult x sc) (ESubMult (applySubMults cs x) scAtom) ->
        TopSubMult sig g x sc r

-- | Reduce outer 'SMCoRefl'/'SMCoTrans' wrappers until none remain or an atomic coercion is outermost.
stripTopSubMult ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Expr) (sc :: SubMultCo) ->
    HasType sig g (ESubMult x sc) r ->
    TopSubMult sig g x sc r
stripTopSubMult _ _ _ (SMCoRefl _) (TySubMult dx SMRefl) = TopSubMultNone dx (NCSStep Refl SSubMultRefl NCSRefl)
stripTopSubMult _ _ _ sc@(SMCoOne _ _ _ _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult _ _ _ sc@(SMCoArr _ _ _ _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult _ _ _ sc@(SMCoAll _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult _ _ _ sc@(SMCoPi _ _ _ _ _) d = TopSubMultAtom (Is []) (Is sc) Refl d NCSRefl
stripTopSubMult sig g x (SMCoTrans c1 c2) (TySubMult dx (SMTrans dc1 dc2)) =
    case stripTopSubMult sig g (ESubMult x c1) c2 (TySubMult (TySubMult dx dc1) dc2) of
        TopSubMultNone d1 ncs2 -> case stripTopSubMult sig g x c1 d1 of
            TopSubMultNone dx' ncs1 -> TopSubMultNone dx' (NCSStep Refl SSubMultTrans (ncsTrans ncs2 ncs1))
            TopSubMultAtom cs scAtom eqAtom dAtom ncs1 -> TopSubMultAtom cs scAtom eqAtom dAtom (NCSStep Refl SSubMultTrans (ncsTrans ncs2 ncs1))
        TopSubMultAtom (Is cs2) scAtom eqAtom dAtom ncs2 ->
            TopSubMultAtom (Is (c1 : cs2)) scAtom eqAtom dAtom (NCSStep Refl SSubMultTrans ncs2)

-- | Result of lifting focus steps starting from an arbitrary expression @a@ whose erasure matches @qStart@.
data LiftedExprSteps sig g qStart a e' where
    LiftedExprSteps ::
        Is q' ->
        CtxReady q' ->
        StepsTo sig g a (fill q' e') ->
        (foreach (h :: RTerm) -> eraseCtx qStart h :~: eraseCtx q' h) ->
        LiftedExprSteps sig g qStart a e'

-- | Wrap every step of a trace in an atomic sub-multiplicity cast via 'SSubMultCong'.
liftSubMultAtomSteps ::
    foreach (sc :: SubMultCo) ->
    isAtomSubMult sc :~: True ->
    StepsTo sig g a b ->
    NonCastSteps sig g (ESubMult a sc) (ESubMult b sc)
liftSubMultAtomSteps _ _ StarRefl = NCSRefl
liftSubMultAtomSteps sc eq (StarStep st rest) = NCSStep Refl (SSubMultCong eq st) (liftSubMultAtomSteps sc eq rest)

-- | Lift a focus-step trace through one arbitrary 'SubMultCo' wrapper.
liftStepsSubMult ::
    foreach (sc :: SubMultCo) ->
    LiftedExprSteps sig g qStart a e' ->
    LiftedExprSteps sig g qStart (ESubMult a sc) e'
liftStepsSubMult (SMCoRefl _) (LiftedExprSteps q' rq' ss eq) =
    LiftedExprSteps q' rq' (StarStep SSubMultRefl ss) eq
liftStepsSubMult (SMCoTrans c1 c2) l =
    case liftStepsSubMult c2 (liftStepsSubMult c1 l) of
        LiftedExprSteps q' rq' ss eq -> LiftedExprSteps q' rq' (StarStep SSubMultTrans ss) eq
liftStepsSubMult sc@(SMCoOne _ _ _ _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq
liftStepsSubMult sc@(SMCoArr _ _ _ _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq
liftStepsSubMult sc@(SMCoAll _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq
liftStepsSubMult sc@(SMCoPi _ _ _ _ _) (LiftedExprSteps (Is q') rq' ss eq) =
    LiftedExprSteps (Is (SubMult q' sc)) (CRSubMult rq') (ncsToSteps (liftSubMultAtomSteps sc Refl ss)) eq

-- | Lift a focus-step trace through a left-nested list of 'SubMultCo' wrappers.
liftStepsSubMults ::
    foreach (cs :: List SubMultCo) ->
    LiftedExprSteps sig g qStart a e' ->
    LiftedExprSteps sig g qStart (applySubMults cs a) e'
liftStepsSubMults [] l = l
liftStepsSubMults (c : cs) l = liftStepsSubMults cs (liftStepsSubMult c l)

-- | Wrap every step of a trace in a strict size-subtyping cast via 'SCoerceSizeCong'.
liftCoerceSizeAtomSteps ::
    foreach (sc :: SizeSubEv) ->
    needsEvalSizeSub sc :~: True ->
    StepsTo sig g a b ->
    NonCastSteps sig g (ECoerceSize a sc) (ECoerceSize b sc)
liftCoerceSizeAtomSteps _ _ StarRefl = NCSRefl
liftCoerceSizeAtomSteps sc eq (StarStep st rest) = NCSStep Refl (SCoerceSizeCong eq st) (liftCoerceSizeAtomSteps sc eq rest)

-- | Wrap every step of a trace inside 'ECloseCo' via 'SCloseCoCong'.
liftCloseCoNonCast ::
    foreach (tgt :: CloseCoTarget) ->
    StepsTo sig (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) : g) a b ->
    NonCastSteps sig g (ECloseCo tgt a) (ECloseCo tgt b)
liftCloseCoNonCast _ StarRefl = NCSRefl
liftCloseCoNonCast tgt (StarStep st rest) = NCSStep Refl (SCloseCoCong st) (liftCloseCoNonCast tgt rest)

-- | Fuel bound for reducing a 'SizeSubEv' wrapper during step lifting.
sizeSubFuel :: SizeSubEv -> Nat
sizeSubFuel (SSubVar _) = Zero
sizeSubFuel (SubRefl _) = Succ Zero
sizeSubFuel (SubFun _ _ _ _ _) = Succ Zero
sizeSubFuel (SubDelay _ _ _ _ _ _ _) = Succ Zero
sizeSubFuel (SubCov _ _ _ _ _ _ _) = Succ Zero
sizeSubFuel (SubContra _ _ _ _ _ _ _) = Succ Zero
sizeSubFuel (SubCast sc _) = Succ (Succ (Succ (sizeSubFuel sc)))
sizeSubFuel (SubTrans s1 s2) = Succ (Succ (plus (sizeSubFuel s1) (sizeSubFuel s2)))

-- | Fuel bound for lifting a single focus step through any 'Context'.
ctxFuel :: Context -> Nat
ctxFuel Hole = Zero
ctxFuel (CtxIntAddLeft _ q _) = Succ (ctxFuel q)
ctxFuel (CtxIntAddRight _ _ q) = Succ (ctxFuel q)
ctxFuel (CtxPrimOp1Arg _ _ q) = Succ (ctxFuel q)
ctxFuel (CtxPrimOp2Left _ _ q _) = Succ (ctxFuel q)
ctxFuel (CtxPrimOp2Right _ _ _ q) = Succ (ctxFuel q)
ctxFuel (Fun q _) = Succ (ctxFuel q)
ctxFuel (Solo q _) = Succ (ctxFuel q)
ctxFuel (UTuple q _ _) = Succ (ctxFuel q)
ctxFuel (USum q _ _) = Succ (ctxFuel q)
ctxFuel (CtxTApp q _) = Succ (ctxFuel q)
ctxFuel (CtxCoApp q _) = Succ (ctxFuel q)
ctxFuel (CtxCoAppR q _) = Succ (ctxFuel q)
ctxFuel (CtxSizeOrdApp q _) = Succ (ctxFuel q)
ctxFuel (CtxSizeSubApp q _) = Succ (ctxFuel q)
ctxFuel (CtxForce _ _ q) = Succ (ctxFuel q)
ctxFuel (Cast q _) = Succ (ctxFuel q)
ctxFuel (CastR q _) = Succ (ctxFuel q)
ctxFuel (SubMult q _) = Succ (ctxFuel q)
ctxFuel (CoerceSize q sc) = Succ (plus (sizeSubFuel sc) (ctxFuel q))
ctxFuel (CloseCo _ q) = Succ (ctxFuel q)
ctxFuel (Pack _ _ q) = Succ (ctxFuel q)
ctxFuel (PrivateField _ _ q) = Succ (ctxFuel q)
ctxFuel (ObservedField _ q _) = Succ (ctxFuel q)
ctxFuel (ObservedCase _ _ q _ _) = Succ (ctxFuel q)
ctxFuel (UnpackNested _ q _ _) = Succ (ctxFuel q)
ctxFuel (UnpackCase _ q _ _) = Succ (ctxFuel q)
ctxFuel (Match q _ _ _) = Succ (ctxFuel q)
ctxFuel (CaseLit q _ _ _ _) = Succ (ctxFuel q)
ctxFuel (Case _ q _ _) = Succ (ctxFuel q)
ctxFuel (CaseR _ _ q _ _ _) = Succ (ctxFuel q)
ctxFuel (ConField _ _ _ _ _ _ _ q) = Succ (ctxFuel q)

-- | Arithmetic rearrangement proving 'SCoerceSizeTrans' strictly decreases 'ctxFuel'.
transFuelEq ::
    foreach (a :: Nat) (b :: Nat) (c :: Nat) ->
    plus b (Succ (plus a c)) :~: Succ (plus (plus a b) c)
transFuelEq a b c = case plusSucc b (plus a c) of
    Refl -> case plusAssoc b a c of
        Refl -> case plusComm b a of
            Refl -> Refl

-- | Whether a 'Context' has an outer 'Cast', 'CastR', 'SubMult', or 'CoerceSize' frame.
isCastCtx :: Context -> Bool
isCastCtx (Cast _ _) = True
isCastCtx (CastR _ _) = True
isCastCtx (SubMult _ _) = True
isCastCtx (CoerceSize _ _) = True
isCastCtx _ = False

-- | View a 'Context' as an outer nominal cast, representational cast, sub-multiplicity cast, size-subtyping cast, or non-cast frame.
type CtxCastView :: Context -> Type
data CtxCastView q where
    CtxNomCast :: foreach (q0 :: Context) (c :: Co) -> CtxCastView (Cast q0 c)
    CtxRepCast :: foreach (q0 :: Context) (r :: RCo) -> CtxCastView (CastR q0 r)
    CtxSubMult :: foreach (q0 :: Context) (sc :: SubMultCo) -> CtxCastView (SubMult q0 sc)
    CtxCoerceSize :: foreach (q0 :: Context) (sc :: SizeSubEv) -> CtxCastView (CoerceSize q0 sc)
    CtxNotCast :: isCastCtx q :~: False -> CtxCastView q

-- | Classify the outer frame of a 'Context' as a cast or non-cast.
ctxCastView :: foreach (q :: Context) -> CtxCastView q
ctxCastView (Cast q0 c) = CtxNomCast q0 c
ctxCastView (CastR q0 r) = CtxRepCast q0 r
ctxCastView (SubMult q0 sc) = CtxSubMult q0 sc
ctxCastView (CoerceSize q0 sc) = CtxCoerceSize q0 sc
ctxCastView Hole = CtxNotCast Refl
ctxCastView (CtxIntAddLeft _ _ _) = CtxNotCast Refl
ctxCastView (CtxIntAddRight _ _ _) = CtxNotCast Refl
ctxCastView (CtxPrimOp1Arg _ _ _) = CtxNotCast Refl
ctxCastView (CtxPrimOp2Left _ _ _ _) = CtxNotCast Refl
ctxCastView (CtxPrimOp2Right _ _ _ _) = CtxNotCast Refl
ctxCastView (Fun _ _) = CtxNotCast Refl
ctxCastView (Solo _ _) = CtxNotCast Refl
ctxCastView (UTuple _ _ _) = CtxNotCast Refl
ctxCastView (USum _ _ _) = CtxNotCast Refl
ctxCastView (CtxTApp _ _) = CtxNotCast Refl
ctxCastView (CtxCoApp _ _) = CtxNotCast Refl
ctxCastView (CtxCoAppR _ _) = CtxNotCast Refl
ctxCastView (CtxSizeOrdApp _ _) = CtxNotCast Refl
ctxCastView (CtxSizeSubApp _ _) = CtxNotCast Refl
ctxCastView (CtxForce _ _ _) = CtxNotCast Refl
ctxCastView (CloseCo _ _) = CtxNotCast Refl
ctxCastView (Pack _ _ _) = CtxNotCast Refl
ctxCastView (PrivateField _ _ _) = CtxNotCast Refl
ctxCastView (ObservedField _ _ _) = CtxNotCast Refl
ctxCastView (ObservedCase _ _ _ _ _) = CtxNotCast Refl
ctxCastView (UnpackNested _ _ _ _) = CtxNotCast Refl
ctxCastView (UnpackCase _ _ _ _) = CtxNotCast Refl
ctxCastView (Match _ _ _ _) = CtxNotCast Refl
ctxCastView (CaseLit _ _ _ _ _) = CtxNotCast Refl
ctxCastView (Case _ _ _ _) = CtxNotCast Refl
ctxCastView (CaseR _ _ _ _ _ _) = CtxNotCast Refl
ctxCastView (ConField _ _ _ _ _ _ _ _) = CtxNotCast Refl

-- | First-order congruence wrapper for the non-cast non-modifying evaluation frames.
data Wrap
    = WFun Expr
    | WIntAddLeft IntWidth Expr
    | WIntAddRight IntWidth Signed
    | WPrimOp1Arg IntWidth PrimOp1
    | WPrimOp2Left IntWidth PrimOp2 Expr
    | WPrimOp2Right IntWidth PrimOp2 PrimLit
    | WTApp Ty
    | WCoApp Co
    | WCoAppR RCo
    | WSizeOrdApp SizeOrdEv
    | WSizeSubApp SizeSubEv
    | WForce Ty SizeOrdEv
    | WPack Ty Ty
    | WPrivateField Ty Expr
    | WObservedField Ty Expr
    | WObservedCase Ty Expr Ty (List Expr)
    | WUnpackNested Ty Ty (List Expr)
    | WUnpackCase Ty Ty (List Expr)
    | WMatch Ty Expr Expr
    | WSolo Expr
    | WCaseUTuple Ty Expr
    | WCaseUSum Ty (List Expr)
    | WCaseLit Ty (List PrimLit) (List Expr) Expr
    | WCase Ty Ty (List Expr)

applyWrap :: Wrap -> Expr -> Expr
applyWrap (WIntAddLeft w b) e = EIntAdd w e b
applyWrap (WIntAddRight w n) e = EIntAdd w (ELit (LInt n)) e
applyWrap (WPrimOp1Arg w op) e = EPrimOp1 w op e
applyWrap (WPrimOp2Left w op b) e = EPrimOp2 w op e b
applyWrap (WPrimOp2Right w op l) e = EPrimOp2 w op (ELit l) e
applyWrap (WFun arg) x = EApp x arg
applyWrap (WTApp t) x = ETApp x t
applyWrap (WCoApp co) x = ECoApp x co
applyWrap (WCoAppR rco) x = ECoAppR x rco
applyWrap (WSizeOrdApp ev) x = ESizeOrdApp x ev
applyWrap (WSizeSubApp ev) x = ESizeSubApp x ev
applyWrap (WForce j ev) x = EForce j ev x
applyWrap (WPack s w) x = EPack s w x
applyWrap (WPrivateField s orig) x = EPrivateField s orig x
applyWrap (WObservedField s end) x = EObservedField s x end
applyWrap (WObservedCase s orig r arms) x = EObservedCase s orig x r arms
applyWrap (WUnpackNested s r arms) x = EUnpackNested s x r arms
applyWrap (WUnpackCase s r arms) x = EUnpackCase s x r arms
applyWrap (WMatch r m u) x = ECaseMatch x r m u
applyWrap (WSolo arm) x = ECaseSolo x arm
applyWrap (WCaseUTuple r arm) x = ECaseUTuple x r arm
applyWrap (WCaseUSum r arms) x = ECaseUSum x r arms
applyWrap (WCaseLit r ks arms def) x = ECaseLit x r ks arms def
applyWrap (WCase qm r arms) x = ECase qm x r arms

liftWrapNonCast ::
    forall sig g a b.
    foreach (w :: Wrap) ->
    StepsTo sig g a b ->
    NonCastSteps sig g (applyWrap w a) (applyWrap w b)
liftWrapNonCast _ StarRefl = NCSRefl
liftWrapNonCast w (StarStep st rest) = case liftWrapStep w st of
    WrappedStep eq st' -> NCSStep eq st' (liftWrapNonCast w rest)

data WrappedStep sig g w a b where
    WrappedStep :: isCast (applyWrap w a) :~: False -> Step sig g (applyWrap w a) (applyWrap w b) -> WrappedStep sig g w a b

liftWrapStep :: foreach (w :: Wrap) -> Step sig g a b -> WrappedStep sig g w a b
liftWrapStep (WIntAddLeft _ _) st = WrappedStep Refl (SIntAddLeft (FieldReduces st))
liftWrapStep (WIntAddRight _ _) st = WrappedStep Refl (SIntAddRight (FieldReduces st))
liftWrapStep (WPrimOp1Arg _ _) st = WrappedStep Refl (SPrimOp1Arg (FieldReduces st))
liftWrapStep (WPrimOp2Left _ _ _) st = WrappedStep Refl (SPrimOp2Left (FieldReduces st))
liftWrapStep (WPrimOp2Right _ _ _) st = WrappedStep Refl (SPrimOp2Right (FieldReduces st))
liftWrapStep (WFun _) st = WrappedStep Refl (SAppL st)
liftWrapStep (WTApp _) st = WrappedStep Refl (STAppL st)
liftWrapStep (WCoApp _) st = WrappedStep Refl (SCoAppL st)
liftWrapStep (WCoAppR _) st = WrappedStep Refl (SCoAppLR st)
liftWrapStep (WSizeOrdApp _) st = WrappedStep Refl (SSizeOrdAppL st)
liftWrapStep (WSizeSubApp _) st = WrappedStep Refl (SSizeSubAppL st)
liftWrapStep (WForce _ _) st = WrappedStep Refl (SForceCong st)
liftWrapStep (WPack _ _) st = WrappedStep Refl (SPackCong st)
liftWrapStep (WPrivateField _ _) st = WrappedStep Refl (SSuspendScrut st)
liftWrapStep (WObservedField _ _) st = WrappedStep Refl (SObservedFieldScrut st)
liftWrapStep (WObservedCase _ _ _ _) st = WrappedStep Refl (SObservedScrut st)
liftWrapStep (WUnpackNested _ _ _) st = WrappedStep Refl (SNestedScrut st)
liftWrapStep (WUnpackCase _ _ _) st = WrappedStep Refl (SOpenCaseScrut st)
liftWrapStep (WMatch _ _ _) st = WrappedStep Refl (SCaseMatchScrut st)
liftWrapStep (WSolo _) st = WrappedStep Refl (SCaseSoloScrut st)
liftWrapStep (WCaseUTuple _ _) st = WrappedStep Refl (SCaseUTupleScrut st)
liftWrapStep (WCaseUSum _ _) st = WrappedStep Refl (SCaseUSumScrut st)
liftWrapStep (WCaseLit _ _ _ _) st = WrappedStep Refl (SCaseLitScrut st)
liftWrapStep (WCase _ _ _) st = WrappedStep Refl (SCaseScrut st)

-- | Expose the first literal before stepping the second addend.
liftIntAddPrefix ::
    Star (PrimFieldReduction sig g) a a' ->
    NonCastSteps sig g (EIntAdd w a b) (EIntAdd w a' b)
liftIntAddPrefix StarRefl = NCSRefl
liftIntAddPrefix (StarStep s rest) = NCSStep Refl (SIntAddLeft s) (liftIntAddPrefix rest)

-- | Expose the first literal before stepping the second binary primitive operand.
liftPrimOp2Prefix ::
    Star (PrimFieldReduction sig g) a a' ->
    NonCastSteps sig g (EPrimOp2 w op a b) (EPrimOp2 w op a' b)
liftPrimOp2Prefix StarRefl = NCSRefl
liftPrimOp2Prefix (StarStep s rest) = NCSStep Refl (SPrimOp2Left s) (liftPrimOp2Prefix rest)

-- | Lift a single non-cast focus step through a non-cast 'Context', preserving the non-cast invariant.
liftNonCastSingle ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    OpenCtx sig g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    isCastCtx q :~: False ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedNonCast sig g q e e'
liftNonCastSingle _ _ _ Hole _ _ _ _ _ CRHole _ _ eqNotCast st = LiftedNonCast (Is Hole) CRHole (NCSStep eqNotCast st NCSRefl) (\_ -> Refl)
liftNonCastSingle sig g fuel (CtxIntAddLeft w q b) e e' ws nc bound (CRIntAddLeft rq) (TyIntAdd da _) _ eqNotCast st = case fuel of
    Zero -> case bound of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc bound) rq da eqNotCast st of
        LiftedStep (Is q') rq' ss eq ->
            LiftedNonCast (Is (CtxIntAddLeft w q' b)) (CRIntAddLeft rq') (liftWrapNonCast (WIntAddLeft w b) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxIntAddRight w a q) e e' ws nc bound (CRIntAddRight (Is n) eqA rq) (TyIntAdd da db) _ eqNotCast st = case fuel of
    Zero -> case bound of {}
    Succ fuel' -> case stripLitCastsOpenCtx sig g a ws nc da eqA of
        OpenStrippedLit pre -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc bound) rq db eqNotCast st of
            LiftedStep (Is q') rq' ss eq ->
                LiftedNonCast
                    (Is (CtxIntAddRight w (ELit (LInt n)) q'))
                    (CRIntAddRight (Is n) Refl rq')
                    (ncsTrans (liftIntAddPrefix pre) (liftWrapNonCast (WIntAddRight w n) ss))
                    (\h -> case eqA of Refl -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxPrimOp1Arg w op q) e e' ws nc bound (CRPrimOp1Arg rq) (TyPrimOp1 da) _ eqNotCast st = case fuel of
    Zero -> case bound of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc bound) rq da eqNotCast st of
        LiftedStep (Is q') rq' ss eq ->
            LiftedNonCast (Is (CtxPrimOp1Arg w op q')) (CRPrimOp1Arg rq') (liftWrapNonCast (WPrimOp1Arg w op) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxPrimOp2Left w op q b) e e' ws nc bound (CRPrimOp2Left rq) (TyPrimOp2 da _) _ eqNotCast st = case fuel of
    Zero -> case bound of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc bound) rq da eqNotCast st of
        LiftedStep (Is q') rq' ss eq ->
            LiftedNonCast (Is (CtxPrimOp2Left w op q' b)) (CRPrimOp2Left rq') (liftWrapNonCast (WPrimOp2Left w op b) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxPrimOp2Right w op a q) e e' ws nc bound (CRPrimOp2Right (Is l) eqA rq) (TyPrimOp2 da db) _ eqNotCast st = case fuel of
    Zero -> case bound of {}
    Succ fuel' -> case stripLitCastsOpenCtx sig g a ws nc da eqA of
        OpenStrippedLit pre -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc bound) rq db eqNotCast st of
            LiftedStep (Is q') rq' ss eq ->
                LiftedNonCast
                    (Is (CtxPrimOp2Right w op (ELit l) q'))
                    (CRPrimOp2Right (Is l) Refl rq')
                    (ncsTrans (liftPrimOp2Prefix pre) (liftWrapNonCast (WPrimOp2Right w op l) ss))
                    (\h -> case eqA of Refl -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (Fun q arg) e e' ws nc b (CRFun rq) d _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case d of
        TyApp df _ -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
            LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Fun q' arg)) (CRFun rq') (liftWrapNonCast (WFun arg) ss) (\h -> case eq h of Refl -> Refl)
        TyAppR df _ -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
            LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Fun q' arg)) (CRFun rq') (liftWrapNonCast (WFun arg) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxTApp q t) e e' ws nc b (CRTApp rq) (TyTApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxTApp q' t)) (CRTApp rq') (liftWrapNonCast (WTApp t) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxCoApp q co) e e' ws nc b (CRCoApp rq) (TyCoApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxCoApp q' co)) (CRCoApp rq') (liftWrapNonCast (WCoApp co) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxCoAppR q rco) e e' ws nc b (CRCoAppR rq) (TyCoAppR df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxCoAppR q' rco)) (CRCoAppR rq') (liftWrapNonCast (WCoAppR rco) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxSizeOrdApp q ev) e e' ws nc b (CRSizeOrdApp rq) (TySizeOrdApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxSizeOrdApp q' ev)) (CRSizeOrdApp rq') (liftWrapNonCast (WSizeOrdApp ev) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxSizeSubApp q ev) e e' ws nc b (CRSizeSubApp rq) (TySizeSubApp df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxSizeSubApp q' ev)) (CRSizeSubApp rq') (liftWrapNonCast (WSizeSubApp ev) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CtxForce j ev q) e e' ws nc b (CRForce rq) (TyForce df _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CtxForce j ev q')) (CRForce rq') (liftWrapNonCast (WForce j ev) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle _ _ _ (Cast _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle _ _ _ (CastR _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle _ _ _ (SubMult _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle _ _ _ (CoerceSize _ _) _ _ _ _ _ _ _ eqCtx _ _ = case eqCtx of {}
liftNonCastSingle sig g fuel (CloseCo tgt q) e e' ws nc b (CRCloseCo rq) (TyCloseCo _ dBody) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case isCastShift Zero e of
        Refl -> case liftSingleStepBound sig (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) : g) fuel' q (shiftE Zero e) (shiftE Zero e') ws (extendSizeCtx nc) (invLESucc b) rq dBody eqNotCast (stepWk sig Zero g e InsZ st) of
            LiftedStep (Is q') rq' ss eq ->
                LiftedNonCast
                    (Is (CloseCo tgt q'))
                    (CRCloseCo rq')
                    (liftCloseCoNonCast tgt ss)
                    (\h -> case eq (shiftRTerm Zero h) of Refl -> Refl)
liftNonCastSingle sig g fuel (Pack s w q) e e' ws nc b (CRPack rq) (TyPack _ _ df) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Pack s w q')) (CRPack rq') (liftWrapNonCast (WPack s w) ss) eq
liftNonCastSingle sig g fuel (PrivateField s orig q) e e' ws nc b (CRPrivateField rq) (TyPrivateField _ _ _ df _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (PrivateField s orig q')) (CRPrivateField rq') (liftWrapNonCast (WPrivateField s orig) ss) eq
liftNonCastSingle sig g fuel (ObservedField s q end) e e' ws nc b (CRObservedField rq) (TyObservedField _ df _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (ObservedField s q' end)) (CRObservedField rq') (liftWrapNonCast (WObservedField s end) ss) eq
liftNonCastSingle sig g fuel (ObservedCase s orig q r arms) e e' ws nc b (CRObservedCase rq) (TyObservedCase _ _ _ _ df _ _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (ObservedCase s orig q' r arms)) (CRObservedCase rq') (liftWrapNonCast (WObservedCase s orig r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (UnpackNested s q r arms) e e' ws nc b (CRUnpackNested rq) (TyUnpackNested _ _ _ df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (UnpackNested s q' r arms)) (CRUnpackNested rq') (liftWrapNonCast (WUnpackNested s r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (UnpackCase s q r arms) e e' ws nc b (CRUnpackCase rq) (TyUnpackCase _ _ _ df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (UnpackCase s q' r arms)) (CRUnpackCase rq') (liftWrapNonCast (WUnpackCase s r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (Match q r m u) e e' ws nc b (CRMatch rq) (TyCaseMatch df _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Match q' r m u)) (CRMatch rq') (liftWrapNonCast (WMatch r m u) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (Solo q arm) e e' ws nc b (CRSolo rq) (TyCaseSolo _ df _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Solo q' arm)) (CRSolo rq') (liftWrapNonCast (WSolo arm) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (UTuple q r arm) e e' ws nc b (CRUTuple rq) (TyCaseUTuple de _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq de eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (UTuple q' r arm)) (CRUTuple rq') (liftWrapNonCast (WCaseUTuple r arm) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (USum q r arms) e e' ws nc b (CRUSum rq) (TyCaseUSum de _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq de eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (USum q' r arms)) (CRUSum rq') (liftWrapNonCast (WCaseUSum r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CaseLit q r ks arms def) e e' ws nc b (CRCaseLit rq) (TyCaseLit df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (CaseLit q' r ks arms def)) (CRCaseLit rq') (liftWrapNonCast (WCaseLit r ks arms def) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (Case qm q r arms) e e' ws nc b (CRCase rq) (TyCase _ df _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> LiftedNonCast (Is (Case qm q' r arms)) (CRCase rq') (liftWrapNonCast (WCase qm r arms) ss) (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (CaseR qm i q co r arms) e e' ws nc b (CRCaseR rq) (TyCaseR _ df _ _ _ _ _ _) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq df eqNotCast st of
        LiftedStep (Is q') rq' ss eq -> case liftCaseRSteps sig g qm i (fill q e) (fill q' e') co r arms ss of
            CaseRSteps (Is co') css -> LiftedNonCast (Is (CaseR qm i q' co' r arms)) (CRCaseR rq') css (\h -> case eq h of Refl -> Refl)
liftNonCastSingle sig g fuel (ConField d j ts _ xs kos fp q) e e' ws nc b (CRConField fr rq) (TyCon ld lc _ ok) _ eqNotCast st = case fuel of
    Zero -> case b of {}
    Succ fuel' -> case algConsVal sig ld of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldTyping sig slots fp (fill q e) fr ok of
                FieldTyped dq -> case stripFieldPrefixOpen sig g d j ts slots xs kos fp (fill q e) ws nc fr ok of
                    BarePrefix (Is fp') fb' preSteps eqPre -> case liftSingleStepBound sig g fuel' q e e' ws nc (invLESucc b) rq dq eqNotCast st of
                        LiftedStep (Is q') rq' subSteps eqSub ->
                            let focusSteps = liftBareSteps d j ts (slotOrder slots) xs kos fp' fb' subSteps
                             in LiftedNonCast
                                    (Is (ConField d j ts (slotOrder slots) xs kos fp' q'))
                                    (CRConField (bareToReady fb') rq')
                                    (ncsTrans (conStepsNonCast preSteps) focusSteps)
                                    (\h -> case eqPre (eraseCtx q h) of Refl -> case eqSub h of Refl -> Refl)

-- | Fuse stacked cast frames under a nominal 'Cast' frame before lifting the focus step.
fuseCastBound ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (co :: Co) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    OpenCtx sig g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (ECast (fill q e) co) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g (Cast q co) e e'
fuseCastBound sig g fuel q c2 e e' ws nc b rq d eqNotCast st = case ctxCastView q of
    CtxNotCast eqCtx -> case nominalOperand d of
        CastOperand dq -> case liftNonCastSingle sig g fuel q e e' ws nc b rq dq eqCtx eqNotCast st of
            LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is (Cast q' c2)) (CRCast rq') (liftCastNonCast c2 ncs) eq
    CtxNomCast q0 c1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCast rq0 ->
                let dFused = preserveOpen sig g ws (ECast (ECast (fill q0 e) c1) c2) d SCastTrans
                 in case fuseCastBound sig g fuel' q0 (CoTrans c1 c2) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastTrans ss) eq
    CtxRepCast q0 r1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCastR rq0 ->
                let dFused = preserveOpen sig g ws (ECast (ECastR (fill q0 e) r1) c2) d SCastNomR
                 in case fuseCastRBound sig g fuel' q0 (RCoTrans r1 (RCoSub c2)) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastNomR ss) eq
    CtxSubMult q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRSubMult rq0 -> case nominalOperand d of
                CastOperand dsm@(TySubMult dq0 _) -> case stripTopSubMult sig g (fill q0 e) sc dsm of
                    TopSubMultNone _ ncs ->
                        let ss0 = liftCastNonCast c2 ncs
                            d0 = preserveStepsOpen sig g (ECast (ESubMult (fill q0 e) sc) c2) (ECast (fill q0 e) c2) ws d ss0
                         in case fuseCastBound sig g fuel' q0 c2 e e' ws nc (invLESucc b) rq0 d0 eqNotCast st of
                                LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (starTrans ss0 ss) eq
                    TopSubMultAtom (Is cs) (Is scAtom) eqAtom _ ncs ->
                        case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                            LiftedStep q0' rq0' ss0 eq0 ->
                                case liftStepsSubMults cs (LiftedExprSteps q0' rq0' ss0 eq0) of
                                    LiftedExprSteps (Is q1) rq1 ss1 eq1 ->
                                        LiftedStep
                                            (Is (Cast (SubMult q1 scAtom) c2))
                                            (CRCast (CRSubMult rq1))
                                            (liftCastNonCast c2 (ncsTrans ncs (liftSubMultAtomSteps scAtom eqAtom ss1)))
                                            eq1
    CtxCoerceSize q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCoerceSize rq0 -> case nominalOperand d of
                CastOperand (TyCoerceSize dq0 dsc) ->
                    let b0 = invLESucc b
                        x = fill q0 e
                        source = ECast (ECoerceSize x sc) c2
                     in case sc of
                            SSubVar _ -> case dsc of
                                SSubVarEv l -> noSizeSubLookup g (openNoCoer nc) l
                            SubRefl _ ->
                                let step = SCastCong Refl SCoerceSizeRefl
                                    d0 = preserveOpen sig g ws source d step
                                 in case fuseCastBound sig g fuel' q0 c2 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 d0 eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep step ss) eq
                            SubFun _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubDelay _ _ _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubCov _ _ _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubContra _ _ _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (Cast (CoerceSize q1 sc) c2)) (CRCast (CRCoerceSize rq1)) (liftCastNonCast c2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubTrans s1 s2 -> case transFuelEq (sizeSubFuel s1) (sizeSubFuel s2) (ctxFuel q0) of
                                Refl ->
                                    let step = SCastCong Refl SCoerceSizeTrans
                                        d0 = preserveOpen sig g ws source d step
                                     in case fuseCastBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) c2 e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) d0 eqNotCast st of
                                            LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep step ss) eq
                            SubCast sc0 c ->
                                let c1 = CoSym (CoSizeSubL c)
                                    cOut = CoSizeSubR c
                                 in case plusSucc (sizeSubFuel sc0) (ctxFuel q0) of
                                        Refl ->
                                            let bInner = leTrans (leSuccR (leRefl (Succ (Succ (plus (sizeSubFuel sc0) (ctxFuel q0)))))) b0
                                                step = SCastCong Refl SCoerceSizeCast
                                                d0 = preserveOpen sig g ws source d step
                                                d' = preserveOpen sig g ws (ECast (ECast (ECoerceSize (ECast x c1) sc0) cOut) c2) d0 SCastTrans
                                             in case fuseCastBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) (CoTrans cOut c2) e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep step (StarStep SCastTrans ss)) eq

-- | Fuse stacked cast frames under a representational 'CastR' frame before lifting the focus step.
fuseCastRBound ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (rco :: RCo) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    OpenCtx sig g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (ECastR (fill q e) rco) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g (CastR q rco) e e'
fuseCastRBound sig g fuel q r2 e e' ws nc b rq d eqNotCast st = case ctxCastView q of
    CtxNotCast eqCtx -> case representationalOperand d of
        CastOperand dq -> case liftNonCastSingle sig g fuel q e e' ws nc b rq dq eqCtx eqNotCast st of
            LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is (CastR q' r2)) (CRCastR rq') (liftCastRNonCast r2 ncs) eq
    CtxNomCast q0 c1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCast rq0 ->
                let dFused = preserveOpen sig g ws (ECastR (ECast (fill q0 e) c1) r2) d SCastRNom
                 in case fuseCastRBound sig g fuel' q0 (RCoTrans (RCoSub c1) r2) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastRNom ss) eq
    CtxRepCast q0 r1 -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCastR rq0 ->
                let dFused = preserveOpen sig g ws (ECastR (ECastR (fill q0 e) r1) r2) d SCastRTrans
                 in case fuseCastRBound sig g fuel' q0 (RCoTrans r1 r2) e e' ws nc (invLESucc b) rq0 dFused eqNotCast st of
                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCastRTrans ss) eq
    CtxSubMult q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRSubMult rq0 -> case representationalOperand d of
                CastOperand dsm@(TySubMult dq0 _) -> case stripTopSubMult sig g (fill q0 e) sc dsm of
                    TopSubMultNone _ ncs ->
                        let ss0 = liftCastRNonCast r2 ncs
                            d0 = preserveStepsOpen sig g (ECastR (ESubMult (fill q0 e) sc) r2) (ECastR (fill q0 e) r2) ws d ss0
                         in case fuseCastRBound sig g fuel' q0 r2 e e' ws nc (invLESucc b) rq0 d0 eqNotCast st of
                                LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (starTrans ss0 ss) eq
                    TopSubMultAtom (Is cs) (Is scAtom) eqAtom _ ncs ->
                        case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                            LiftedStep q0' rq0' ss0 eq0 ->
                                case liftStepsSubMults cs (LiftedExprSteps q0' rq0' ss0 eq0) of
                                    LiftedExprSteps (Is q1) rq1 ss1 eq1 ->
                                        LiftedStep
                                            (Is (CastR (SubMult q1 scAtom) r2))
                                            (CRCastR (CRSubMult rq1))
                                            (liftCastRNonCast r2 (ncsTrans ncs (liftSubMultAtomSteps scAtom eqAtom ss1)))
                                            eq1
    CtxCoerceSize q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCoerceSize rq0 -> case representationalOperand d of
                CastOperand (TyCoerceSize dq0 dsc) ->
                    let b0 = invLESucc b
                        x = fill q0 e
                        source = ECastR (ECoerceSize x sc) r2
                     in case sc of
                            SSubVar _ -> case dsc of
                                SSubVarEv l -> noSizeSubLookup g (openNoCoer nc) l
                            SubRefl _ ->
                                let step = SCastRCong Refl SCoerceSizeRefl
                                    d0 = preserveOpen sig g ws source d step
                                 in case fuseCastRBound sig g fuel' q0 r2 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 d0 eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep step ss) eq
                            SubFun _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubDelay _ _ _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubCov _ _ _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubContra _ _ _ _ _ _ _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep (Is (CastR (CoerceSize q1 sc) r2)) (CRCastR (CRCoerceSize rq1)) (liftCastRNonCast r2 (liftCoerceSizeAtomSteps sc Refl ss0)) eq0
                            SubTrans s1 s2 -> case transFuelEq (sizeSubFuel s1) (sizeSubFuel s2) (ctxFuel q0) of
                                Refl ->
                                    let step = SCastRCong Refl SCoerceSizeTrans
                                        d0 = preserveOpen sig g ws source d step
                                     in case fuseCastRBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) r2 e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) d0 eqNotCast st of
                                            LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep step ss) eq
                            SubCast sc0 c ->
                                let c1 = CoSym (CoSizeSubL c)
                                    cOut = CoSizeSubR c
                                 in case plusSucc (sizeSubFuel sc0) (ctxFuel q0) of
                                        Refl ->
                                            let bInner = leTrans (leSuccR (leRefl (Succ (Succ (plus (sizeSubFuel sc0) (ctxFuel q0)))))) b0
                                                step = SCastRCong Refl SCoerceSizeCast
                                                d0 = preserveOpen sig g ws source d step
                                                d' = preserveOpen sig g ws (ECastR (ECast (ECoerceSize (ECast x c1) sc0) cOut) r2) d0 SCastRNom
                                             in case fuseCastRBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) (RCoTrans (RCoSub cOut) r2) e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep step (StarStep SCastRNom ss)) eq

-- | Fuel-bounded single-step lifter across any 'Context' in a coercion-free context.
liftSingleStepBound ::
    foreach (sig :: Sig) (g :: List Entry) (fuel :: Nat) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    OpenCtx sig g ->
    LE (ctxFuel q) fuel ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g q e e'
liftSingleStepBound sig g fuel q e e' ws nc b rq d eqNotCast st = case ctxCastView q of
    CtxNotCast eqCtx -> case liftNonCastSingle sig g fuel q e e' ws nc b rq d eqCtx eqNotCast st of
        LiftedNonCast (Is q') rq' ncs eq -> LiftedStep (Is q') rq' (ncsToSteps ncs) eq
    CtxNomCast q0 co -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of CRCast rq0 -> fuseCastBound sig g fuel' q0 co e e' ws nc (invLESucc b) rq0 d eqNotCast st
    CtxRepCast q0 rco -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of CRCastR rq0 -> fuseCastRBound sig g fuel' q0 rco e e' ws nc (invLESucc b) rq0 d eqNotCast st
    CtxSubMult q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRSubMult rq0 -> case d of
                TySubMult dq0 _ -> case liftSingleStepBound sig g fuel' q0 e e' ws nc (invLESucc b) rq0 dq0 eqNotCast st of
                    LiftedStep q0' rq0' ss0 eq0 ->
                        case liftStepsSubMult sc (LiftedExprSteps q0' rq0' ss0 eq0) of
                            LiftedExprSteps q1 rq1 ss1 eq1 -> LiftedStep q1 rq1 ss1 eq1
    CtxCoerceSize q0 sc -> case fuel of
        Zero -> case b of {}
        Succ fuel' -> case rq of
            CRCoerceSize rq0 ->
                let b0 = invLESucc b
                 in case sc of
                        SSubVar _ -> case d of
                            TyCoerceSize _ (SSubVarEv l) -> noSizeSubLookup g (openNoCoer nc) l
                        SubRefl _ -> case d of
                            TyCoerceSize dq0 (SSubRefl _) ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCoerceSizeRefl ss) eq
                        SubFun _ _ _ _ _ -> case d of
                            TyCoerceSize dq0 _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep
                                            (Is (CoerceSize q1 sc))
                                            (CRCoerceSize rq1)
                                            (ncsToSteps (liftCoerceSizeAtomSteps sc Refl ss0))
                                            eq0
                        SubDelay _ _ _ _ _ _ _ -> case d of
                            TyCoerceSize dq0 _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep
                                            (Is (CoerceSize q1 sc))
                                            (CRCoerceSize rq1)
                                            (ncsToSteps (liftCoerceSizeAtomSteps sc Refl ss0))
                                            eq0
                        SubCov _ _ _ _ _ _ _ -> case d of
                            TyCoerceSize dq0 _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep
                                            (Is (CoerceSize q1 sc))
                                            (CRCoerceSize rq1)
                                            (ncsToSteps (liftCoerceSizeAtomSteps sc Refl ss0))
                                            eq0
                        SubContra _ _ _ _ _ _ _ -> case d of
                            TyCoerceSize dq0 _ ->
                                case liftSingleStepBound sig g fuel' q0 e e' ws nc (leTrans (leSuccR (leRefl (ctxFuel q0))) b0) rq0 dq0 eqNotCast st of
                                    LiftedStep (Is q1) rq1 ss0 eq0 ->
                                        LiftedStep
                                            (Is (CoerceSize q1 sc))
                                            (CRCoerceSize rq1)
                                            (ncsToSteps (liftCoerceSizeAtomSteps sc Refl ss0))
                                            eq0
                        SubTrans s1 s2 -> case d of
                            TyCoerceSize dq0 (SSubTrans ds1 ds2) -> case transFuelEq (sizeSubFuel s1) (sizeSubFuel s2) (ctxFuel q0) of
                                Refl ->
                                    case liftSingleStepBound sig g fuel' (CoerceSize (CoerceSize q0 s1) s2) e e' ws nc b0 (CRCoerceSize (CRCoerceSize rq0)) (TyCoerceSize (TyCoerceSize dq0 ds1) ds2) eqNotCast st of
                                        LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCoerceSizeTrans ss) eq
                        SubCast sc0 co -> case d of
                            TyCoerceSize dq0 (SSubCast dsc0 dco ka1 _ kb2) ->
                                let c1 = CoSym (CoSizeSubL co)
                                    cOut = CoSizeSubR co
                                    d' = TyCast (TyCoerceSize (TyCast dq0 (CSym (CSizeSubL dco)) (liftedResult ka1)) dsc0) (CSizeSubR dco) (liftedResult kb2)
                                 in case plusSucc (sizeSubFuel sc0) (ctxFuel q0) of
                                        Refl ->
                                            let bInner = leTrans (leSuccR (leRefl (Succ (Succ (plus (sizeSubFuel sc0) (ctxFuel q0)))))) b0
                                             in case fuseCastBound sig g fuel' (CoerceSize (Cast q0 c1) sc0) cOut e e' ws nc bInner (CRCoerceSize (CRCast rq0)) d' eqNotCast st of
                                                    LiftedStep (Is q') rq' ss eq -> LiftedStep (Is q') rq' (StarStep SCoerceSizeCast ss) eq

-- | Lift a single non-cast focus step through any 'Context' in a coercion-free context, fusing stacked casts and stripping strict-field casts as needed.
liftSingleStepOpen ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    OpenCtx sig g ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    isCast e :~: False ->
    Step sig g e e' ->
    LiftedStep sig g q e e'
liftSingleStepOpen sig g q e e' ws nc = liftSingleStepBound sig g (ctxFuel q) q e e' ws nc (leRefl (ctxFuel q))

-- | Result of lifting 'StepsTo' through 'SCaseRScrut', updating the nominal scrutinee coercion.
data CaseRSteps sig g qm i a b co r arms where
    CaseRSteps ::
        Is co' ->
        NonCastSteps sig g (ECaseR qm i a co r arms) (ECaseR qm i b co' r arms) ->
        CaseRSteps sig g qm i a b co r arms

liftCaseRSteps ::
    foreach (sig :: Sig) (g :: List Entry) (qm :: Ty) (i :: Ty) (a :: Expr) (b :: Expr) (co :: Co) (r :: Ty) (arms :: List Expr) ->
    StepsTo sig g a b ->
    CaseRSteps sig g qm i a b co r arms
liftCaseRSteps _ _ _ _ _ _ co _ _ StarRefl = CaseRSteps (Is co) NCSRefl
liftCaseRSteps sig g qm i a b co r arms (StarStep st rest) = case stepTarget sig g a st of
    Is mid -> case liftCaseRSteps sig g qm i mid b (CoTrans co (CoStep a mid)) r arms rest of
        CaseRSteps (Is co') more -> CaseRSteps (Is co') (NCSStep Refl (SCaseRScrut st) more)

-- | Lift 'StepsTo' inside the focus of a bare 'FieldPath' via 'SConField'.
liftBareSteps ::
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (fp :: FieldPath) ->
    FieldBare ord fp ->
    StepsTo sig g a b ->
    NonCastSteps sig g (ECon d j ts ord xs kos (fillField fp a)) (ECon d j ts ord xs kos (fillField fp b))
liftBareSteps _ _ _ _ _ _ _ _ StarRefl = NCSRefl
liftBareSteps d j ts ord xs kos fp fb (StarStep st rest) =
    NCSStep Refl (SConField (bareFieldStep fb st)) (liftBareSteps d j ts ord xs kos fp fb rest)

-- | Lift an entire non-cast 'NonCastSteps' trace through any 'Context' in a coercion-free context.
liftStepsOpen ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    WfCtx sig (relCtx g) ->
    NoCoer g ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    NonCastSteps sig g e e' ->
    LiftedStep sig g q e e'
liftStepsOpen sig g q e e' ws wg nc = liftStepsOpenCtx sig g q e e' ws (OpenCtx wg nc)

liftStepsOpenCtx ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    OpenCtx sig g ->
    CtxReady q ->
    HasType sig g (fill q e) r ->
    NonCastSteps sig g e e' ->
    LiftedStep sig g q e e'
liftStepsOpenCtx _ _ q _ _ _ _ rq _ NCSRefl = LiftedStep (Is q) rq StarRefl (\_ -> Refl)
liftStepsOpenCtx sig g q e e' ws nc rq d (NCSStep eqNotCast st rest) = case stepTarget sig g e st of
    Is mid -> case liftSingleStepOpen sig g q e mid ws nc rq d eqNotCast st of
        LiftedStep (Is q1) rq1 ss1 eq1 ->
            let d1 = preserveStepsOpen sig g (fill q e) (fill q1 mid) ws d ss1
             in case liftStepsOpenCtx sig g q1 mid e' ws nc rq1 d1 rest of
                    LiftedStep (Is q2) rq2 ss2 eq2 ->
                        LiftedStep (Is q2) rq2 (starTrans ss1 ss2) (\h -> case eq1 h of Refl -> eq2 h)

-- | Lift an entire non-cast 'NonCastSteps' trace through any closed 'Context'.
liftSteps ::
    foreach (sig :: Sig) (q :: Context) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    CtxReady q ->
    HasType sig [] (fill q e) r ->
    NonCastSteps sig [] e e' ->
    LiftedStep sig [] q e e'
liftSteps sig q e e' ws = liftStepsOpen sig [] q e e' ws EmptyCtx NCNil

-- | Convert an 'Occurrence.Field' into a first-order 'FieldPath' and 'FieldReady'.
data FromField ord es e where
    FromField :: Is fp -> FieldReady ord fp -> fillField fp e :~: es -> FromField ord es e

fromField ::
    foreach (ord :: List SlotTag) (es :: List Expr) (e :: Expr) ->
    Field sig g ord es e ->
    FromField ord es e
fromField (_ : _) (_ : rest) _ Selected = FromField (Is (FHere rest)) FRHere Refl
fromField (_ : ord) (x : es) e (AfterLiteral _ _ eq rest) = case fromField ord es e rest of
    FromField (Is fp) fr Refl -> FromField (Is (FAfterPrim x fp)) (FRAfterPrim eq fr) Refl
fromField (_ : ord) (x : es) e (AfterLazy tag rest) = case fromField ord es e rest of
    FromField (Is fp) fr Refl -> FromField (Is (FAfterLazy x fp)) (FRAfterLazy tag fr) Refl
fromField (_ : ord) es e (AfterErased tag rest) = case fromField ord es e rest of
    FromField (Is fp) fr Refl -> FromField (Is (FAfterErased fp)) (FRAfterErased tag fr) Refl

-- | Convert any 'Occurrence.Active' witness into a first-order 'Context' and 'CtxReady'.
data FromActive e i where
    FromActive :: Is q -> CtxReady q -> fill q (EVar i) :~: e -> FromActive e i

fromActiveContext ::
    foreach (e :: Expr) (i :: Nat) ->
    Active sig g e a i ->
    FromActive e i
fromActiveContext _ _ (At _) = FromActive (Is Hole) CRHole Refl
fromActiveContext e i (UnderCloseCo _ sub) = case e of
    ECloseCo tgt body -> case fromActiveContext body (Succ i) sub of
        FromActive (Is q) rq Refl -> FromActive (Is (CloseCo tgt q)) (CRCloseCo rq) Refl
fromActiveContext e i (Through _ edge sub) = case edge of
    IntAddLeft -> case e of
        EIntAdd w a b -> case fromActiveContext a i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxIntAddLeft w q b)) (CRIntAddLeft rq) Refl
    IntAddRight n eq -> case e of
        EIntAdd w a b -> case fromActiveContext b i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxIntAddRight w a q)) (CRIntAddRight n eq rq) Refl
    PrimOp1Arg -> case e of
        EPrimOp1 w op a -> case fromActiveContext a i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxPrimOp1Arg w op q)) (CRPrimOp1Arg rq) Refl
    PrimOp2Left -> case e of
        EPrimOp2 w op a b -> case fromActiveContext a i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxPrimOp2Left w op q b)) (CRPrimOp2Left rq) Refl
    PrimOp2Right l eq -> case e of
        EPrimOp2 w op a b -> case fromActiveContext b i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxPrimOp2Right w op a q)) (CRPrimOp2Right l eq rq) Refl
    Function -> case e of
        EApp f arg -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Fun q arg)) (CRFun rq) Refl
    TypeFunction -> case e of
        ETApp f t -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxTApp q t)) (CRTApp rq) Refl
    CoFunction -> case e of
        ECoApp f co -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxCoApp q co)) (CRCoApp rq) Refl
    RepCoFunction -> case e of
        ECoAppR f rco -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxCoAppR q rco)) (CRCoAppR rq) Refl
    SizeOrdFunction -> case e of
        ESizeOrdApp f ev -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxSizeOrdApp q ev)) (CRSizeOrdApp rq) Refl
    SizeSubFunction -> case e of
        ESizeSubApp f ev -> case fromActiveContext f i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxSizeSubApp q ev)) (CRSizeSubApp rq) Refl
    ForceScrut -> case e of
        EForce j ev inner -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CtxForce j ev q)) (CRForce rq) Refl
    NomCast -> case e of
        ECast inner co -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Cast q co)) (CRCast rq) Refl
    RepCast -> case e of
        ECastR inner rco -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CastR q rco)) (CRCastR rq) Refl
    SubMultCast -> case e of
        ESubMult inner sc -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (SubMult q sc)) (CRSubMult rq) Refl
    SizeSubCast -> case e of
        ECoerceSize inner sc -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CoerceSize q sc)) (CRCoerceSize rq) Refl
    Payload -> case e of
        EPack s w inner -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Pack s w q)) (CRPack rq) Refl
    PrivateCursor -> case e of
        EPrivateField s orig cur -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (PrivateField s orig q)) (CRPrivateField rq) Refl
    ObservedCursor -> case e of
        EObservedField s cur end -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (ObservedField s q end)) (CRObservedField rq) Refl
    ObservedScrut -> case e of
        EObservedCase s orig cur r arms -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (ObservedCase s orig q r arms)) (CRObservedCase rq) Refl
    NestedScrut -> case e of
        EUnpackNested s cur r arms -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (UnpackNested s q r arms)) (CRUnpackNested rq) Refl
    PackageScrut -> case e of
        EUnpackCase s cur r arms -> case fromActiveContext cur i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (UnpackCase s q r arms)) (CRUnpackCase rq) Refl
    MatchScrut -> case e of
        ECaseMatch inner r m u -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Match q r m u)) (CRMatch rq) Refl
    SoloScrut -> case e of
        ECaseSolo inner arm -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Solo q arm)) (CRSolo rq) Refl
    UTupleScrut -> case e of
        ECaseUTuple inner r arm -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (UTuple q r arm)) (CRUTuple rq) Refl
    USumScrut -> case e of
        ECaseUSum inner r arms -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (USum q r arms)) (CRUSum rq) Refl
    LiteralScrut -> case e of
        ECaseLit inner r ks arms def -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CaseLit q r ks arms def)) (CRCaseLit rq) Refl
    CaseScrut -> case e of
        ECase qm inner r arms -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (Case qm q r arms)) (CRCase rq) Refl
    RetainedScrut -> case e of
        ECaseR qm t inner co r arms -> case fromActiveContext inner i sub of
            FromActive (Is q) rq Refl -> FromActive (Is (CaseR qm t q co r arms)) (CRCaseR rq) Refl
    PrimitiveField fld -> case e of
        ECon d j ts ord xs kos es -> case fieldTarget es fld of
            Is subExpr -> case fromField ord es subExpr fld of
                FromField (Is fp) fr Refl -> case fromActiveContext subExpr i sub of
                    FromActive (Is q) rq Refl -> FromActive (Is (ConField d j ts ord xs kos fp q)) (CRConField fr rq) Refl
  where
    fieldTarget :: foreach (es :: List Expr) -> Field sig g ord es subE -> Is subE
    fieldTarget es fld = case fld of
        Selected -> case es of x : _ -> Is x
        AfterLiteral _ _ _ rest -> case es of _ : xs -> fieldTarget xs rest
        AfterLazy _ rest -> case es of _ : xs -> fieldTarget xs rest
        AfterErased _ rest -> fieldTarget es rest

-- | Cursor tracking one demanded package occurrence across any of the 17 contexts.
data FocusCursor sig f k a r orig cur q where
    FocusCursor ::
        HasType sig [] orig (TExists f k a) ->
        HasType sig [] cur (TExists f k a) ->
        StepsTo sig [] orig cur ->
        HasType sig [ETerm a, EType k] (fill q (EVar Zero)) (shiftTy Zero (shiftTy Zero r)) ->
        CtxReady q ->
        FocusCursor sig f k a r orig cur q

-- | Result of entering a 'FocusCursor' directly from 'Occurrence.Active'.
data EnteredFocus sig f k a r p e where
    EnteredFocus ::
        Is q ->
        FocusCursor sig f k a r p p q ->
        fill q (EVar Zero) :~: e ->
        EnteredFocus sig f k a r p e

-- | Enter a 'FocusCursor' from an exhaustive 'Occurrence.Active' witness.
fromActive ::
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig [] p (TExists f k a) ->
    HasType sig [ETerm a, EType k] e (shiftTy Zero (shiftTy Zero r)) ->
    Active sig [ETerm a, EType k] e (shiftTy Zero (shiftTy Zero r)) Zero ->
    EnteredFocus sig f k a r p e
fromActive _ e dp de act = case fromActiveContext e Zero act of
    FromActive (Is q) rq Refl -> EnteredFocus (Is q) (FocusCursor dp dp StarRefl de rq) Refl

-- | Forward simulation for one source step of the focused package.
data AdvancedFocus sig f k a r p c n q where
    AdvancedFocus ::
        FocusCursor sig f k a r p n q ->
        OptStep RStep (runtimeAt p q (eraseTerm c)) (runtimeAt p q (eraseTerm n)) ->
        AdvancedFocus sig f k a r p c n q

-- | Advance the active package by one typed step; inactive siblings stay at @orig@.
advance ::
    foreach (sig :: Sig) (p :: Expr) (c :: Expr) (n :: Expr) (q :: Context) ->
    WfSig sig ->
    FocusCursor sig f k a r p c q ->
    Step sig [] c n ->
    AdvancedFocus sig f k a r p c n q
advance sig p c n q ws (FocusCursor dp dc trace db rq) st =
    let next = FocusCursor dp (preserve sig ws c dc st) (starSnoc trace st) db rq
     in case eraseStep sig c dc st of
            OptZero -> AdvancedFocus next OptZero
            OptOne runtime -> AdvancedFocus next (OptOne (runtimeStep p q rq runtime))

-- | Multi-step forward simulation for the focused package.
data AdvancedFocusSteps sig f k a r p c n q where
    AdvancedFocusSteps ::
        FocusCursor sig f k a r p n q ->
        RStepsTo (runtimeAt p q (eraseTerm c)) (runtimeAt p q (eraseTerm n)) ->
        AdvancedFocusSteps sig f k a r p c n q

-- | Advance the active package along a multi-step typed trace.
advanceSteps ::
    foreach (sig :: Sig) (p :: Expr) (c :: Expr) (n :: Expr) (q :: Context) ->
    WfSig sig ->
    FocusCursor sig f k a r p c q ->
    StepsTo sig [] c n ->
    AdvancedFocusSteps sig f k a r p c n q
advanceSteps _ _ _ _ _ _ cur StarRefl = AdvancedFocusSteps cur StarRefl
advanceSteps sig p c n q ws cur (StarStep st rest) = case stepTarget sig [] c st of
    Is mid -> case advance sig p c mid q ws cur st of
        AdvancedFocus cur1 opt -> case advanceSteps sig p mid n q ws cur1 rest of
            AdvancedFocusSteps cur2 rs -> case opt of
                OptZero -> AdvancedFocusSteps cur2 rs
                OptOne r1 -> AdvancedFocusSteps cur2 (StarStep r1 rs)

-- | Lift @StepsTo sig g p t@ into @NonCastSteps sig g (EObservedField schema p t) (EObservedField schema t t)@.
observedSteps ::
    foreach (sig :: Sig) (g :: List Entry) (schema :: Ty) (p :: Expr) (t :: Expr) ->
    StepsTo sig g p t ->
    NonCastSteps sig g (EObservedField schema p t) (EObservedField schema t t)
observedSteps _ _ _ _ _ StarRefl = NCSRefl
observedSteps sig g schema p t (StarStep st rest) = case stepTarget sig g p st of
    Is mid -> NCSStep Refl (SObservedFieldScrut st) (observedSteps sig g schema mid t rest)

-- | Extract the authenticated witness and kind from a closed 'PackedWitness'.
data CheckedWitness sig k w where
    CheckedWitness :: Is w -> HasKind sig [] w k -> CheckedWitness sig k w

checkedWitness ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (t :: Expr) ->
    WfSig sig ->
    HasType sig [] t (TExists f k a) ->
    PackedWitness sig [] t (TExists f k a) w ->
    CheckedWitness sig k w
checkedWitness _ _ _ _ (EPack _ w _) _ (TyPack _ kw _) (BareWitness _) = CheckedWitness (Is w) kw
checkedWitness sig _ k a (ECastR (EPack (TExists f1 k1 b1) w x) co) ws (TyCastR dp@TyPack{} dc (RuntimeType _ kt)) (CastWitness v _) =
    case kt of
        kt'@KExists{} ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) (EPack (TExists f1 k1 b1) w x) co
             in case pushedPackageTyping sig f1 k1 b1 k a w x co ws v dp kt' dc of
                    (kw, _) -> CheckedWitness (Is (adjustPackWitness k w marker)) kw

-- | Closed result after releasing an authenticated witness across any of the 17 contexts.
data ReleasedFocus sig f k a r p t q where
    ReleasedFocus ::
        Is out ->
        Is w ->
        HasType sig [] out r ->
        runtimeAt p q (eraseTerm t) :~: eraseTerm out ->
        Star (ParNom sig) (eraseE (openPackBody w (EObservedField (TExists f k a) p t) (fill q (EVar Zero)))) (eraseE out) ->
        ReleasedFocus sig f k a r p t q

{- | Release the authenticated witness across all 17 evaluation contexts,
keeping inactive siblings at @p@ and lifting @p ->* t@ at the active focus.
See Note [Exhaustive lexical focus via typed step lifting].
-}
finish ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (r :: Ty) (p :: Expr) (t :: Expr) (q :: Context) ->
    WfSig sig ->
    FocusCursor sig f k a r p t q ->
    PackedWitness sig [] t (TExists f k a) w ->
    ReleasedFocus sig f k a r p t q
finish sig f k a r p t q ws (FocusCursor dp dt trace db rq) witness =
    case checkedWitness sig f k a t ws dt witness of
        CheckedWitness (Is w) kw ->
            let schema = TExists f k a
                old = EObservedField schema p t
                active = EObservedField schema t t
                rW = shiftRepl Zero (typeRepl w)
                rO = termRepl old
                dOld = TyObservedField witness dp dt trace
                subW = under @(ETerm a) sig Zero [] (SZ (Is (EType k)) (HitType (Is w) kw))
                subO = SZ (Is (ETerm (instTy a w))) (HitTerm (Is old) dOld)
                qOpen = openContextAt Zero rW rO q
                dOpen = openVisible sig [] k a w old (fill q (EVar Zero)) r kw dOld db
                eqInit = rStepUnique RSLet (eraseOpenPack w old (fill q (EVar Zero)) db)
             in case shiftCohRepl Zero (CoRefl unitBody) (unreflect w) of
                    Refl ->
                        let op0 =
                                OpenAt
                                    (Is (ETerm (instTy a w) : []))
                                    (Is (RANom (shiftCo Zero (CoRefl unitBody))))
                                    (Is (shiftE Zero (unreflect w)))
                                    (Is (RANom (CoRefl unitBody)))
                                    (Is old)
                                    subW
                                    Refl
                                    (AtIrrelType (EThere EHere))
                                    subO
                                    Refl
                                    Refl
                            rqOpen = openCtxReadyAt sig Zero [ETerm a, EType k] [] rW rO (eraseTerm old) q (EVar Zero) op0 rq db
                         in case openFocusAt Zero rW rO q (EVar Zero) of
                                Refl -> case initialRuntime p q of
                                    Refl -> case eraseFill qOpen old of
                                        Refl -> case dropBindersEraseCtxAt Zero qOpen (eraseTerm p) of
                                            Refl -> case liftSteps sig qOpen old active ws rqOpen dOpen (observedSteps sig [] schema p t trace) of
                                                LiftedStep (Is qFinal) _ lifted eqCtx ->
                                                    let out = fill qFinal active
                                                        dOut = preserveSteps sig (fill qOpen old) out ws dOpen lifted
                                                     in case sameSiblingsAt Zero p Zero rW rO q (eraseTerm p) (eraseTerm t) eqInit of
                                                            Refl -> case sym (dropBindersEraseCtxAt Zero qOpen (eraseTerm t)) of
                                                                Refl -> case eqCtx (eraseTerm t) of
                                                                    Refl -> case eraseFill qFinal active of
                                                                        Refl -> ReleasedFocus (Is out) (Is w) dOut Refl (stepsParNom sig [] (fill qOpen old) out lifted)
