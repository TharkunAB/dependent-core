{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Multi-frame lazy existential opening: universal non-outermost head release,
arbitrary-depth focus cursors ('ActiveFocus'), multi-frame progress, and
converse erasure simulation across all 17 evaluation contexts.
-}
module DHCore.Dep.ScopedSelector.MultiFocus (
    stackLen (..),
    removedLen,
    FoundReadyStack (..),
    releaseAnyHeadStack,
    releaseAnyHead,
    closeFrames1 (..),
    closeFrames1s (..),
    closeFramesList (..),
    runtimeFieldAtFramesAt (..),
    runtimeFieldAtFrames (..),
    runtimeAtFramesAt (..),
    runtimeAtFrames (..),
    initialRuntimeFrames,
    fieldFrameClose,
    runtimeStepFrames,
    openFieldPathAt (..),
    openContextAt (..),
    openFocusAt,
    openCtxReadyAt,
    ActiveFocus (..),
    MachineState (..),
    MachineTransition (..),
    RStepOut (..),
    MachineProgress (..),
    reflectMachineStep,
    reflectMachineSteps,
    progressNested,
    progressMachine,
) where

import DHCore.Arith (LE (..), LTNat, leToLtSucc, ltLeTrans, ltSuccR, thickEq, thickLt)
import DHCore.Dep.Context (NoCoer (..), typeOfD)
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (
    RStep (..),
    RStepsTo,
    RTerm (..),
    RValue (..),
    SimStepW (..),
    eraseStepW,
    eraseTerm (..),
    eraseTerms (..),
    headCastWeight (..),
    rApplyOrd (..),
    rStepUnique,
    rValueNoStep,
    shiftRTerm (..),
    substRTerm (..),
    substRTerms (..),
 )
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.Prim.Ops (evalPrimOp1Lit (..), evalPrimOp2Lit (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..), closeStep, closeValue)
import DHCore.Dep.ScopedSelector.Demand (
    First (..),
    Images (..),
    ObservedPackage (..),
    PackageAt (..),
    first,
 )
import DHCore.Dep.ScopedSelector.Demand qualified as D
import DHCore.Dep.ScopedSelector.Focus (
    Context (..),
    CtxReady (..),
    FieldPath (..),
    FieldReady (..),
    FromActive (..),
    LiftedStep (..),
    dropBindersApp,
    dropBindersAt (..),
    dropBindersCase,
    dropBindersCaseLit,
    dropBindersCaseR,
    dropBindersCoApp,
    dropBindersCon,
    dropBindersIntAdd,
    dropBindersListAt (..),
    dropBindersListCons,
    dropBindersListNil,
    dropBindersLit,
    dropBindersPrimOp1,
    dropBindersPrimOp2,
    dropBindersUnbox,
    eraseCtx (..),
    eraseFieldCtx (..),
    eraseFill,
    fill (..),
    fillField (..),
    fromActiveContext,
    liftStepsOpen,
    openContextAt (..),
    openCtxReadyAt,
    openFieldPathAt (..),
    openFocusAt,
    preserveStepsOpen,
 )
import DHCore.Dep.ScopedSelector.Nesting (Frames (..), Nested (..))
import DHCore.Dep.ScopedSelector.Occurrence (Active (..), Binding (..), active)
import DHCore.Dep.ScopedSelector.OpenReflect (
    OpenProgress (..),
    OpenWitnessAt (..),
    OpenWitnessKind (..),
    ReflectOpen (..),
    framesNoCoer,
    framesRelWfCtx,
    observeHeadOpen,
    progressOpen,
    reflectOpenStep,
    witnessKindOpen,
 )
import DHCore.Dep.ScopedSelector.Origin (FieldFrame (..), Origin (..), origin)
import DHCore.Dep.ScopedSelector.Release (
    AuthenticatedAt (..),
    CloseAt,
    FocusStackOpened (..),
    FrameInfo (..),
    FrameSplit (..),
    LiftedStackOpened (..),
    OpenAt (..),
    OpenExprAt,
    OpenTyAt,
    OpenedExpr (..),
    ReleasedFrame (..),
    Removed (..),
    SplitAt (..),
    StackOpened (..),
    applyOpen,
    composeFieldFrame,
    frameInfo,
    liftStackOpened,
    openTrace,
    releaseFocusStack,
    releaseStack,
    splitFrames,
    splitToFieldFrame,
 )
import DHCore.Dep.Sig (Is (..), lookupVal)
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.StrictFields (
    FieldStep (..),
    FieldsReady (..),
    disjointFields,
 )
import DHCore.Dep.Syntax hiding (RCoApp)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Multi-frame lazy existential focus and machine progress]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A nested lexical configuration @Nested sig [] r ps e@ suspends a finite stack
@ps@ of existential packages above an open body @e@. Every frame pushes one
'EType' entry and one 'ETerm' entry, so the local context satisfies 'NoCoer'.

To close progress and converse erasure simulation across arbitrary stack depths,
this module generalizes single-frame 'FocusCursor' to a chain of active focuses:

* 'DirectFocus': the expression @e = fill q (EVar i)@ in @ps@ demands package
  @p@ at @FieldFrame ps i p parents@, and @p@ has stepped via @StepsTo sig p cur@
  inside @parents@. Every inactive sibling copy of @p@ remains untouched at @p@
  in 'runtimeAtFrames'.

* 'ChainFocus': @e = fill q (EVar i)@ demands @p@ (which stepped to @cur@), and
  @cur@ itself focuses on a strictly outer package inside @parents@ via a
  shorter 'ActiveFocus'.

When a demanded head package @p@ is a runtime value under its @parents@,
'releaseAnyHeadStack' inspects @Demand.shape parents (eraseTerm p)@: either
@eraseTerm p@ is already an open 'RValue' (authenticated by 'observeHeadOpen'
and popped via 'Release.releaseStack'), or it depends on a strictly outer
package in @parents@ (recursing on strictly shorter @parents@).

When the bottom 'DirectFocus' finishes at a checked 'PackedWitness',
'releaseFocusStack' releases its frame across @ps -> ps'@, shifts the trace
@EObservedField schema p terminal ->* EObservedField schema terminal terminal@
to depth @i@, and lifts that trace through @openContextAt i rW rO q@ via
'Focus.liftStepsOpen' in @NoCoer local'@. Enclosing 'ChainFocus' layers absorb
the resulting 'StackOpened' via 'Release.liftStackOpened', shortening @ps@ by
one frame while keeping the closed runtime term identical.

Because every silent transition strictly shortens @stackLen ps@ (and internal
cast reduction in 'OpenReflect' strictly decreases 'headCastWeight'), both
multi-frame progress ('progressNested', 'progressMachine') and converse erasure
simulation ('reflectMachineStep', 'reflectMachineSteps') are structurally total.
-}

--------------------------------------------------------------------------------
-- 1. Stack lengths, natural-number bounds, and runtime step target helpers
--------------------------------------------------------------------------------

-- | Number of suspended package frames on the stack.
stackLen :: List Expr -> Nat
stackLen [] = Zero
stackLen (_ : ps) = Succ (stackLen ps)

-- | Removing one frame at any depth reduces 'stackLen' by one.
removedLen :: foreach (ps :: List Expr) (ps' :: List Expr) -> Removed ps ps' -> Succ (stackLen ps') :~: stackLen ps
removedLen (_ : _) _ DropHere = Refl
removedLen (_ : ps) (_ : ps') (DropThere rem') = case removedLen ps ps' rem' of Refl -> Refl

-- | A selected package lives in a strictly shorter parent stack.
fieldFrameLt :: foreach (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) -> FieldFrame ps i p parents -> LTNat (stackLen parents) (stackLen ps)
fieldFrameLt (_ : parents) Zero _ _ ThisField = leToLtSucc (leRefl (stackLen parents))
fieldFrameLt (_ : ps0) (Succ (Succ i0)) p parents (OuterField sel) = ltSuccR (fieldFrameLt ps0 i0 p parents sel)

-- | Recover the retained de Bruijn index of a 'FieldFrame'.
fieldIndex :: FieldFrame ps i p parents -> Is i
fieldIndex ThisField = Is Zero
fieldIndex (OuterField rest) = case fieldIndex rest of
    Is i -> Is (Succ (Succ i))

-- | @i < addNat (Succ (Succ i)) j@.
ltAddSucc2 :: foreach (i :: Nat) (j :: Nat) -> LTNat i (addNat (Succ (Succ i)) j)
ltAddSucc2 Zero _ = LESucc LEZero
ltAddSucc2 (Succ i) j = LESucc (ltAddSucc2 i j)

-- | Opening at depth @i@ replaces @EVar i@ with @replE rO@.
openExprAtVarEq ::
    foreach (i :: Nat) (rW :: Repl) (rO :: Repl) ->
    OpenExprAt i rW rO (EVar i) :~: replE rO
openExprAtVarEq i _ _ = case thickLt (Succ i) i (leToLtSucc (leRefl i)) of
    Refl -> case thickEq i of
        Refl -> Refl

-- | Opening at depth strictly above @i@ leaves @EVar i@ unchanged.
openExprAtVarBelow ::
    foreach (i :: Nat) (j :: Nat) (rW :: Repl) (rO :: Repl) ->
    OpenExprAt (addNat (Succ (Succ i)) j) rW rO (EVar i) :~: EVar i
openExprAtVarBelow i j _ _ =
    let lt2 = ltAddSucc2 i j
     in case thickLt (Succ (addNat (Succ (Succ i)) j)) i (ltSuccR lt2) of
            Refl -> case thickLt (addNat (Succ (Succ i)) j) i lt2 of
                Refl -> Refl

-- | Compute the retained target list of a constructor field 'RStep'.
rFieldStepTarget ::
    foreach (es :: List RTerm) ->
    FieldStep RLit RStep ord es fs ->
    Is fs
rFieldStepTarget (e : es) (FieldHere st) = case rStepTarget e st of
    Is e' -> Is (e' : es)
rFieldStepTarget (x : es) (FieldPastPrim st) = case rFieldStepTarget es st of
    Is fs -> Is (x : fs)
rFieldStepTarget (x : es) (FieldPastLazy _ st) = case rFieldStepTarget es st of
    Is fs -> Is (x : fs)
rFieldStepTarget es (FieldPastErased _ st) = rFieldStepTarget es st

-- | Extract the evaluated literal from an equality proof.
justPrimLitVal :: foreach (m :: Maybe PrimLit) -> m :~: Just res -> Is res
justPrimLitVal (Just res) Refl = Is res
justPrimLitVal Nothing eq = case eq of {}

-- | Compute the retained reduct of any 'RStep'.
rStepTarget :: foreach (a :: RTerm) -> RStep a b -> Is b
rStepTarget (RCon d i ord es) (RSConField fs) = case rFieldStepTarget es fs of
    Is fs' -> Is (RCon d i ord fs')
rStepTarget (RApp (RLam b) e) RSBeta = Is (substRTerm Zero e b)
rStepTarget (RUnbox (RBox b)) RSUnbox = Is (substRTerm Zero RAbsurd b)
rStepTarget (RCoApp (RCoLam b)) RSCoBeta = Is (substRTerm Zero RAbsurd b)
rStepTarget (RApp f e) (RSAppL st) = case rStepTarget f st of
    Is f' -> Is (RApp f' e)
rStepTarget (RUnbox e) (RSUnboxCong st) = case rStepTarget e st of
    Is e' -> Is (RUnbox e')
rStepTarget (RCoApp f) (RSCoAppCong st) = case rStepTarget f st of
    Is f' -> Is (RCoApp f')
rStepTarget (RIntAdd w a b) (RSIntAddLeft st) = case rStepTarget a st of Is a' -> Is (RIntAdd w a' b)
rStepTarget (RIntAdd w a b) (RSIntAddRight st) = case rStepTarget b st of Is b' -> Is (RIntAdd w a b')
rStepTarget (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) RSIntAddValues = Is (RLit (LInt (addMachineInt w a b)))
rStepTarget (RPrimOp1 w op a) (RSPrimOp1Arg st) = case rStepTarget a st of Is a' -> Is (RPrimOp1 w op a')
rStepTarget (RPrimOp1 w op (RLit l)) (RSPrimOp1Val eq) = case justPrimLitVal (evalPrimOp1Lit w op l) eq of
    Is res -> Is (RLit res)
rStepTarget (RPrimOp2 w op a b) (RSPrimOp2Left st) = case rStepTarget a st of Is a' -> Is (RPrimOp2 w op a' b)
rStepTarget (RPrimOp2 w op a b) (RSPrimOp2Right st) = case rStepTarget b st of Is b' -> Is (RPrimOp2 w op a b')
rStepTarget (RPrimOp2 w op (RLit l1) (RLit l2)) (RSPrimOp2Val eq) = case justPrimLitVal (evalPrimOp2Lit w op l1 l2) eq of
    Is res -> Is (RLit res)
rStepTarget (RCaseLit e ks arms def) (RSCaseLitScrut st) = case rStepTarget e st of
    Is e' -> Is (RCaseLit e' ks arms def)
rStepTarget (RCaseLit (RLit l) ks arms def) RSLitCase =
    Is (substRTerm Zero (RLit l) (branchAt (findLit l ks) arms def))
rStepTarget (RCase e alts) (RSCaseScrut st) = case rStepTarget e st of
    Is e' -> Is (RCase e' alts)
rStepTarget (RCase (RCon _ _ ord es) alts) (RSCase _ hit) = case lookupVal alts hit of
    Is alt -> Is (rApplyOrd ord alt es)
rStepTarget (RCaseR e alts) (RSCaseRScrut st) = case rStepTarget e st of
    Is e' -> Is (RCaseR e' alts)
rStepTarget (RCaseR (RCon _ _ ord es) alts) (RSCaseR _ hit) = case lookupVal alts hit of
    Is alt -> Is (RCoApp (rApplyOrd ord alt es))
rStepTarget (RLet e b) RSLet = Is (substRTerm Zero e b)
rStepTarget (RFix e) RSFix = Is (substRTerm Zero (RFix e) e)

--------------------------------------------------------------------------------
-- 2. Universal non-outermost Head release
--------------------------------------------------------------------------------

-- | An outer package in @ps@ whose closed runtime term is already a value.
data ReadyHead (ps :: List Expr) where
    ReadyHead :: PackageAt ps i val -> RValue val -> ReadyHead ps

-- | Either every strict primitive constructor field is already an open literal, or one references a ready outer package.
readyHead ::
    foreach (ps :: List Expr) (xs :: List RTerm) ->
    Images ps xs ys ->
    FieldsReady RLit ord ys ->
    Either (FieldsReady RLit ord xs) (ReadyHead ps)
readyHead _ _ _ ReadyEnd = Left ReadyEnd
readyHead ps xs img (ReadyErased tag rest) = case readyHead ps xs img rest of
    Left r -> Left (ReadyErased tag r)
    Right h -> Right h
readyHead ps (_ : xs) (ImageCons img) (ReadyLazy tag rest) = case readyHead ps xs img rest of
    Left r -> Left (ReadyLazy tag r)
    Right h -> Right h
readyHead ps (x : xs) (ImageCons img) (ReadyPrim rest) = case D.shape ps x of
    D.Lit -> case readyHead ps xs img rest of
        Left r -> Left (ReadyPrim r)
        Right h -> Right h
    D.Package at -> Right (ReadyHead at RVLit)

-- | A 'StackOpened' witness at whichever ready depth @j@ was released.
data FoundReadyStack sig r ps local t where
    FoundReadyStack :: Is j -> StackOpened sig [] r ps local t j -> FoundReadyStack sig r ps local t

-- | Authenticate a package whose erasure is already an open 'RValue' and release it via 'Release.releaseStack'.
releaseOpenReady ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) ->
    WfSig sig ->
    Frames sig [] r ps local t ->
    FieldFrame ps i p parents ->
    RValue (eraseTerm p) ->
    FoundReadyStack sig r ps local t
releaseOpenReady sig r ps i p parents ws frames sel openRv =
    FoundReadyStack
        (Is i)
        ( releaseStack
            sig
            []
            r
            ps
            i
            p
            parents
            frames
            sel
            ( \parentFrames dp -> case frameInfo sig [] r parents parentFrames of
                FrameInfo (Is parentLocal) _ -> case typeOfD sig parentLocal p dp of
                    Is (TExists f k a) ->
                        let nc = framesNoCoer parentFrames NCNil
                            wg = framesRelWfCtx sig [] parents parentFrames EmptyCtx
                         in case observeHeadOpen sig parentLocal ws wg nc f k a p dp openRv of
                                OpenWitnessAt (Is terminal) steps dt witness _ ->
                                    case witnessKindOpen sig parentLocal f k a terminal dt witness of
                                        OpenWitnessKind (Is w) kw -> AuthenticatedAt (Is terminal) (Is w) witness steps dt kw
            )
        )

-- | Bounded search through @parents@ until an open-valued package is found and released.
releaseAnyHeadBound ::
    forall local t parentLocal t0.
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (n :: Nat) (i :: Nat) (p :: Expr) (parents :: List Expr) ->
    WfSig sig ->
    Frames sig [] r ps local t ->
    LE (stackLen parents) n ->
    FieldFrame ps i p parents ->
    Frames sig [] r parents parentLocal t0 ->
    RValue (closeFrames parents (eraseTerm p)) ->
    FoundReadyStack sig r ps local t
releaseAnyHeadBound sig r ps n i p parents ws frames bound sel parentFrames rv =
    case D.shape parents (eraseTerm p) of
        D.Free -> case rv of {}
        D.Witness -> case rv of {}
        D.App -> case rv of {}
        D.Unbox -> case rv of {}
        D.CoApp -> case rv of {}
        D.Case _ -> case rv of {}
        D.CaseR _ -> case rv of {}
        D.Let -> case rv of {}
        D.Fix -> case rv of {}
        D.IntAdd -> case rv of {}
        D.PrimOp1 -> case rv of {}
        D.PrimOp2 -> case rv of {}
        D.CaseLit -> case rv of {}
        D.Absurd -> case rv of {}
        D.Lam -> releaseOpenReady sig r ps i p parents ws frames sel RVLam
        D.Box -> releaseOpenReady sig r ps i p parents ws frames sel RVBox
        D.CoLam -> releaseOpenReady sig r ps i p parents ws frames sel RVCoLam
        D.Lit -> releaseOpenReady sig r ps i p parents ws frames sel RVLit
        D.Con imgs -> case eraseTerm p of
            RCon _ _ _ xs -> case rv of
                RVCon closedReady -> case readyHead parents xs imgs closedReady of
                    Left openReady -> releaseOpenReady sig r ps i p parents ws frames sel (RVCon openReady)
                    Right (ReadyHead atOuter rvOuter) -> stepToOuter atOuter rvOuter
        D.Package atOuter -> stepToOuter atOuter rv
  where
    stepToOuter ::
        forall j valOuter.
        PackageAt parents j valOuter ->
        RValue valOuter ->
        FoundReadyStack sig r ps local t
    stepToOuter atOuter rvOuter = case origin parents parentFrames atOuter of
        Origin (Is grand) (Is pOuter) selOuter grandFrames _ -> case fieldIndex selOuter of
            Is j ->
                let lt = fieldFrameLt parents j pOuter grand selOuter
                 in case n of
                        Zero -> case notLtZero (ltLeTrans lt bound) of {}
                        Succ n' ->
                            releaseAnyHeadBound
                                sig
                                r
                                ps
                                n'
                                (addNat (Succ (Succ i)) j)
                                pOuter
                                grand
                                ws
                                frames
                                (ltSuccToLe (ltLeTrans lt bound))
                                (composeFieldFrame sel selOuter)
                                grandFrames
                                rvOuter

-- | Release some ready package at or above @sel@ in @ps@, returning its 'StackOpened'.
releaseAnyHeadStack ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) ->
    WfSig sig ->
    Frames sig [] r ps local t ->
    FieldFrame ps i p parents ->
    Frames sig [] r parents parentLocal t0 ->
    RValue (closeFrames parents (eraseTerm p)) ->
    FoundReadyStack sig r ps local t
releaseAnyHeadStack sig r ps i p parents ws frames sel parentFrames =
    releaseAnyHeadBound sig r ps (stackLen parents) i p parents ws frames (leRefl (stackLen parents)) sel parentFrames

-- | Release any demanded 'Head' package (even with non-empty @parents@) silently, strictly shortening @ps@.
releaseAnyHead ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Frames sig [] r ps local t ->
    HasType sig local e t ->
    Origin sig [] r ps i val ->
    RValue val ->
    ReleasedFrame sig [] r ps e
releaseAnyHead sig r ps e ws frames de (Origin (Is parents) (Is p) sel parentFrames _) rv =
    case frameInfo sig [] r ps frames of
        FrameInfo (Is local) _ -> case fieldIndex sel of
            Is i -> case releaseAnyHeadStack sig r ps i p parents ws frames sel parentFrames rv of
                FoundReadyStack (Is j) (StackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose) ->
                    case applyOpen sig j local local' rW rO rObs e op de of
                        OpenedExpr de' eqE ->
                            case eqClose (eraseTerm e) of
                                Refl -> case eqE of
                                    Refl -> ReleasedFrame (Is ps') (Is (substE j rO (substE (Succ j) rW e))) rem' (Nested frames' de') Refl

--------------------------------------------------------------------------------
-- 3. Multi-frame runtime contexts and step inversion
--------------------------------------------------------------------------------

-- | Close a runtime term beneath one extra term binder (for 'RCaseLit' defaults).
closeFrames1 :: List Expr -> RTerm -> RTerm
closeFrames1 [] b = b
closeFrames1 (p : ps) b = closeFrames1 ps (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerm (Succ (Succ Zero)) RAbsurd b))

-- | Close a list of runtime terms beneath one extra term binder (for 'RCaseLit' arms).
closeFrames1s :: List Expr -> List RTerm -> List RTerm
closeFrames1s [] bs = bs
closeFrames1s (p : ps) bs = closeFrames1s ps (substRTerms (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerms (Succ (Succ Zero)) RAbsurd bs))

-- | Close a list of runtime terms at depth zero.
closeFramesList :: List Expr -> List RTerm -> List RTerm
closeFramesList [] bs = bs
closeFramesList (p : ps) bs = closeFramesList ps (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd bs))

-- | Closing the frame stack preserves both addends.
closeFramesIntAdd ::
    foreach (ps :: List Expr) (w :: IntWidth) (a :: RTerm) (b :: RTerm) ->
    closeFrames ps (RIntAdd w a b) :~: RIntAdd w (closeFrames ps a) (closeFrames ps b)
closeFramesIntAdd [] _ _ _ = Refl
closeFramesIntAdd (p : ps) w a b =
    closeFramesIntAdd
        ps
        w
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd a))
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd b))

closeFramesPrimOp1 ::
    foreach (ps :: List Expr) (w :: IntWidth) (op :: PrimOp1) (a :: RTerm) ->
    closeFrames ps (RPrimOp1 w op a) :~: RPrimOp1 w op (closeFrames ps a)
closeFramesPrimOp1 [] _ _ _ = Refl
closeFramesPrimOp1 (p : ps) w op a =
    closeFramesPrimOp1 ps w op (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd a))

closeFramesPrimOp2 ::
    foreach (ps :: List Expr) (w :: IntWidth) (op :: PrimOp2) (a :: RTerm) (b :: RTerm) ->
    closeFrames ps (RPrimOp2 w op a b) :~: RPrimOp2 w op (closeFrames ps a) (closeFrames ps b)
closeFramesPrimOp2 [] _ _ _ _ = Refl
closeFramesPrimOp2 (p : ps) w op a b =
    closeFramesPrimOp2
        ps
        w
        op
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd a))
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd b))

closeFramesApp :: foreach (ps :: List Expr) (f :: RTerm) (a :: RTerm) -> closeFrames ps (RApp f a) :~: RApp (closeFrames ps f) (closeFrames ps a)
closeFramesApp [] _ _ = Refl
closeFramesApp (p : ps) f a =
    closeFramesApp
        ps
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd f))
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd a))

closeFramesUnbox :: foreach (ps :: List Expr) (f :: RTerm) -> closeFrames ps (RUnbox f) :~: RUnbox (closeFrames ps f)
closeFramesUnbox [] _ = Refl
closeFramesUnbox (p : ps) f = closeFramesUnbox ps (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd f))

closeFramesCoApp :: foreach (ps :: List Expr) (f :: RTerm) -> closeFrames ps (RCoApp f) :~: RCoApp (closeFrames ps f)
closeFramesCoApp [] _ = Refl
closeFramesCoApp (p : ps) f = closeFramesCoApp ps (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd f))

closeFramesCase :: foreach (ps :: List Expr) (s :: RTerm) (as :: List RTerm) -> closeFrames ps (RCase s as) :~: RCase (closeFrames ps s) (closeFramesList ps as)
closeFramesCase [] _ _ = Refl
closeFramesCase (p : ps) s as =
    closeFramesCase
        ps
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd s))
        (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd as))

closeFramesCaseR :: foreach (ps :: List Expr) (s :: RTerm) (as :: List RTerm) -> closeFrames ps (RCaseR s as) :~: RCaseR (closeFrames ps s) (closeFramesList ps as)
closeFramesCaseR [] _ _ = Refl
closeFramesCaseR (p : ps) s as =
    closeFramesCaseR
        ps
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd s))
        (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd as))

closeFramesCaseLit ::
    foreach (ps :: List Expr) (s :: RTerm) (ks :: List PrimLit) (as :: List RTerm) (d :: RTerm) ->
    closeFrames ps (RCaseLit s ks as d) :~: RCaseLit (closeFrames ps s) ks (closeFrames1s ps as) (closeFrames1 ps d)
closeFramesCaseLit [] _ _ _ _ = Refl
closeFramesCaseLit (p : ps) s ks as d =
    closeFramesCaseLit
        ps
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd s))
        ks
        (substRTerms (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerms (Succ (Succ Zero)) RAbsurd as))
        (substRTerm (Succ Zero) (shiftRTerm Zero (eraseTerm p)) (substRTerm (Succ (Succ Zero)) RAbsurd d))

closeFramesCon ::
    foreach (ps :: List Expr) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    closeFrames ps (RCon d j ord es) :~: RCon d j ord (closeFramesList ps es)
closeFramesCon [] _ _ _ _ = Refl
closeFramesCon (p : ps) d j ord es =
    closeFramesCon ps d j ord (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd es))

closeFramesListCons ::
    foreach (ps :: List Expr) (x :: RTerm) (xs :: List RTerm) ->
    closeFramesList ps (x : xs) :~: (closeFrames ps x : closeFramesList ps xs)
closeFramesListCons [] _ _ = Refl
closeFramesListCons (p : ps) x xs =
    closeFramesListCons
        ps
        (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd x))
        (substRTerms Zero (eraseTerm p) (substRTerms (Succ Zero) RAbsurd xs))

closeFramesListNil :: foreach (ps :: List Expr) -> closeFramesList ps [] :~: []
closeFramesListNil [] = Refl
closeFramesListNil (_ : ps) = closeFramesListNil ps

closeFramesLit :: foreach (ps :: List Expr) (l :: PrimLit) -> closeFrames ps (RLit l) :~: RLit l
closeFramesLit [] _ = Refl
closeFramesLit (_ : ps) l = closeFramesLit ps l

-- | Runtime constructor arguments beneath @k@ erased size binders with @h@ at the active strict slot and inactive siblings closed under @ps@.
runtimeFieldAtFramesAt :: Nat -> List Expr -> FieldPath -> RTerm -> List RTerm
runtimeFieldAtFramesAt k ps (FHere rest) h = h : closeFramesList ps (dropBindersListAt Zero k (eraseTerms rest))
runtimeFieldAtFramesAt k ps (FAfterPrim x fp) h = closeFrames ps (dropBindersAt Zero k (eraseTerm x)) : runtimeFieldAtFramesAt k ps fp h
runtimeFieldAtFramesAt k ps (FAfterLazy x fp) h = closeFrames ps (dropBindersAt Zero k (eraseTerm x)) : runtimeFieldAtFramesAt k ps fp h
runtimeFieldAtFramesAt k ps (FAfterErased fp) h = runtimeFieldAtFramesAt k ps fp h

-- | Runtime constructor arguments with @h@ at the active strict slot and inactive siblings closed under @ps@.
runtimeFieldAtFrames :: List Expr -> FieldPath -> RTerm -> List RTerm
runtimeFieldAtFrames ps fp h = runtimeFieldAtFramesAt Zero ps fp h

-- | Runtime term beneath @k@ erased size binders with @h@ at the active focus and every inactive sibling closed under @ps@.
runtimeAtFramesAt :: Nat -> List Expr -> Context -> RTerm -> RTerm
runtimeAtFramesAt _ _ Hole h = h
runtimeAtFramesAt k ps (CtxIntAddLeft w q b) h = RIntAdd w (runtimeAtFramesAt k ps q h) (closeFrames ps (dropBindersAt Zero k (eraseTerm b)))
runtimeAtFramesAt k ps (CtxIntAddRight w a q) h = RIntAdd w (closeFrames ps (dropBindersAt Zero k (eraseTerm a))) (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (CtxPrimOp1Arg w op q) h = RPrimOp1 w op (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (CtxPrimOp2Left w op q b) h = RPrimOp2 w op (runtimeAtFramesAt k ps q h) (closeFrames ps (dropBindersAt Zero k (eraseTerm b)))
runtimeAtFramesAt k ps (CtxPrimOp2Right w op a q) h = RPrimOp2 w op (closeFrames ps (dropBindersAt Zero k (eraseTerm a))) (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (Fun q arg) h = RApp (runtimeAtFramesAt k ps q h) (closeFrames ps (dropBindersAt Zero k (eraseTerm arg)))
runtimeAtFramesAt k ps (Solo q arg) h = RApp (runtimeAtFramesAt k ps q h) (closeFrames ps (dropBindersAt Zero k (eraseTerm arg)))
runtimeAtFramesAt k ps (UTuple q _ arm) h = RApp (runtimeAtFramesAt k ps q h) (closeFrames ps (dropBindersAt Zero k (eraseTerm arm)))
runtimeAtFramesAt k ps (USum q _ arms) h = RCase (runtimeAtFramesAt k ps q h) (closeFramesList ps (dropBindersListAt Zero k (eraseTerms arms)))
runtimeAtFramesAt k ps (CtxTApp q _) h = RUnbox (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (CtxCoApp q _) h = RCoApp (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (CtxCoAppR q _) h = RCoApp (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (CtxSizeOrdApp q _) h = RCoApp (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (CtxSizeSubApp q _) h = RCoApp (runtimeAtFramesAt k ps q h)
runtimeAtFramesAt k ps (CtxForce _ _ q) h = RCoApp (RUnbox (RUnbox (runtimeAtFramesAt k ps q h)))
runtimeAtFramesAt k ps (Cast q _) h = runtimeAtFramesAt k ps q h
runtimeAtFramesAt k ps (CastR q _) h = runtimeAtFramesAt k ps q h
runtimeAtFramesAt k ps (SubMult q _) h = runtimeAtFramesAt k ps q h
runtimeAtFramesAt k ps (CoerceSize q _) h = runtimeAtFramesAt k ps q h
runtimeAtFramesAt k ps (CloseCo _ q) h = runtimeAtFramesAt (Succ k) ps q h
runtimeAtFramesAt k ps (Pack _ _ q) h = runtimeAtFramesAt k ps q h
runtimeAtFramesAt k ps (PrivateField _ _ q) h = runtimeAtFramesAt k ps q h
runtimeAtFramesAt k ps (ObservedField _ q _) h = runtimeAtFramesAt k ps q h
runtimeAtFramesAt k ps (ObservedCase _ orig q _ arms) h =
    RCase (runtimeAtFramesAt k ps q h) (closeFramesList ps (dropBindersListAt Zero k (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))))
runtimeAtFramesAt k ps (UnpackNested _ q _ arms) h =
    RCase (runtimeAtFramesAt k ps q h) (closeFramesList ps (dropBindersListAt Zero k (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))))
runtimeAtFramesAt k ps (UnpackCase _ q _ arms) h =
    RCase (runtimeAtFramesAt k ps q h) (closeFramesList ps (dropBindersListAt Zero k (substRTerms Zero RAbsurd (eraseTerms arms))))
runtimeAtFramesAt k ps (Match q _ m u) h =
    RCase (runtimeAtFramesAt k ps q h) (closeFrames ps (dropBindersAt Zero k (eraseTerm m)) : closeFrames ps (dropBindersAt Zero k (eraseTerm u)) : [])
runtimeAtFramesAt k ps (CaseLit q _ ks arms def) h =
    RCaseLit (runtimeAtFramesAt k ps q h) ks (closeFrames1s ps (dropBindersListAt (Succ Zero) k (eraseTerms arms))) (closeFrames1 ps (dropBindersAt (Succ Zero) k (eraseTerm def)))
runtimeAtFramesAt k ps (Case _ q _ arms) h =
    RCase (runtimeAtFramesAt k ps q h) (closeFramesList ps (dropBindersListAt Zero k (eraseTerms arms)))
runtimeAtFramesAt k ps (CaseR _ _ q _ _ arms) h =
    RCaseR (runtimeAtFramesAt k ps q h) (closeFramesList ps (dropBindersListAt Zero k (eraseTerms arms)))
runtimeAtFramesAt k ps (ConField d j _ ord _ _ fp q) h =
    RCon (Succ d) j ord (runtimeFieldAtFramesAt k ps fp (runtimeAtFramesAt k ps q h))

-- | Runtime term with @h@ at the active focus and every inactive sibling closed under @ps@.
runtimeAtFrames :: List Expr -> Context -> RTerm -> RTerm
runtimeAtFrames ps q h = runtimeAtFramesAt Zero ps q h

-- | Closing a constructor field context beneath @k@ erased binders distributes into 'runtimeFieldAtFramesAt'.
closeEraseFieldCtxAt ::
    foreach (ps :: List Expr) (k :: Nat) (fp :: FieldPath) (h :: RTerm) ->
    closeFramesList ps (dropBindersListAt Zero k (eraseFieldCtx fp h))
        :~: runtimeFieldAtFramesAt k ps fp (closeFrames ps (dropBindersAt Zero k h))
closeEraseFieldCtxAt ps k (FHere rest) h =
    case dropBindersListCons Zero k h (eraseTerms rest) of
        Refl -> closeFramesListCons ps (dropBindersAt Zero k h) (dropBindersListAt Zero k (eraseTerms rest))
closeEraseFieldCtxAt ps k (FAfterPrim x fp) h =
    case dropBindersListCons Zero k (eraseTerm x) (eraseFieldCtx fp h) of
        Refl -> case closeFramesListCons ps (dropBindersAt Zero k (eraseTerm x)) (dropBindersListAt Zero k (eraseFieldCtx fp h)) of
            Refl -> case closeEraseFieldCtxAt ps k fp h of Refl -> Refl
closeEraseFieldCtxAt ps k (FAfterLazy x fp) h =
    case dropBindersListCons Zero k (eraseTerm x) (eraseFieldCtx fp h) of
        Refl -> case closeFramesListCons ps (dropBindersAt Zero k (eraseTerm x)) (dropBindersListAt Zero k (eraseFieldCtx fp h)) of
            Refl -> case closeEraseFieldCtxAt ps k fp h of Refl -> Refl
closeEraseFieldCtxAt ps k (FAfterErased fp) h = closeEraseFieldCtxAt ps k fp h

-- | Closing any erased 'Context' beneath @k@ erased binders distributes into 'runtimeAtFramesAt'.
closeEraseCtxAt ::
    foreach (ps :: List Expr) (k :: Nat) (q :: Context) (h :: RTerm) ->
    closeFrames ps (dropBindersAt Zero k (eraseCtx q h))
        :~: runtimeAtFramesAt k ps q (closeFrames ps (dropBindersAt Zero k h))
closeEraseCtxAt _ _ Hole _ = Refl
closeEraseCtxAt ps k (CtxIntAddLeft w q b) h =
    case dropBindersIntAdd Zero k w (eraseCtx q h) (eraseTerm b) of
        Refl -> case closeFramesIntAdd ps w (dropBindersAt Zero k (eraseCtx q h)) (dropBindersAt Zero k (eraseTerm b)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxIntAddRight w a q) h =
    case dropBindersIntAdd Zero k w (eraseTerm a) (eraseCtx q h) of
        Refl -> case closeFramesIntAdd ps w (dropBindersAt Zero k (eraseTerm a)) (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxPrimOp1Arg w op q) h =
    case dropBindersPrimOp1 Zero k w op (eraseCtx q h) of
        Refl -> case closeFramesPrimOp1 ps w op (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxPrimOp2Left w op q b) h =
    case dropBindersPrimOp2 Zero k w op (eraseCtx q h) (eraseTerm b) of
        Refl -> case closeFramesPrimOp2 ps w op (dropBindersAt Zero k (eraseCtx q h)) (dropBindersAt Zero k (eraseTerm b)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxPrimOp2Right w op a q) h =
    case dropBindersPrimOp2 Zero k w op (eraseTerm a) (eraseCtx q h) of
        Refl -> case closeFramesPrimOp2 ps w op (dropBindersAt Zero k (eraseTerm a)) (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (Fun q arg) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arg) of
        Refl -> case closeFramesApp ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersAt Zero k (eraseTerm arg)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (Solo q arg) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arg) of
        Refl -> case closeFramesApp ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersAt Zero k (eraseTerm arg)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (UTuple q _ arm) h =
    case dropBindersApp Zero k (eraseCtx q h) (eraseTerm arm) of
        Refl -> case closeFramesApp ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersAt Zero k (eraseTerm arm)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (USum q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case closeFramesCase ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersListAt Zero k (eraseTerms arms)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxTApp q _) h =
    case dropBindersUnbox Zero k (eraseCtx q h) of
        Refl -> case closeFramesUnbox ps (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxCoApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeFramesCoApp ps (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxCoAppR q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeFramesCoApp ps (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxSizeOrdApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeFramesCoApp ps (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxSizeSubApp q _) h =
    case dropBindersCoApp Zero k (eraseCtx q h) of
        Refl -> case closeFramesCoApp ps (dropBindersAt Zero k (eraseCtx q h)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CtxForce _ _ q) h =
    case dropBindersCoApp Zero k (RUnbox (RUnbox (eraseCtx q h))) of
        Refl -> case dropBindersUnbox Zero k (RUnbox (eraseCtx q h)) of
            Refl -> case dropBindersUnbox Zero k (eraseCtx q h) of
                Refl -> case closeFramesCoApp ps (RUnbox (RUnbox (dropBindersAt Zero k (eraseCtx q h)))) of
                    Refl -> case closeFramesUnbox ps (RUnbox (dropBindersAt Zero k (eraseCtx q h))) of
                        Refl -> case closeFramesUnbox ps (dropBindersAt Zero k (eraseCtx q h)) of
                            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (Cast q _) h = closeEraseCtxAt ps k q h
closeEraseCtxAt ps k (CastR q _) h = closeEraseCtxAt ps k q h
closeEraseCtxAt ps k (SubMult q _) h = closeEraseCtxAt ps k q h
closeEraseCtxAt ps k (CoerceSize q _) h = closeEraseCtxAt ps k q h
closeEraseCtxAt ps k (CloseCo _ q) h =
    case closeEraseCtxAt ps (Succ k) q (shiftRTerm Zero h) of
        Refl -> case substShiftRTerm Zero RAbsurd h of Refl -> Refl
closeEraseCtxAt ps k (Pack _ _ q) h = closeEraseCtxAt ps k q h
closeEraseCtxAt ps k (PrivateField _ _ q) h = closeEraseCtxAt ps k q h
closeEraseCtxAt ps k (ObservedField _ q _) h = closeEraseCtxAt ps k q h
closeEraseCtxAt ps k (ObservedCase _ orig q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))) of
        Refl -> case closeFramesCase ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersListAt Zero k (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (UnpackNested _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))) of
        Refl -> case closeFramesCase ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersListAt Zero k (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (UnpackCase _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (substRTerms Zero RAbsurd (eraseTerms arms)) of
        Refl -> case closeFramesCase ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersListAt Zero k (substRTerms Zero RAbsurd (eraseTerms arms))) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (Match q _ m u) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerm m : eraseTerm u : []) of
        Refl -> case dropBindersListCons Zero k (eraseTerm m) (eraseTerm u : []) of
            Refl -> case dropBindersListCons Zero k (eraseTerm u) [] of
                Refl -> case dropBindersListNil Zero k of
                    Refl -> case closeFramesCase ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersAt Zero k (eraseTerm m) : dropBindersAt Zero k (eraseTerm u) : []) of
                        Refl -> case closeFramesListCons ps (dropBindersAt Zero k (eraseTerm m)) (dropBindersAt Zero k (eraseTerm u) : []) of
                            Refl -> case closeFramesListCons ps (dropBindersAt Zero k (eraseTerm u)) [] of
                                Refl -> case closeFramesListNil ps of
                                    Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CaseLit q _ ks arms def) h =
    case dropBindersCaseLit Zero k (eraseCtx q h) ks (eraseTerms arms) (eraseTerm def) of
        Refl -> case closeFramesCaseLit ps (dropBindersAt Zero k (eraseCtx q h)) ks (dropBindersListAt (Succ Zero) k (eraseTerms arms)) (dropBindersAt (Succ Zero) k (eraseTerm def)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (Case _ q _ arms) h =
    case dropBindersCase Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case closeFramesCase ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersListAt Zero k (eraseTerms arms)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (CaseR _ _ q _ _ arms) h =
    case dropBindersCaseR Zero k (eraseCtx q h) (eraseTerms arms) of
        Refl -> case closeFramesCaseR ps (dropBindersAt Zero k (eraseCtx q h)) (dropBindersListAt Zero k (eraseTerms arms)) of
            Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl
closeEraseCtxAt ps k (ConField d j _ ord _ _ fp q) h =
    case dropBindersCon Zero k (Succ d) j ord (eraseFieldCtx fp (eraseCtx q h)) of
        Refl -> case closeFramesCon ps (Succ d) j ord (dropBindersListAt Zero k (eraseFieldCtx fp (eraseCtx q h))) of
            Refl -> case closeEraseFieldCtxAt ps k fp (eraseCtx q h) of
                Refl -> case closeEraseCtxAt ps k q h of Refl -> Refl

-- | Closing any erased 'Context' distributes into 'runtimeAtFrames'.
closeEraseCtx ::
    foreach (ps :: List Expr) (q :: Context) (h :: RTerm) ->
    closeFrames ps (eraseCtx q h) :~: runtimeAtFrames ps q (closeFrames ps h)
closeEraseCtx ps q h = closeEraseCtxAt ps Zero q h

-- | Entering a 'Context' at variable @i@ preserves the exact closed runtime term.
initialRuntimeFrames ::
    foreach (ps :: List Expr) (q :: Context) (i :: Nat) ->
    closeFrames ps (eraseTerm (fill q (EVar i))) :~: runtimeAtFrames ps q (closeFrames ps (RVar i))
initialRuntimeFrames ps q i = case eraseFill q (EVar i) of
    Refl -> closeEraseCtx ps q (RVar i)

-- | Closing a frame field variable recovers its original package closed under its own parents.
fieldFrameClose ::
    foreach (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) ->
    FieldFrame ps i p parents ->
    closeFrames ps (RVar i) :~: closeFrames parents (eraseTerm p)
fieldFrameClose (_ : _) Zero _ _ ThisField = Refl
fieldFrameClose (_ : ps) (Succ (Succ i)) p parents (OuterField sel) = fieldFrameClose ps i p parents sel

-- | Lift a runtime step through a multi-frame constructor field path beneath @k@ erased binders.
runtimeFieldStepFramesAt ::
    foreach (k :: Nat) (ps :: List Expr) (ord :: List SlotTag) (fp :: FieldPath) ->
    FieldReady ord fp ->
    RStep x y ->
    FieldStep RLit RStep ord (runtimeFieldAtFramesAt k ps fp x) (runtimeFieldAtFramesAt k ps fp y)
runtimeFieldStepFramesAt _ _ _ (FHere _) FRHere st = FieldHere st
runtimeFieldStepFramesAt k ps (_ : ord) (FAfterPrim x fp) (FRAfterPrim eq rest) st = case eq of
    Refl -> case litOf (eraseTerm x) eq of
        Is l -> case dropBindersLit Zero k l of
            Refl -> case closeFramesLit ps l of
                Refl -> FieldPastPrim (runtimeFieldStepFramesAt k ps ord fp rest st)
  where
    litOf :: foreach (r :: RTerm) -> r :~: RLit l -> Is l
    litOf (RLit l) Refl = Is l
    litOf (RVar _) e = case e of {}
    litOf (RLam _) e = case e of {}
    litOf (RApp _ _) e = case e of {}
    litOf (RBox _) e = case e of {}
    litOf (RUnbox _) e = case e of {}
    litOf (RCoLam _) e = case e of {}
    litOf (RCoApp _) e = case e of {}
    litOf (RCon _ _ _ _) e = case e of {}
    litOf (RCase _ _) e = case e of {}
    litOf (RCaseR _ _) e = case e of {}
    litOf (RIntAdd _ _ _) e = case e of {}
    litOf (RCaseLit _ _ _ _) e = case e of {}
    litOf (RLet _ _) e = case e of {}
    litOf (RFix _) e = case e of {}
    litOf RAbsurd e = case e of {}
runtimeFieldStepFramesAt k ps (_ : ord) (FAfterLazy _ fp) (FRAfterLazy tag rest) st =
    FieldPastLazy tag (runtimeFieldStepFramesAt k ps ord fp rest st)
runtimeFieldStepFramesAt k ps (_ : ord) (FAfterErased fp) (FRAfterErased tag rest) st =
    FieldPastErased tag (runtimeFieldStepFramesAt k ps ord fp rest st)

-- | Lift a real runtime step at the unique active focus of any multi-frame 'Context' beneath @k@ erased binders.
runtimeStepFramesAt ::
    foreach (k :: Nat) (ps :: List Expr) (q :: Context) ->
    CtxReady q ->
    RStep x y ->
    RStep (runtimeAtFramesAt k ps q x) (runtimeAtFramesAt k ps q y)
runtimeStepFramesAt _ _ Hole CRHole st = st
runtimeStepFramesAt k ps (CtxIntAddLeft _ q _) (CRIntAddLeft rq) st = RSIntAddLeft (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxIntAddRight _ _ q) (CRIntAddRight (Is n) Refl rq) st =
    case dropBindersLit Zero k (LInt n) of
        Refl -> case closeFramesLit ps (LInt n) of Refl -> RSIntAddRight (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxPrimOp1Arg _ _ q) (CRPrimOp1Arg rq) st = RSPrimOp1Arg (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxPrimOp2Left _ _ q _) (CRPrimOp2Left rq) st = RSPrimOp2Left (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxPrimOp2Right _ _ _ q) (CRPrimOp2Right (Is l) Refl rq) st =
    case dropBindersLit Zero k l of
        Refl -> case closeFramesLit ps l of Refl -> RSPrimOp2Right (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (Fun q _) (CRFun rq) st = RSAppL (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (Solo q _) (CRSolo rq) st = RSAppL (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (UTuple q _ _) (CRUTuple rq) st = RSAppL (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (USum q _ _) (CRUSum rq) st = RSCaseScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxTApp q _) (CRTApp rq) st = RSUnboxCong (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxCoApp q _) (CRCoApp rq) st = RSCoAppCong (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxCoAppR q _) (CRCoAppR rq) st = RSCoAppCong (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxSizeOrdApp q _) (CRSizeOrdApp rq) st = RSCoAppCong (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxSizeSubApp q _) (CRSizeSubApp rq) st = RSCoAppCong (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CtxForce _ _ q) (CRForce rq) st = RSCoAppCong (RSUnboxCong (RSUnboxCong (runtimeStepFramesAt k ps q rq st)))
runtimeStepFramesAt k ps (Cast q _) (CRCast rq) st = runtimeStepFramesAt k ps q rq st
runtimeStepFramesAt k ps (CastR q _) (CRCastR rq) st = runtimeStepFramesAt k ps q rq st
runtimeStepFramesAt k ps (SubMult q _) (CRSubMult rq) st = runtimeStepFramesAt k ps q rq st
runtimeStepFramesAt k ps (CoerceSize q _) (CRCoerceSize rq) st = runtimeStepFramesAt k ps q rq st
runtimeStepFramesAt k ps (CloseCo _ q) (CRCloseCo rq) st = runtimeStepFramesAt (Succ k) ps q rq st
runtimeStepFramesAt k ps (Pack _ _ q) (CRPack rq) st = runtimeStepFramesAt k ps q rq st
runtimeStepFramesAt k ps (PrivateField _ _ q) (CRPrivateField rq) st = runtimeStepFramesAt k ps q rq st
runtimeStepFramesAt k ps (ObservedField _ q _) (CRObservedField rq) st = runtimeStepFramesAt k ps q rq st
runtimeStepFramesAt k ps (ObservedCase _ _ q _ _) (CRObservedCase rq) st = RSCaseScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (UnpackNested _ q _ _) (CRUnpackNested rq) st = RSCaseScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (UnpackCase _ q _ _) (CRUnpackCase rq) st = RSCaseScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (Match q _ _ _) (CRMatch rq) st = RSCaseScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CaseLit q _ _ _ _) (CRCaseLit rq) st = RSCaseLitScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (Case _ q _ _) (CRCase rq) st = RSCaseScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (CaseR _ _ q _ _ _) (CRCaseR rq) st = RSCaseRScrut (runtimeStepFramesAt k ps q rq st)
runtimeStepFramesAt k ps (ConField _ _ _ ord _ _ fp q) (CRConField fr rq) st =
    RSConField (runtimeFieldStepFramesAt k ps ord fp fr (runtimeStepFramesAt k ps q rq st))

-- | Lift a real runtime step at the unique active focus of any multi-frame 'Context'.
runtimeStepFrames ::
    foreach (ps :: List Expr) (q :: Context) ->
    CtxReady q ->
    RStep x y ->
    RStep (runtimeAtFrames ps q x) (runtimeAtFrames ps q y)
runtimeStepFrames ps q rq st = runtimeStepFramesAt Zero ps q rq st

-- | If a constructor field list with focus @x@ is ready, then @x@ is a literal value.
fieldValueFramesAt ::
    foreach (k :: Nat) (ps :: List Expr) (ord :: List SlotTag) (fp :: FieldPath) ->
    FieldReady ord fp ->
    FieldsReady RLit ord (runtimeFieldAtFramesAt k ps fp x) ->
    RValue x
fieldValueFramesAt _ _ _ (FHere _) FRHere ready = case ready of
    ReadyPrim _ -> RVLit
    ReadyLazy l _ -> case l of {}
    ReadyErased er _ -> case er of {}
fieldValueFramesAt k ps (_ : ord) (FAfterPrim _ fp) (FRAfterPrim _ rest) ready = case ready of
    ReadyPrim r -> fieldValueFramesAt k ps ord fp rest r
    ReadyLazy l _ -> case l of {}
    ReadyErased er _ -> case er of {}
fieldValueFramesAt k ps (_ : ord) (FAfterLazy _ fp) (FRAfterLazy tag rest) ready = case ready of
    ReadyLazy _ r -> fieldValueFramesAt k ps ord fp rest r
    ReadyErased er _ -> disjointFields er tag
    ReadyPrim _ -> case tag of {}
fieldValueFramesAt k ps (_ : ord) (FAfterErased fp) (FRAfterErased tag rest) ready = case ready of
    ReadyErased _ r -> fieldValueFramesAt k ps ord fp rest r
    ReadyLazy l _ -> disjointFields tag l
    ReadyPrim _ -> case tag of {}

-- | If @runtimeAtFramesAt k ps q x@ is an 'RValue', then the focused term @x@ is already an 'RValue'.
ctxValueFramesAt ::
    foreach (k :: Nat) (ps :: List Expr) (q :: Context) ->
    CtxReady q ->
    RValue (runtimeAtFramesAt k ps q x) ->
    RValue x
ctxValueFramesAt _ _ Hole CRHole v = v
ctxValueFramesAt _ _ (CtxIntAddLeft _ _ _) (CRIntAddLeft _) v = case v of {}
ctxValueFramesAt _ _ (CtxIntAddRight _ _ _) (CRIntAddRight _ _ _) v = case v of {}
ctxValueFramesAt _ _ (CtxPrimOp1Arg _ _ _) (CRPrimOp1Arg _) v = case v of {}
ctxValueFramesAt _ _ (CtxPrimOp2Left _ _ _ _) (CRPrimOp2Left _) v = case v of {}
ctxValueFramesAt _ _ (CtxPrimOp2Right _ _ _ _) (CRPrimOp2Right _ _ _) v = case v of {}
ctxValueFramesAt _ _ (Fun _ _) (CRFun _) v = case v of {}
ctxValueFramesAt _ _ (Solo _ _) (CRSolo _) v = case v of {}
ctxValueFramesAt _ _ (UTuple _ _ _) (CRUTuple _) v = case v of {}
ctxValueFramesAt _ _ (USum _ _ _) (CRUSum _) v = case v of {}
ctxValueFramesAt _ _ (CtxTApp _ _) (CRTApp _) v = case v of {}
ctxValueFramesAt _ _ (CtxCoApp _ _) (CRCoApp _) v = case v of {}
ctxValueFramesAt _ _ (CtxCoAppR _ _) (CRCoAppR _) v = case v of {}
ctxValueFramesAt _ _ (CtxSizeOrdApp _ _) (CRSizeOrdApp _) v = case v of {}
ctxValueFramesAt _ _ (CtxSizeSubApp _ _) (CRSizeSubApp _) v = case v of {}
ctxValueFramesAt _ _ (CtxForce _ _ _) (CRForce _) v = case v of {}
ctxValueFramesAt k ps (Cast q _) (CRCast rq) v = ctxValueFramesAt k ps q rq v
ctxValueFramesAt k ps (CastR q _) (CRCastR rq) v = ctxValueFramesAt k ps q rq v
ctxValueFramesAt k ps (SubMult q _) (CRSubMult rq) v = ctxValueFramesAt k ps q rq v
ctxValueFramesAt k ps (CoerceSize q _) (CRCoerceSize rq) v = ctxValueFramesAt k ps q rq v
ctxValueFramesAt k ps (CloseCo _ q) (CRCloseCo rq) v = ctxValueFramesAt (Succ k) ps q rq v
ctxValueFramesAt k ps (Pack _ _ q) (CRPack rq) v = ctxValueFramesAt k ps q rq v
ctxValueFramesAt k ps (PrivateField _ _ q) (CRPrivateField rq) v = ctxValueFramesAt k ps q rq v
ctxValueFramesAt k ps (ObservedField _ q _) (CRObservedField rq) v = ctxValueFramesAt k ps q rq v
ctxValueFramesAt _ _ (ObservedCase _ _ _ _ _) (CRObservedCase _) v = case v of {}
ctxValueFramesAt _ _ (UnpackNested _ _ _ _) (CRUnpackNested _) v = case v of {}
ctxValueFramesAt _ _ (UnpackCase _ _ _ _) (CRUnpackCase _) v = case v of {}
ctxValueFramesAt _ _ (Match _ _ _ _) (CRMatch _) v = case v of {}
ctxValueFramesAt _ _ (CaseLit _ _ _ _ _) (CRCaseLit _) v = case v of {}
ctxValueFramesAt _ _ (Case _ _ _ _) (CRCase _) v = case v of {}
ctxValueFramesAt _ _ (CaseR _ _ _ _ _ _) (CRCaseR _) v = case v of {}
ctxValueFramesAt k ps (ConField _ _ _ ord _ _ fp q) (CRConField fr rq) (RVCon ready) =
    ctxValueFramesAt k ps q rq (fieldValueFramesAt k ps ord fp fr ready)

ctxValueFrames ::
    foreach (ps :: List Expr) (q :: Context) ->
    CtxReady q ->
    RValue (runtimeAtFrames ps q x) ->
    RValue x
ctxValueFrames ps q rq rv = ctxValueFramesAt Zero ps q rq rv

-- | Result of inverting a closed runtime step through an active 'Context'.
data InvertedStep (x :: RTerm) where
    HoleValue :: RValue x -> InvertedStep x
    HoleSteps :: RStep x x' -> InvertedStep x

invertFieldStepAt ::
    foreach (k :: Nat) (ps :: List Expr) (ord :: List SlotTag) (fp :: FieldPath) ->
    FieldReady ord fp ->
    FieldStep RLit RStep ord (runtimeFieldAtFramesAt k ps fp x) out ->
    InvertedStep x
invertFieldStepAt _ _ _ (FHere _) FRHere fstep = case fstep of
    FieldHere st -> HoleSteps st
    FieldPastPrim _ -> HoleValue RVLit
    FieldPastLazy l _ -> case l of {}
    FieldPastErased er _ -> case er of {}
invertFieldStepAt k ps (_ : ord) (FAfterPrim x fp) (FRAfterPrim eq rest) fstep = case eq of
    Refl -> case litOf (eraseTerm x) eq of
        Is l -> case dropBindersLit Zero k l of
            Refl -> case closeFramesLit ps l of
                Refl -> case fstep of
                    FieldHere st -> case rValueNoStep RVLit st of {}
                    FieldPastPrim fstep' -> invertFieldStepAt k ps ord fp rest fstep'
                    FieldPastLazy l' _ -> case l' of {}
                    FieldPastErased er _ -> case er of {}
  where
    litOf :: foreach (r :: RTerm) -> r :~: RLit l -> Is l
    litOf (RLit l) Refl = Is l
    litOf (RVar _) e = case e of {}
    litOf (RLam _) e = case e of {}
    litOf (RApp _ _) e = case e of {}
    litOf (RBox _) e = case e of {}
    litOf (RUnbox _) e = case e of {}
    litOf (RCoLam _) e = case e of {}
    litOf (RCoApp _) e = case e of {}
    litOf (RCon _ _ _ _) e = case e of {}
    litOf (RCase _ _) e = case e of {}
    litOf (RCaseR _ _) e = case e of {}
    litOf (RIntAdd _ _ _) e = case e of {}
    litOf (RCaseLit _ _ _ _) e = case e of {}
    litOf (RLet _ _) e = case e of {}
    litOf (RFix _) e = case e of {}
    litOf RAbsurd e = case e of {}
invertFieldStepAt k ps (_ : ord) (FAfterLazy _ fp) (FRAfterLazy tag rest) fstep = case fstep of
    FieldPastLazy _ fstep' -> invertFieldStepAt k ps ord fp rest fstep'
    FieldPastErased er _ -> disjointFields er tag
    FieldHere _ -> case tag of {}
    FieldPastPrim _ -> case tag of {}
invertFieldStepAt k ps (_ : ord) (FAfterErased fp) (FRAfterErased tag rest) fstep = case fstep of
    FieldPastErased _ fstep' -> invertFieldStepAt k ps ord fp rest fstep'
    FieldPastLazy l _ -> disjointFields tag l
    FieldHere _ -> case tag of {}
    FieldPastPrim _ -> case tag of {}

-- | A runtime step of @runtimeAtFramesAt k ps q x@ either steps @x@ or requires @x@ to be an 'RValue'.
invertRuntimeStepAt ::
    foreach (k :: Nat) (ps :: List Expr) (q :: Context) ->
    CtxReady q ->
    RStep (runtimeAtFramesAt k ps q x) out ->
    InvertedStep x
invertRuntimeStepAt _ _ Hole CRHole st = HoleSteps st
invertRuntimeStepAt k ps (CtxIntAddLeft _ q _) (CRIntAddLeft rq) st = case st of
    RSIntAddLeft sa -> invertRuntimeStepAt k ps q rq sa
    RSIntAddRight _ -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
    RSIntAddValues -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
invertRuntimeStepAt k ps (CtxIntAddRight _ _ q) (CRIntAddRight (Is n) Refl rq) st =
    case dropBindersLit Zero k (LInt n) of
        Refl -> case closeFramesLit ps (LInt n) of
            Refl -> case st of
                RSIntAddLeft sa -> case sa of {}
                RSIntAddRight sb -> invertRuntimeStepAt k ps q rq sb
                RSIntAddValues -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
invertRuntimeStepAt k ps (CtxPrimOp1Arg _ _ q) (CRPrimOp1Arg rq) st = case st of
    RSPrimOp1Arg sa -> invertRuntimeStepAt k ps q rq sa
    RSPrimOp1Val _ -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
invertRuntimeStepAt k ps (CtxPrimOp2Left _ _ q _) (CRPrimOp2Left rq) st = case st of
    RSPrimOp2Left sa -> invertRuntimeStepAt k ps q rq sa
    RSPrimOp2Right _ -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
    RSPrimOp2Val _ -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
invertRuntimeStepAt k ps (CtxPrimOp2Right _ _ _ q) (CRPrimOp2Right (Is l) Refl rq) st =
    case dropBindersLit Zero k l of
        Refl -> case closeFramesLit ps l of
            Refl -> case st of
                RSPrimOp2Left sa -> case sa of {}
                RSPrimOp2Right sb -> invertRuntimeStepAt k ps q rq sb
                RSPrimOp2Val _ -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
invertRuntimeStepAt k ps (Fun q _) (CRFun rq) st = case st of
    RSAppL st' -> invertRuntimeStepAt k ps q rq st'
    RSBeta -> HoleValue (ctxValueFramesAt k ps q rq RVLam)
invertRuntimeStepAt k ps (Solo q _) (CRSolo rq) st = case st of
    RSAppL st' -> invertRuntimeStepAt k ps q rq st'
    RSBeta -> HoleValue (ctxValueFramesAt k ps q rq RVLam)
invertRuntimeStepAt k ps (UTuple q _ _) (CRUTuple rq) st = case st of
    RSAppL st' -> invertRuntimeStepAt k ps q rq st'
    RSBeta -> HoleValue (ctxValueFramesAt k ps q rq RVLam)
invertRuntimeStepAt k ps (USum q _ _) (CRUSum rq) st = case st of
    RSCaseScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSCase ready _ -> HoleValue (ctxValueFramesAt k ps q rq (RVCon ready))
invertRuntimeStepAt k ps (CtxTApp q _) (CRTApp rq) st = case st of
    RSUnboxCong st' -> invertRuntimeStepAt k ps q rq st'
    RSUnbox -> HoleValue (ctxValueFramesAt k ps q rq RVBox)
invertRuntimeStepAt k ps (CtxCoApp q _) (CRCoApp rq) st = case st of
    RSCoAppCong st' -> invertRuntimeStepAt k ps q rq st'
    RSCoBeta -> HoleValue (ctxValueFramesAt k ps q rq RVCoLam)
invertRuntimeStepAt k ps (CtxCoAppR q _) (CRCoAppR rq) st = case st of
    RSCoAppCong st' -> invertRuntimeStepAt k ps q rq st'
    RSCoBeta -> HoleValue (ctxValueFramesAt k ps q rq RVCoLam)
invertRuntimeStepAt k ps (CtxSizeOrdApp q _) (CRSizeOrdApp rq) st = case st of
    RSCoAppCong st' -> invertRuntimeStepAt k ps q rq st'
    RSCoBeta -> HoleValue (ctxValueFramesAt k ps q rq RVCoLam)
invertRuntimeStepAt k ps (CtxSizeSubApp q _) (CRSizeSubApp rq) st = case st of
    RSCoAppCong st' -> invertRuntimeStepAt k ps q rq st'
    RSCoBeta -> HoleValue (ctxValueFramesAt k ps q rq RVCoLam)
invertRuntimeStepAt k ps (CtxForce _ _ q) (CRForce rq) (RSCoAppCong (RSUnboxCong st)) = case st of
    RSUnboxCong st' -> invertRuntimeStepAt k ps q rq st'
    RSUnbox -> HoleValue (ctxValueFramesAt k ps q rq RVBox)
invertRuntimeStepAt k ps (Cast q _) (CRCast rq) st = invertRuntimeStepAt k ps q rq st
invertRuntimeStepAt k ps (CastR q _) (CRCastR rq) st = invertRuntimeStepAt k ps q rq st
invertRuntimeStepAt k ps (SubMult q _) (CRSubMult rq) st = invertRuntimeStepAt k ps q rq st
invertRuntimeStepAt k ps (CoerceSize q _) (CRCoerceSize rq) st = invertRuntimeStepAt k ps q rq st
invertRuntimeStepAt k ps (CloseCo _ q) (CRCloseCo rq) st = invertRuntimeStepAt (Succ k) ps q rq st
invertRuntimeStepAt k ps (Pack _ _ q) (CRPack rq) st = invertRuntimeStepAt k ps q rq st
invertRuntimeStepAt k ps (PrivateField _ _ q) (CRPrivateField rq) st = invertRuntimeStepAt k ps q rq st
invertRuntimeStepAt k ps (ObservedField _ q _) (CRObservedField rq) st = invertRuntimeStepAt k ps q rq st
invertRuntimeStepAt k ps (ObservedCase _ _ q _ _) (CRObservedCase rq) st = case st of
    RSCaseScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSCase ready _ -> HoleValue (ctxValueFramesAt k ps q rq (RVCon ready))
invertRuntimeStepAt k ps (UnpackNested _ q _ _) (CRUnpackNested rq) st = case st of
    RSCaseScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSCase ready _ -> HoleValue (ctxValueFramesAt k ps q rq (RVCon ready))
invertRuntimeStepAt k ps (UnpackCase _ q _ _) (CRUnpackCase rq) st = case st of
    RSCaseScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSCase ready _ -> HoleValue (ctxValueFramesAt k ps q rq (RVCon ready))
invertRuntimeStepAt k ps (Match q _ _ _) (CRMatch rq) st = case st of
    RSCaseScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSCase ready _ -> HoleValue (ctxValueFramesAt k ps q rq (RVCon ready))
invertRuntimeStepAt k ps (CaseLit q _ _ _ _) (CRCaseLit rq) st = case st of
    RSCaseLitScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSLitCase -> HoleValue (ctxValueFramesAt k ps q rq RVLit)
invertRuntimeStepAt k ps (Case _ q _ _) (CRCase rq) st = case st of
    RSCaseScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSCase ready _ -> HoleValue (ctxValueFramesAt k ps q rq (RVCon ready))
invertRuntimeStepAt k ps (CaseR _ _ q _ _ _) (CRCaseR rq) st = case st of
    RSCaseRScrut st' -> invertRuntimeStepAt k ps q rq st'
    RSCaseR ready _ -> HoleValue (ctxValueFramesAt k ps q rq (RVCon ready))
invertRuntimeStepAt k ps (ConField _ _ _ ord _ _ fp q) (CRConField fr rq) (RSConField fstep) =
    case invertFieldStepAt k ps ord fp fr fstep of
        HoleValue rv -> HoleValue (ctxValueFramesAt k ps q rq rv)
        HoleSteps st' -> invertRuntimeStepAt k ps q rq st'

-- | A runtime step of @runtimeAtFrames ps q x@ either steps @x@ or requires @x@ to be an 'RValue'.
invertRuntimeStep ::
    foreach (ps :: List Expr) (q :: Context) ->
    CtxReady q ->
    RStep (runtimeAtFrames ps q x) out ->
    InvertedStep x
invertRuntimeStep ps q rq st = invertRuntimeStepAt Zero ps q rq st

--------------------------------------------------------------------------------
-- 4. Depth-c context opening and sibling runtime preservation
--------------------------------------------------------------------------------

-- | Constructor injectivity transfers sibling equality between @ps@ and @ps'@ to any hole term @h@.
sameFieldSiblingsFramesAt ::
    foreach (k :: Nat) (ps :: List Expr) (ps' :: List Expr) (c :: Nat) (rW :: Repl) (rO :: Repl) (fp :: FieldPath) (q :: Context) (r0 :: RTerm) (r1 :: RTerm) (h :: RTerm) ->
    runtimeFieldAtFramesAt k ps fp (runtimeAtFramesAt k ps q r0) :~: runtimeFieldAtFramesAt k ps' (openFieldPathAt c rW rO fp) (runtimeAtFramesAt k ps' (openContextAt c rW rO q) r1) ->
    runtimeFieldAtFramesAt k ps fp (runtimeAtFramesAt k ps q h) :~: runtimeFieldAtFramesAt k ps' (openFieldPathAt c rW rO fp) (runtimeAtFramesAt k ps' (openContextAt c rW rO q) h)
sameFieldSiblingsFramesAt k ps ps' c rW rO (FHere _) q r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameFieldSiblingsFramesAt k ps ps' c rW rO (FAfterPrim _ fp) q r0 r1 h eq = case eq of
    Refl -> case sameFieldSiblingsFramesAt k ps ps' c rW rO fp q r0 r1 h Refl of Refl -> Refl
sameFieldSiblingsFramesAt k ps ps' c rW rO (FAfterLazy _ fp) q r0 r1 h eq = case eq of
    Refl -> case sameFieldSiblingsFramesAt k ps ps' c rW rO fp q r0 r1 h Refl of Refl -> Refl
sameFieldSiblingsFramesAt k ps ps' c rW rO (FAfterErased fp) q r0 r1 h eq = sameFieldSiblingsFramesAt k ps ps' c rW rO fp q r0 r1 h eq

sameSiblingsFramesAt ::
    foreach (k :: Nat) (ps :: List Expr) (ps' :: List Expr) (c :: Nat) (rW :: Repl) (rO :: Repl) (q :: Context) (r0 :: RTerm) (r1 :: RTerm) (h :: RTerm) ->
    runtimeAtFramesAt k ps q r0 :~: runtimeAtFramesAt k ps' (openContextAt c rW rO q) r1 ->
    runtimeAtFramesAt k ps q h :~: runtimeAtFramesAt k ps' (openContextAt c rW rO q) h
sameSiblingsFramesAt _ _ _ _ _ _ Hole _ _ _ _ = Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxIntAddLeft _ q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxIntAddRight _ _ q) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxPrimOp1Arg _ _ q) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxPrimOp2Left _ _ q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxPrimOp2Right _ _ _ q) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (Fun q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (Solo q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (UTuple q _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (USum q _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxTApp q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxCoApp q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxCoAppR q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxSizeOrdApp q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxSizeSubApp q _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CtxForce _ _ q) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (Cast q _) r0 r1 h eq = sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (CastR q _) r0 r1 h eq = sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (SubMult q _) r0 r1 h eq = sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (CoerceSize q _) r0 r1 h eq = sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (CloseCo _ q) r0 r1 h eq =
    sameSiblingsFramesAt (Succ k) ps ps' (Succ c) (shiftRepl Zero rW) (shiftRepl Zero rO) q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (Pack _ _ q) r0 r1 h eq = sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (PrivateField _ _ q) r0 r1 h eq = sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (ObservedField _ q _) r0 r1 h eq = sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h eq
sameSiblingsFramesAt k ps ps' c rW rO (ObservedCase _ _ q _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (UnpackNested _ q _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (UnpackCase _ q _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (Match q _ _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CaseLit q _ _ _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (Case _ q _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (CaseR _ _ q _ _ _) r0 r1 h eq = case eq of
    Refl -> case sameSiblingsFramesAt k ps ps' c rW rO q r0 r1 h Refl of Refl -> Refl
sameSiblingsFramesAt k ps ps' c rW rO (ConField _ _ _ _ _ _ fp q) r0 r1 h eq = case eq of
    Refl -> case sameFieldSiblingsFramesAt k ps ps' c rW rO fp q r0 r1 h Refl of Refl -> Refl

sameSiblingsFrames ::
    foreach (ps :: List Expr) (ps' :: List Expr) (c :: Nat) (rW :: Repl) (rO :: Repl) (q :: Context) (r0 :: RTerm) (r1 :: RTerm) (h :: RTerm) ->
    runtimeAtFrames ps q r0 :~: runtimeAtFrames ps' (openContextAt c rW rO q) r1 ->
    runtimeAtFrames ps q h :~: runtimeAtFrames ps' (openContextAt c rW rO q) h
sameSiblingsFrames ps ps' c rW rO q r0 r1 h eq = sameSiblingsFramesAt Zero ps ps' c rW rO q r0 r1 h eq

-- | Opening a well-typed @fill q x@ under @eqClose@ preserves all inactive siblings for any hole term @h@.
sameSiblingsFromOpen ::
    foreach (sig :: Sig) (ps :: List Expr) (ps' :: List Expr) (c :: Nat) (src :: List Entry) (dst :: List Entry) (rW :: Repl) (rO :: Repl) (rObs :: RTerm) (q :: Context) (x :: Expr) (h :: RTerm) ->
    OpenAt sig c src dst rW rO rObs ->
    (foreach (b :: RTerm) -> closeFrames ps b :~: closeFrames ps' (CloseAt c rObs b)) ->
    HasType sig src (fill q x) ty ->
    runtimeAtFrames ps q h :~: runtimeAtFrames ps' (openContextAt c rW rO q) h
sameSiblingsFromOpen sig ps ps' c src dst rW rO rObs q x h op eqClose d =
    case applyOpen sig c src dst rW rO rObs (fill q x) op d of
        OpenedExpr _ eqOpen ->
            case eqClose (eraseTerm (fill q x)) of
                Refl -> case eqOpen of
                    Refl -> case openFocusAt c rW rO q x of
                        Refl -> case eraseFill q x of
                            Refl -> case closeEraseCtx ps q (eraseTerm x) of
                                Refl -> case eraseFill (openContextAt c rW rO q) (substE c rO (substE (Succ c) rW x)) of
                                    Refl -> case closeEraseCtx ps' (openContextAt c rW rO q) (eraseTerm (substE c rO (substE (Succ c) rW x))) of
                                        Refl ->
                                            sameSiblingsFrames
                                                ps
                                                ps'
                                                c
                                                rW
                                                rO
                                                q
                                                (closeFrames ps (eraseTerm x))
                                                (closeFrames ps' (eraseTerm (substE c rO (substE (Succ c) rW x))))
                                                h
                                                Refl

--------------------------------------------------------------------------------
-- 5. Multi-frame ActiveFocus, silent release, and complete converse simulation
--------------------------------------------------------------------------------

{- | Chain of active focus contexts descending through a nested frame stack.
See Note [Multi-frame lazy existential focus and machine progress].
-}
data ActiveFocus (sig :: Sig) (r :: Ty) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (rt :: RTerm) where
    DirectFocus ::
        Is i ->
        Is p ->
        Is parents ->
        Is parentLocal ->
        Is t0 ->
        Is f ->
        Is k ->
        Is a ->
        Is cur ->
        Is q ->
        FrameSplit sig [] r ps local frameT i p (TExists f k a) parents parentLocal t0 ->
        Frames sig [] r parents parentLocal t0 ->
        HasType sig local e ty ->
        fill q (EVar i) :~: e ->
        CtxReady q ->
        HasType sig parentLocal p (TExists f k a) ->
        HasType sig parentLocal cur (TExists f k a) ->
        StepsTo sig parentLocal p cur ->
        ActiveFocus sig r ps local frameT ty e (runtimeAtFrames ps q (closeFrames parents (eraseTerm cur)))
    ChainFocus ::
        Is i ->
        Is p ->
        Is parents ->
        Is parentLocal ->
        Is t0 ->
        Is f ->
        Is k ->
        Is a ->
        Is cur ->
        Is q ->
        Is subRt ->
        FrameSplit sig [] r ps local frameT i p (TExists f k a) parents parentLocal t0 ->
        Frames sig [] r parents parentLocal t0 ->
        HasType sig local e ty ->
        fill q (EVar i) :~: e ->
        CtxReady q ->
        HasType sig parentLocal p (TExists f k a) ->
        HasType sig parentLocal cur (TExists f k a) ->
        StepsTo sig parentLocal p cur ->
        ActiveFocus sig r parents parentLocal t0 (TExists f k a) cur subRt ->
        ActiveFocus sig r ps local frameT ty e (runtimeAtFrames ps q subRt)

-- | Result of a silent frame release inside an 'ActiveFocus'.
data FocusQuietOutcome sig r ps local frameT ty e rt where
    QuietToNested ::
        Is j ->
        Is ps' ->
        Is local' ->
        Is rW ->
        Is rO ->
        Is rObs ->
        Is eFinal ->
        Removed ps ps' ->
        Frames sig [] r ps' local' (OpenTyAt j rW rO frameT) ->
        OpenAt sig j local local' rW rO rObs ->
        (foreach (b :: RTerm) -> closeFrames ps b :~: closeFrames ps' (CloseAt j rObs b)) ->
        HasType sig local' eFinal (OpenTyAt j rW rO ty) ->
        StepsTo sig local' (OpenExprAt j rW rO e) eFinal ->
        rt :~: closeFrames ps' (eraseTerm eFinal) ->
        FocusQuietOutcome sig r ps local frameT ty e rt
    QuietToFocus ::
        Is j ->
        Is ps' ->
        Is local' ->
        Is rW ->
        Is rO ->
        Is rObs ->
        Removed ps ps' ->
        Frames sig [] r ps' local' (OpenTyAt j rW rO frameT) ->
        OpenAt sig j local local' rW rO rObs ->
        (foreach (b :: RTerm) -> closeFrames ps b :~: closeFrames ps' (CloseAt j rObs b)) ->
        ActiveFocus sig r ps' local' (OpenTyAt j rW rO frameT) (OpenTyAt j rW rO ty) (OpenExprAt j rW rO e) rt ->
        FocusQuietOutcome sig r ps local frameT ty e rt

-- | Outcome of stepping an 'ActiveFocus' against a closed runtime step.
data FocusStepOutcome sig r ps local frameT ty e rt out where
    FocusQuiet :: FocusQuietOutcome sig r ps local frameT ty e rt -> FocusStepOutcome sig r ps local frameT ty e rt out
    FocusReal :: ActiveFocus sig r ps local frameT ty e out -> FocusStepOutcome sig r ps local frameT ty e rt out

-- | Lift a 'StackOpened' release of @parents@ through an enclosing 'DirectFocus', keeping the same runtime term.
liftDirectQuiet ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) (parentLocal :: List Entry) (t0 :: Ty) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (cur :: Expr) (q :: Context) (j :: Nat) ->
    FrameSplit sig [] r ps local frameT i p (TExists f k a) parents parentLocal t0 ->
    Frames sig [] r parents parentLocal t0 ->
    HasType sig local e ty ->
    fill q (EVar i) :~: e ->
    CtxReady q ->
    HasType sig parentLocal p (TExists f k a) ->
    HasType sig parentLocal cur (TExists f k a) ->
    StepsTo sig parentLocal p cur ->
    StackOpened sig [] r parents parentLocal t0 j ->
    FocusQuietOutcome sig r ps local frameT ty e (runtimeAtFrames ps q (closeFrames parents (eraseTerm cur)))
liftDirectQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q j sp parentFrames de eqFill rq dp dcur trace (StackOpened (Is parents') (Is parentLocal') (Is rW0) (Is rO0) (Is rObs0) remP parentFrames' opP eqCloseP) =
    case eqFill of
        Refl ->
            case liftStackOpened sig ([] :: List Entry) r ps i p parents parents' parentLocal parentLocal' j rW0 rO0 rObs0 sp parentFrames remP parentFrames' opP eqCloseP of
                LiftedStackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose sp' ->
                    let c = addNat (Succ (Succ i)) j
                        qOpen = openContextAt c rW rO q
                        pOpen = substE j rO0 (substE (Succ j) rW0 p)
                        curOpen = substE j rO0 (substE (Succ j) rW0 cur)
                        t0Open = substTy j rO0 (substTy (Succ j) rW0 t0)
                        kOpen = substKind j rO0 (substKind (Succ j) rW0 k)
                        aOpen = substTy (Succ j) (shiftRepl Zero rO0) (substTy (Succ (Succ j)) (shiftRepl Zero rW0) a)
                     in case applyOpen sig c local local' rW rO rObs (fill q (EVar i)) op de of
                            OpenedExpr deOpen _ ->
                                case applyOpen sig j parentLocal parentLocal' rW0 rO0 rObs0 p opP dp of
                                    OpenedExpr dpOpen _ ->
                                        case applyOpen sig j parentLocal parentLocal' rW0 rO0 rObs0 cur opP dcur of
                                            OpenedExpr dcurOpen eqCurOpen ->
                                                let traceOpen = openTrace sig j parentLocal parentLocal' rW0 rO0 rObs0 p cur opP trace
                                                    rqOpen = openCtxReadyAt sig c local local' rW rO rObs q (EVar i) op rq de
                                                 in case openFocusAt c rW rO q (EVar i) of
                                                        Refl -> case openExprAtVarBelow i j rW rO of
                                                            Refl -> case eqCloseP (eraseTerm cur) of
                                                                Refl -> case eqCurOpen of
                                                                    Refl ->
                                                                        case sameSiblingsFromOpen
                                                                            sig
                                                                            ps
                                                                            ps'
                                                                            c
                                                                            local
                                                                            local'
                                                                            rW
                                                                            rO
                                                                            rObs
                                                                            q
                                                                            (EVar i)
                                                                            (closeFrames parents' (eraseTerm curOpen))
                                                                            op
                                                                            eqClose
                                                                            de of
                                                                            Refl ->
                                                                                QuietToFocus
                                                                                    (Is c)
                                                                                    (Is ps')
                                                                                    (Is local')
                                                                                    (Is rW)
                                                                                    (Is rO)
                                                                                    (Is rObs)
                                                                                    rem'
                                                                                    frames'
                                                                                    op
                                                                                    eqClose
                                                                                    ( DirectFocus
                                                                                        (Is i)
                                                                                        (Is pOpen)
                                                                                        (Is parents')
                                                                                        (Is parentLocal')
                                                                                        (Is t0Open)
                                                                                        (Is f)
                                                                                        (Is kOpen)
                                                                                        (Is aOpen)
                                                                                        (Is curOpen)
                                                                                        (Is qOpen)
                                                                                        sp'
                                                                                        parentFrames'
                                                                                        deOpen
                                                                                        Refl
                                                                                        rqOpen
                                                                                        dpOpen
                                                                                        dcurOpen
                                                                                        traceOpen
                                                                                    )

-- | Lift a silent outcome of a sub-focus inside 'ChainFocus' up to @ps@.
liftChainQuiet ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) (parentLocal :: List Entry) (t0 :: Ty) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (cur :: Expr) (q :: Context) (subRt :: RTerm) ->
    FrameSplit sig [] r ps local frameT i p (TExists f k a) parents parentLocal t0 ->
    Frames sig [] r parents parentLocal t0 ->
    HasType sig local e ty ->
    fill q (EVar i) :~: e ->
    CtxReady q ->
    HasType sig parentLocal p (TExists f k a) ->
    HasType sig parentLocal cur (TExists f k a) ->
    StepsTo sig parentLocal p cur ->
    FocusQuietOutcome sig r parents parentLocal t0 (TExists f k a) cur subRt ->
    FocusQuietOutcome sig r ps local frameT ty e (runtimeAtFrames ps q subRt)
liftChainQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q subRt sp parentFrames de eqFill rq dp dcur trace outcome =
    case eqFill of
        Refl -> case outcome of
            QuietToNested (Is j) (Is parents') (Is parentLocal') (Is rW0) (Is rO0) (Is rObs0) (Is curFinal) remP parentFrames' opP eqCloseP dcurFinal lifted eqRt ->
                case liftStackOpened sig ([] :: List Entry) r ps i p parents parents' parentLocal parentLocal' j rW0 rO0 rObs0 sp parentFrames remP parentFrames' opP eqCloseP of
                    LiftedStackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose sp' ->
                        let c = addNat (Succ (Succ i)) j
                            qOpen = openContextAt c rW rO q
                            pOpen = substE j rO0 (substE (Succ j) rW0 p)
                            t0Open = substTy j rO0 (substTy (Succ j) rW0 t0)
                            kOpen = substKind j rO0 (substKind (Succ j) rW0 k)
                            aOpen = substTy (Succ j) (shiftRepl Zero rO0) (substTy (Succ (Succ j)) (shiftRepl Zero rW0) a)
                         in case applyOpen sig c local local' rW rO rObs (fill q (EVar i)) op de of
                                OpenedExpr deOpen _ ->
                                    case applyOpen sig j parentLocal parentLocal' rW0 rO0 rObs0 p opP dp of
                                        OpenedExpr dpOpen _ ->
                                            let traceOpen = openTrace sig j parentLocal parentLocal' rW0 rO0 rObs0 p cur opP trace
                                                fullTrace = starTrans traceOpen lifted
                                                rqOpen = openCtxReadyAt sig c local local' rW rO rObs q (EVar i) op rq de
                                             in case openFocusAt c rW rO q (EVar i) of
                                                    Refl -> case openExprAtVarBelow i j rW rO of
                                                        Refl -> case eqRt of
                                                            Refl ->
                                                                case sameSiblingsFromOpen
                                                                    sig
                                                                    ps
                                                                    ps'
                                                                    c
                                                                    local
                                                                    local'
                                                                    rW
                                                                    rO
                                                                    rObs
                                                                    q
                                                                    (EVar i)
                                                                    (closeFrames parents' (eraseTerm curFinal))
                                                                    op
                                                                    eqClose
                                                                    de of
                                                                    Refl ->
                                                                        QuietToFocus
                                                                            (Is c)
                                                                            (Is ps')
                                                                            (Is local')
                                                                            (Is rW)
                                                                            (Is rO)
                                                                            (Is rObs)
                                                                            rem'
                                                                            frames'
                                                                            op
                                                                            eqClose
                                                                            ( DirectFocus
                                                                                (Is i)
                                                                                (Is pOpen)
                                                                                (Is parents')
                                                                                (Is parentLocal')
                                                                                (Is t0Open)
                                                                                (Is f)
                                                                                (Is kOpen)
                                                                                (Is aOpen)
                                                                                (Is curFinal)
                                                                                (Is qOpen)
                                                                                sp'
                                                                                parentFrames'
                                                                                deOpen
                                                                                Refl
                                                                                rqOpen
                                                                                dpOpen
                                                                                dcurFinal
                                                                                fullTrace
                                                                            )
            QuietToFocus (Is j) (Is parents') (Is parentLocal') (Is rW0) (Is rO0) (Is rObs0) remP parentFrames' opP eqCloseP subFocus' ->
                case liftStackOpened sig ([] :: List Entry) r ps i p parents parents' parentLocal parentLocal' j rW0 rO0 rObs0 sp parentFrames remP parentFrames' opP eqCloseP of
                    LiftedStackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose sp' ->
                        let c = addNat (Succ (Succ i)) j
                            qOpen = openContextAt c rW rO q
                            pOpen = substE j rO0 (substE (Succ j) rW0 p)
                            curOpen = substE j rO0 (substE (Succ j) rW0 cur)
                            t0Open = substTy j rO0 (substTy (Succ j) rW0 t0)
                            kOpen = substKind j rO0 (substKind (Succ j) rW0 k)
                            aOpen = substTy (Succ j) (shiftRepl Zero rO0) (substTy (Succ (Succ j)) (shiftRepl Zero rW0) a)
                         in case applyOpen sig c local local' rW rO rObs (fill q (EVar i)) op de of
                                OpenedExpr deOpen _ ->
                                    case applyOpen sig j parentLocal parentLocal' rW0 rO0 rObs0 p opP dp of
                                        OpenedExpr dpOpen _ ->
                                            case applyOpen sig j parentLocal parentLocal' rW0 rO0 rObs0 cur opP dcur of
                                                OpenedExpr dcurOpen _ ->
                                                    let traceOpen = openTrace sig j parentLocal parentLocal' rW0 rO0 rObs0 p cur opP trace
                                                        rqOpen = openCtxReadyAt sig c local local' rW rO rObs q (EVar i) op rq de
                                                     in case openFocusAt c rW rO q (EVar i) of
                                                            Refl -> case openExprAtVarBelow i j rW rO of
                                                                Refl ->
                                                                    case sameSiblingsFromOpen
                                                                        sig
                                                                        ps
                                                                        ps'
                                                                        c
                                                                        local
                                                                        local'
                                                                        rW
                                                                        rO
                                                                        rObs
                                                                        q
                                                                        (EVar i)
                                                                        subRt
                                                                        op
                                                                        eqClose
                                                                        de of
                                                                        Refl ->
                                                                            QuietToFocus
                                                                                (Is c)
                                                                                (Is ps')
                                                                                (Is local')
                                                                                (Is rW)
                                                                                (Is rO)
                                                                                (Is rObs)
                                                                                rem'
                                                                                frames'
                                                                                op
                                                                                eqClose
                                                                                ( ChainFocus
                                                                                    (Is i)
                                                                                    (Is pOpen)
                                                                                    (Is parents')
                                                                                    (Is parentLocal')
                                                                                    (Is t0Open)
                                                                                    (Is f)
                                                                                    (Is kOpen)
                                                                                    (Is aOpen)
                                                                                    (Is curOpen)
                                                                                    (Is qOpen)
                                                                                    (Is subRt)
                                                                                    sp'
                                                                                    parentFrames'
                                                                                    deOpen
                                                                                    Refl
                                                                                    rqOpen
                                                                                    dpOpen
                                                                                    dcurOpen
                                                                                    traceOpen
                                                                                    subFocus'
                                                                                )

-- | Release a 'DirectFocus' once its focused package @cur@ is already an open 'RValue'.
releaseDirectOpenValue ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) (parentLocal :: List Entry) (t0 :: Ty) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (cur :: Expr) (q :: Context) ->
    WfSig sig ->
    FrameSplit sig [] r ps local frameT i p (TExists f k a) parents parentLocal t0 ->
    Frames sig [] r parents parentLocal t0 ->
    HasType sig local e ty ->
    fill q (EVar i) :~: e ->
    CtxReady q ->
    HasType sig parentLocal p (TExists f k a) ->
    HasType sig parentLocal cur (TExists f k a) ->
    StepsTo sig parentLocal p cur ->
    RValue (eraseTerm cur) ->
    FocusQuietOutcome sig r ps local frameT ty e (runtimeAtFrames ps q (closeFrames parents (eraseTerm cur)))
releaseDirectOpenValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq _ dcur trace openRv =
    case eqFill of
        Refl ->
            let ncParent = framesNoCoer parentFrames NCNil
                wgParent = framesRelWfCtx sig [] parents parentFrames EmptyCtx
             in case observeHeadOpen sig parentLocal ws wgParent ncParent f k a cur dcur openRv of
                    OpenWitnessAt (Is terminal) stepsT dt witness eqTerm ->
                        case witnessKindOpen sig parentLocal f k a terminal dt witness of
                            OpenWitnessKind (Is w) kw ->
                                let fullTrace = starTrans trace stepsT
                                 in case releaseFocusStack sig ([] :: List Entry) r ps i p parents parentLocal t0 f k a terminal w sp parentFrames witness fullTrace dt kw of
                                        FocusStackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) (Is eO) (Is eAct) rem' frames' op eqClose eqRepl obsTrace eqTermClose ->
                                            let qOpen = openContextAt i rW rO q
                                                nc' = framesNoCoer frames' NCNil
                                                wg' = framesRelWfCtx sig [] ps' frames' EmptyCtx
                                                rqOpen = openCtxReadyAt sig i local local' rW rO rObs q (EVar i) op rq de
                                             in case applyOpen sig i local local' rW rO rObs (fill q (EVar i)) op de of
                                                    OpenedExpr deOpen _ ->
                                                        case openFocusAt i rW rO q (EVar i) of
                                                            Refl -> case openExprAtVarEq i rW rO of
                                                                Refl -> case eqRepl of
                                                                    Refl ->
                                                                        case liftStepsOpen sig local' qOpen eO eAct ws wg' nc' rqOpen deOpen obsTrace of
                                                                            LiftedStep (Is qFinal) _ lifted eqCtx ->
                                                                                let eFinal = fill qFinal eAct
                                                                                    deFinal = preserveStepsOpen sig local' (fill qOpen eO) eFinal ws deOpen lifted
                                                                                 in case eqTerm of
                                                                                        Refl ->
                                                                                            case sameSiblingsFromOpen
                                                                                                sig
                                                                                                ps
                                                                                                ps'
                                                                                                i
                                                                                                local
                                                                                                local'
                                                                                                rW
                                                                                                rO
                                                                                                rObs
                                                                                                q
                                                                                                (EVar i)
                                                                                                (closeFrames parents (eraseTerm terminal))
                                                                                                op
                                                                                                eqClose
                                                                                                de of
                                                                                                Refl ->
                                                                                                    case eraseFill qFinal eAct of
                                                                                                        Refl -> case eqCtx (eraseTerm eAct) of
                                                                                                            Refl -> case closeEraseCtx ps' qOpen (eraseTerm eAct) of
                                                                                                                Refl -> case eqTermClose of
                                                                                                                    Refl ->
                                                                                                                        QuietToNested
                                                                                                                            (Is i)
                                                                                                                            (Is ps')
                                                                                                                            (Is local')
                                                                                                                            (Is rW)
                                                                                                                            (Is rO)
                                                                                                                            (Is rObs)
                                                                                                                            (Is eFinal)
                                                                                                                            rem'
                                                                                                                            frames'
                                                                                                                            op
                                                                                                                            eqClose
                                                                                                                            deFinal
                                                                                                                            lifted
                                                                                                                            Refl

-- | Release a 'DirectFocus' whose closed runtime package @closeFrames parents (eraseTerm cur)@ is already an 'RValue'.
releaseDirectValue ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) (parentLocal :: List Entry) (t0 :: Ty) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (cur :: Expr) (q :: Context) ->
    WfSig sig ->
    FrameSplit sig [] r ps local frameT i p (TExists f k a) parents parentLocal t0 ->
    Frames sig [] r parents parentLocal t0 ->
    HasType sig local e ty ->
    fill q (EVar i) :~: e ->
    CtxReady q ->
    HasType sig parentLocal p (TExists f k a) ->
    HasType sig parentLocal cur (TExists f k a) ->
    StepsTo sig parentLocal p cur ->
    RValue (closeFrames parents (eraseTerm cur)) ->
    FocusQuietOutcome sig r ps local frameT ty e (runtimeAtFrames ps q (closeFrames parents (eraseTerm cur)))
releaseDirectValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace rv =
    case D.shape parents (eraseTerm cur) of
        D.Free -> case rv of {}
        D.Witness -> case rv of {}
        D.App -> case rv of {}
        D.Unbox -> case rv of {}
        D.CoApp -> case rv of {}
        D.Case _ -> case rv of {}
        D.CaseR _ -> case rv of {}
        D.Let -> case rv of {}
        D.Fix -> case rv of {}
        D.IntAdd -> case rv of {}
        D.PrimOp1 -> case rv of {}
        D.PrimOp2 -> case rv of {}
        D.CaseLit -> case rv of {}
        D.Absurd -> case rv of {}
        D.Lam -> releaseDirectOpenValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace RVLam
        D.Box -> releaseDirectOpenValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace RVBox
        D.CoLam -> releaseDirectOpenValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace RVCoLam
        D.Lit -> releaseDirectOpenValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace RVLit
        D.Con imgs -> case eraseTerm cur of
            RCon _ _ _ xs -> case rv of
                RVCon closedReady -> case readyHead parents xs imgs closedReady of
                    Left openReady -> releaseDirectOpenValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace (RVCon openReady)
                    Right (ReadyHead atOuter rvOuter) -> popOuter atOuter rvOuter
        D.Package atOuter -> popOuter atOuter rv
  where
    popOuter ::
        forall jOuter valOuter.
        PackageAt parents jOuter valOuter ->
        RValue valOuter ->
        FocusQuietOutcome sig r ps local frameT ty e (runtimeAtFrames ps q (closeFrames parents (eraseTerm cur)))
    popOuter atOuter rvOuter = case origin parents parentFrames atOuter of
        Origin (Is grand) (Is pOuter) selOuter grandFrames _ -> case fieldIndex selOuter of
            Is jOuter -> case releaseAnyHeadStack sig r parents jOuter pOuter grand ws parentFrames selOuter grandFrames rvOuter of
                FoundReadyStack (Is jRel) so ->
                    liftDirectQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q jRel sp parentFrames de eqFill rq dp dcur trace so

-- | Release the bottom package of an 'ActiveFocus' whose closed runtime term is an 'RValue'.
releaseValueFocus ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (rt :: RTerm) ->
    WfSig sig ->
    ActiveFocus sig r ps local frameT ty e rt ->
    RValue rt ->
    FocusQuietOutcome sig r ps local frameT ty e rt
releaseValueFocus sig r ps local frameT ty e _ ws (DirectFocus (Is i) (Is p) (Is parents) (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) (Is cur) (Is q) sp parentFrames de eqFill rq dp dcur trace) rv =
    releaseDirectValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace (ctxValueFrames ps q rq rv)
releaseValueFocus sig r ps local frameT ty e _ ws (ChainFocus (Is i) (Is p) (Is parents) (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) (Is cur) (Is q) (Is subRt) sp parentFrames de eqFill rq dp dcur trace subFocus) rv =
    let subOut = releaseValueFocus sig r parents parentLocal t0 (TExists f k a) cur subRt ws subFocus (ctxValueFrames ps q rq rv)
     in liftChainQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q subRt sp parentFrames de eqFill rq dp dcur trace subOut

-- | Step an 'ActiveFocus' against a closed runtime step, structurally decreasing on @bound >= stackLen ps@.
stepActiveFocusBound ::
    foreach (sig :: Sig) (r :: Ty) (bound :: Nat) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (rt :: RTerm) ->
    WfSig sig ->
    LE (stackLen ps) bound ->
    ActiveFocus sig r ps local frameT ty e rt ->
    RStep rt out ->
    FocusStepOutcome sig r ps local frameT ty e rt out
stepActiveFocusBound sig r bound ps local frameT ty e _ ws le (DirectFocus (Is i) (Is p) (Is parents) (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) (Is cur) (Is q) sp parentFrames de eqFill rq dp dcur trace) rs =
    case invertRuntimeStep ps q rq rs of
        HoleValue rv ->
            FocusQuiet (releaseDirectValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace rv)
        HoleSteps rsCur ->
            case first parents (eraseTerm cur) rsCur of
                BodyStep localStep eqSub ->
                    let ncParent = framesNoCoer parentFrames NCNil
                        wgParent = framesRelWfCtx sig [] parents parentFrames EmptyCtx
                     in case reflectOpenStep sig parentLocal ws wgParent ncParent cur dcur localStep of
                            ReflectOpen (Is cur') stepsCur dcur' eqCur' ->
                                case eqCur' of
                                    Refl -> case eqSub of
                                        Refl -> case rStepUnique (runtimeStepFrames ps q rq rsCur) rs of
                                            Refl ->
                                                FocusReal
                                                    ( DirectFocus
                                                        (Is i)
                                                        (Is p)
                                                        (Is parents)
                                                        (Is parentLocal)
                                                        (Is t0)
                                                        (Is f)
                                                        (Is k)
                                                        (Is a)
                                                        (Is cur')
                                                        (Is q)
                                                        sp
                                                        parentFrames
                                                        de
                                                        eqFill
                                                        rq
                                                        dp
                                                        dcur'
                                                        (starTrans trace stepsCur)
                                                    )
                FirstDemand _ (Head atOuter rvOuter) ->
                    case origin parents parentFrames atOuter of
                        Origin (Is grand) (Is pOuter) selOuter grandFrames _ -> case fieldIndex selOuter of
                            Is jOuter -> case releaseAnyHeadStack sig r parents jOuter pOuter grand ws parentFrames selOuter grandFrames rvOuter of
                                FoundReadyStack (Is jRel) so ->
                                    FocusQuiet (liftDirectQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q jRel sp parentFrames de eqFill rq dp dcur trace so)
                FirstDemand path (Cursor atOuter _) ->
                    let lt = fieldFrameLt ps i p parents (splitToFieldFrame sp)
                     in case bound of
                            Zero -> case notLtZero (ltLeTrans lt le) of {}
                            Succ bound' ->
                                case origin parents parentFrames atOuter of
                                    Origin (Is grand) (Is pOuter) selOuter _ _ -> case fieldIndex selOuter of
                                        Is jOuter -> case splitFrames sig [] r parents parentFrames selOuter of
                                            SplitAt (Is grandLocal) (Is tGrand) (Is fO) (Is kO) (Is aO) dpOuter spOuter grandFrames ->
                                                let actCur = active sig cur dcur path
                                                 in case fromActiveContext cur jOuter actCur of
                                                        FromActive (Is qCur) rqCur eqFillCur ->
                                                            case eqFillCur of
                                                                Refl -> case initialRuntimeFrames parents qCur jOuter of
                                                                    Refl -> case fieldFrameClose parents jOuter pOuter grand selOuter of
                                                                        Refl ->
                                                                            let childRt = runtimeAtFrames parents qCur (closeFrames grand (eraseTerm pOuter))
                                                                                childFocus =
                                                                                    DirectFocus
                                                                                        (Is jOuter)
                                                                                        (Is pOuter)
                                                                                        (Is grand)
                                                                                        (Is grandLocal)
                                                                                        (Is tGrand)
                                                                                        (Is fO)
                                                                                        (Is kO)
                                                                                        (Is aO)
                                                                                        (Is pOuter)
                                                                                        (Is qCur)
                                                                                        spOuter
                                                                                        grandFrames
                                                                                        dcur
                                                                                        Refl
                                                                                        rqCur
                                                                                        dpOuter
                                                                                        dpOuter
                                                                                        StarRefl
                                                                             in case stepActiveFocusBound
                                                                                    sig
                                                                                    r
                                                                                    bound'
                                                                                    parents
                                                                                    parentLocal
                                                                                    t0
                                                                                    (TExists f k a)
                                                                                    (fill qCur (EVar jOuter))
                                                                                    childRt
                                                                                    ws
                                                                                    (ltSuccToLe (ltLeTrans lt le))
                                                                                    childFocus
                                                                                    rsCur of
                                                                                    FocusQuiet subQuiet ->
                                                                                        FocusQuiet (liftChainQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q childRt sp parentFrames de eqFill rq dp dcur trace subQuiet)
                                                                                    FocusReal childNext ->
                                                                                        case rStepTarget childRt rsCur of
                                                                                            Is subNextRt -> case rStepUnique (runtimeStepFrames ps q rq rsCur) rs of
                                                                                                Refl ->
                                                                                                    FocusReal
                                                                                                        ( ChainFocus
                                                                                                            (Is i)
                                                                                                            (Is p)
                                                                                                            (Is parents)
                                                                                                            (Is parentLocal)
                                                                                                            (Is t0)
                                                                                                            (Is f)
                                                                                                            (Is k)
                                                                                                            (Is a)
                                                                                                            (Is cur)
                                                                                                            (Is q)
                                                                                                            (Is subNextRt)
                                                                                                            sp
                                                                                                            parentFrames
                                                                                                            de
                                                                                                            eqFill
                                                                                                            rq
                                                                                                            dp
                                                                                                            dcur
                                                                                                            trace
                                                                                                            childNext
                                                                                                        )
stepActiveFocusBound sig r bound ps local frameT ty e _ ws le (ChainFocus (Is i) (Is p) (Is parents) (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) (Is cur) (Is q) (Is subRt) sp parentFrames de eqFill rq dp dcur trace subFocus) rs =
    case invertRuntimeStep ps q rq rs of
        HoleValue rvSub ->
            let subOut = releaseValueFocus sig r parents parentLocal t0 (TExists f k a) cur subRt ws subFocus rvSub
             in FocusQuiet (liftChainQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q subRt sp parentFrames de eqFill rq dp dcur trace subOut)
        HoleSteps rsSub ->
            let lt = fieldFrameLt ps i p parents (splitToFieldFrame sp)
             in case bound of
                    Zero -> case notLtZero (ltLeTrans lt le) of {}
                    Succ bound' ->
                        case stepActiveFocusBound sig r bound' parents parentLocal t0 (TExists f k a) cur subRt ws (ltSuccToLe (ltLeTrans lt le)) subFocus rsSub of
                            FocusQuiet subQuiet ->
                                FocusQuiet (liftChainQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q subRt sp parentFrames de eqFill rq dp dcur trace subQuiet)
                            FocusReal subNext ->
                                case rStepTarget subRt rsSub of
                                    Is subNextRt -> case rStepUnique (runtimeStepFrames ps q rq rsSub) rs of
                                        Refl ->
                                            FocusReal
                                                ( ChainFocus
                                                    (Is i)
                                                    (Is p)
                                                    (Is parents)
                                                    (Is parentLocal)
                                                    (Is t0)
                                                    (Is f)
                                                    (Is k)
                                                    (Is a)
                                                    (Is cur)
                                                    (Is q)
                                                    (Is subNextRt)
                                                    sp
                                                    parentFrames
                                                    de
                                                    eqFill
                                                    rq
                                                    dp
                                                    dcur
                                                    trace
                                                    subNext
                                                )

-- | Top-level state of the multi-frame lazy existential machine.
data MachineState (sig :: Sig) (r :: Ty) (rt :: RTerm) where
    Plain ::
        Is ps ->
        Is e ->
        Nested sig [] r ps e ->
        MachineState sig r (closeFrames ps (eraseTerm e))
    Focused ::
        Is ps ->
        Is local ->
        Is t ->
        Is e ->
        ActiveFocus sig r ps local t t e rt ->
        MachineState sig r rt

-- | Verified transition of the multi-frame machine matching one closed runtime step, recording silent frame releases.
data MachineTransition (sig :: Sig) (r :: Ty) (rt :: RTerm) (out :: RTerm) where
    MachineTransition ::
        Nat ->
        MachineState sig r out ->
        MachineTransition sig r rt out

addQuiet :: Nat -> MachineTransition sig r rt out -> MachineTransition sig r rt out
addQuiet k (MachineTransition n st) = MachineTransition (addNat k n) st

-- | Bounded silent-drain and single-step reflection for a 'Plain' configuration.
reflectPlainBound ::
    foreach (sig :: Sig) (r :: Ty) (d :: Nat) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Nested sig [] r ps e ->
    LE (stackLen ps) d ->
    RStep (closeFrames ps (eraseTerm e)) out ->
    MachineTransition sig r (closeFrames ps (eraseTerm e)) out
reflectPlainBound sig r d ps e ws (Nested frames de) bound rs =
    case first ps (eraseTerm e) rs of
        BodyStep localStep eqOut ->
            case frameInfo sig [] r ps frames of
                FrameInfo (Is local) _ ->
                    let nc = framesNoCoer frames NCNil
                        wg = framesRelWfCtx sig [] ps frames EmptyCtx
                     in case reflectOpenStep sig local ws wg nc e de localStep of
                            ReflectOpen (Is e') _ de' eqE' ->
                                case eqE' of
                                    Refl -> case eqOut of
                                        Refl -> MachineTransition Zero (Plain (Is ps) (Is e') (Nested frames de'))
        FirstDemand _ (Head at rv) ->
            case origin ps frames at of
                orig -> case releaseAnyHead sig r ps e ws frames de orig rv of
                    ReleasedFrame (Is ps') (Is e') rem' next eqRt ->
                        case removedLen ps ps' rem' of
                            Refl -> case d of
                                Zero -> case bound of {}
                                Succ d' -> case bound of
                                    LESucc bound' -> case eqRt of
                                        Refl -> addQuiet (Succ Zero) (reflectPlainBound sig r d' ps' e' ws next bound' rs)
        FirstDemand path (Cursor at _) ->
            case frameInfo sig [] r ps frames of
                FrameInfo (Is local) (Is t) ->
                    case origin ps frames at of
                        Origin (Is parents) (Is p) sel _ _ -> case fieldIndex sel of
                            Is i -> case splitFrames sig [] r ps frames sel of
                                SplitAt (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) dp sp parentFrames ->
                                    case fromActiveContext e i (active sig e de path) of
                                        FromActive (Is q) rq eqFill ->
                                            case eqFill of
                                                Refl -> case initialRuntimeFrames ps q i of
                                                    Refl -> case fieldFrameClose ps i p parents sel of
                                                        Refl ->
                                                            let af =
                                                                    DirectFocus
                                                                        (Is i)
                                                                        (Is p)
                                                                        (Is parents)
                                                                        (Is parentLocal)
                                                                        (Is t0)
                                                                        (Is f)
                                                                        (Is k)
                                                                        (Is a)
                                                                        (Is p)
                                                                        (Is q)
                                                                        sp
                                                                        parentFrames
                                                                        de
                                                                        Refl
                                                                        rq
                                                                        dp
                                                                        dp
                                                                        StarRefl
                                                             in case stepActiveFocusBound sig r (stackLen ps) ps local t t (fill q (EVar i)) (runtimeAtFrames ps q (closeFrames parents (eraseTerm p))) ws (leRefl (stackLen ps)) af rs of
                                                                    FocusReal af' -> MachineTransition Zero (Focused (Is ps) (Is local) (Is t) (Is (fill q (EVar i))) af')
                                                                    FocusQuiet quiet -> case quiet of
                                                                        QuietToNested _ (Is ps') _ _ _ _ (Is eFinal) rem' frames' _ _ deFinal _ eqRt ->
                                                                            case removedLen ps ps' rem' of
                                                                                Refl -> case d of
                                                                                    Zero -> case bound of {}
                                                                                    Succ d' -> case bound of
                                                                                        LESucc bound' -> case eqRt of
                                                                                            Refl -> addQuiet (Succ Zero) (reflectPlainBound sig r d' ps' eFinal ws (Nested frames' deFinal) bound' rs)
                                                                        QuietToFocus (Is c) (Is ps') (Is local') (Is rW) (Is rO) _ rem' _ _ _ af' ->
                                                                            case removedLen ps ps' rem' of
                                                                                Refl -> case d of
                                                                                    Zero -> case bound of {}
                                                                                    Succ d' -> case bound of
                                                                                        LESucc bound' ->
                                                                                            addQuiet
                                                                                                (Succ Zero)
                                                                                                ( reflectFocusedBound
                                                                                                    sig
                                                                                                    r
                                                                                                    d'
                                                                                                    ps'
                                                                                                    local'
                                                                                                    (substTy c rO (substTy (Succ c) rW t))
                                                                                                    (substE c rO (substE (Succ c) rW (fill q (EVar i))))
                                                                                                    (runtimeAtFrames ps q (closeFrames parents (eraseTerm p)))
                                                                                                    ws
                                                                                                    af'
                                                                                                    bound'
                                                                                                    rs
                                                                                                )

reflectFocusedBound ::
    foreach (sig :: Sig) (r :: Ty) (d :: Nat) (ps :: List Expr) (local :: List Entry) (t :: Ty) (e :: Expr) (rt :: RTerm) ->
    WfSig sig ->
    ActiveFocus sig r ps local t t e rt ->
    LE (stackLen ps) d ->
    RStep rt out ->
    MachineTransition sig r rt out
reflectFocusedBound sig r d ps local t e rt ws af bound rs =
    case stepActiveFocusBound sig r (stackLen ps) ps local t t e rt ws (leRefl (stackLen ps)) af rs of
        FocusReal af' -> MachineTransition Zero (Focused (Is ps) (Is local) (Is t) (Is e) af')
        FocusQuiet quiet -> case quiet of
            QuietToNested _ (Is ps') _ _ _ _ (Is eFinal) rem' frames' _ _ deFinal _ eqRt ->
                case removedLen ps ps' rem' of
                    Refl -> case d of
                        Zero -> case bound of {}
                        Succ d' -> case bound of
                            LESucc bound' -> case eqRt of
                                Refl -> addQuiet (Succ Zero) (reflectPlainBound sig r d' ps' eFinal ws (Nested frames' deFinal) bound' rs)
            QuietToFocus (Is c) (Is ps') (Is local') (Is rW) (Is rO) _ rem' _ _ _ af' ->
                case removedLen ps ps' rem' of
                    Refl -> case d of
                        Zero -> case bound of {}
                        Succ d' -> case bound of
                            LESucc bound' ->
                                addQuiet
                                    (Succ Zero)
                                    ( reflectFocusedBound
                                        sig
                                        r
                                        d'
                                        ps'
                                        local'
                                        (substTy c rO (substTy (Succ c) rW t))
                                        (substE c rO (substE (Succ c) rW e))
                                        rt
                                        ws
                                        af'
                                        bound'
                                        rs
                                    )

{- | Complete single-step converse erasure simulation for the multi-frame machine.
Every closed runtime step @RStep rt out@ of any 'MachineState' (plain or
focused, at any stack depth, across all 17 evaluation contexts) transitions
to a well-typed 'MachineState sig r out'.
-}
reflectMachineStep ::
    foreach (sig :: Sig) (r :: Ty) (rt :: RTerm) ->
    WfSig sig ->
    MachineState sig r rt ->
    RStep rt out ->
    MachineTransition sig r rt out
reflectMachineStep sig r _ ws (Plain (Is ps) (Is e) nested) rs =
    reflectPlainBound sig r (stackLen ps) ps e ws nested (leRefl (stackLen ps)) rs
reflectMachineStep sig r rt ws (Focused (Is ps) (Is local) (Is t) (Is e) af) rs =
    reflectFocusedBound sig r (stackLen ps) ps local t e rt ws af (leRefl (stackLen ps)) rs

-- | Multi-step converse erasure simulation across any finite runtime trace 'RStepsTo'.
reflectMachineSteps ::
    foreach (sig :: Sig) (r :: Ty) (rt :: RTerm) (rt' :: RTerm) ->
    WfSig sig ->
    MachineState sig r rt ->
    RStepsTo rt rt' ->
    MachineTransition sig r rt rt'
reflectMachineSteps _ _ _ _ _ st StarRefl = MachineTransition Zero st
reflectMachineSteps sig r rt rt' ws st (StarStep rs rest) =
    case rStepTarget rt rs of
        Is mid -> case reflectMachineStep sig r rt ws st rs of
            MachineTransition q1 st1 -> case reflectMachineSteps sig r mid rt' ws st1 rest of
                MachineTransition q2 st2 -> MachineTransition (addNat q1 q2) st2

--------------------------------------------------------------------------------
-- 6. Multi-frame progress for Nested and MachineState
--------------------------------------------------------------------------------

-- | Existentially packaged runtime step out of @rt@.
data RStepOut (rt :: RTerm) where
    RStepOut :: Is out -> RStep rt out -> RStepOut rt

-- | Proof that a context entry is a term, retained, or relevant-type binding (not an erased 'EType').
data NotTypeEntry (en :: Entry) where
    NTETerm :: NotTypeEntry (ETerm a)
    NTERet :: NotTypeEntry (ERet a)
    NTETypeR :: NotTypeEntry (ETypeR a)

-- | Existentially packaged leaf 'LookupEntry' of an 'Occurrence.Active' path.
data SomeBinding (g :: List Entry) (i :: Nat) where
    SomeBinding :: LookupEntry g i en -> NotTypeEntry en -> SomeBinding g i

lookupEntryVal :: foreach (g :: List Entry) -> LookupEntry g i en -> Is en
lookupEntryVal (e : _) EHere = Is (shiftEntry Zero e)
lookupEntryVal (_ : g) (EThere l) = case lookupEntryVal g l of
    Is e -> Is (shiftEntry Zero e)

unShiftNotType :: foreach (en :: Entry) -> NotTypeEntry (shiftEntry Zero en) -> NotTypeEntry en
unShiftNotType (ETerm _) NTETerm = NTETerm
unShiftNotType (ERet _) NTERet = NTERet
unShiftNotType (ETypeR _) NTETypeR = NTETypeR
unShiftNotType (EType _) nte = case nte of {}
unShiftNotType (ECoer _ _) nte = case nte of {}
unShiftNotType (ECoerR _ _) nte = case nte of {}

-- | Recover the 'Origin' of any blocked active variable inside a 'Frames' context.
activeOrigin ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (i :: Nat) ->
    Frames sig [] r ps local t ->
    SomeBinding local i ->
    Origin sig [] r ps i (closeFrames ps (RVar i))
activeOrigin _ _ [] _ Base (SomeBinding l _) = case l of {}
activeOrigin _ _ (p : ps) Zero (Push dp parentFrames) (SomeBinding EHere _) =
    Origin (Is ps) (Is p) ThisField parentFrames dp
activeOrigin _ _ (_ : _) (Succ Zero) (Push _ _) (SomeBinding (EThere EHere) nte) = case nte of {}
activeOrigin sig r (_ : ps) (Succ (Succ i)) (Push _ parentFrames) (SomeBinding (EThere (EThere l)) nte) =
    case frameInfo sig [] r ps parentFrames of
        FrameInfo (Is parentLocal) _ -> case lookupEntryVal parentLocal l of
            Is en0 ->
                let nte1 = unShiftNotType (shiftEntry Zero en0) nte
                    nte0 = unShiftNotType en0 nte1
                 in case activeOrigin sig r ps i parentFrames (SomeBinding l nte0) of
                        Origin parents p sel grandFrames dp -> Origin parents p (OuterField sel) grandFrames dp

-- | Extract the 'LookupEntry' and 'NotTypeEntry' at the leaf of an 'Occurrence.Active' path.
activeBinding :: foreach (g :: List Entry) -> Active sig g e ty i -> SomeBinding g i
activeBinding _ (At (Term l)) = SomeBinding l NTETerm
activeBinding _ (At (Retained l)) = SomeBinding l NTERet
activeBinding _ (At (RelevantType l)) = SomeBinding l NTETypeR
activeBinding g (Through _ _ sub) = activeBinding g sub
activeBinding g (UnderCloseCo _ sub) = case activeBinding (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) : g) sub of
    SomeBinding (EThere l) nte -> case lookupEntryVal g l of
        Is en0 -> SomeBinding l (unShiftNotType en0 nte)

-- | Unconditional progress for any expression typed in a frame stack, bounded by @(stackLen ps, headCastWeight e)@.
progressInFramesBound ::
    foreach (sig :: Sig) (r :: Ty) (d :: Nat) (ps :: List Expr) (n :: Nat) (e :: Expr) ->
    WfSig sig ->
    LE (stackLen ps) d ->
    LE (headCastWeight e) n ->
    Frames sig [] r ps local frameT ->
    HasType sig local e ty ->
    Either (RValue (closeFrames ps (eraseTerm e))) (RStepOut (closeFrames ps (eraseTerm e)))
progressInFramesBound sig r d ps n e ws dBound wBound frames de =
    case frameInfo sig [] r ps frames of
        FrameInfo (Is local) _ ->
            let nc = framesNoCoer frames NCNil
                wg = framesRelWfCtx sig [] ps frames EmptyCtx
             in case progressOpen sig local ws wg nc e de of
                    OpenDone v -> Left (closeValue ps e v)
                    OpenNext (Is e') st -> case eraseStepW sig e de st of
                        SimOneW rstep -> Right (RStepOut (Is (closeFrames ps (eraseTerm e'))) (closeStep ps (eraseTerm e) rstep))
                        SimZeroW eq lt -> case n of
                            Zero -> case notLtZero (ltLeTrans lt wBound) of {}
                            Succ n' -> case eq of
                                Refl ->
                                    progressInFramesBound
                                        sig
                                        r
                                        d
                                        ps
                                        n'
                                        e'
                                        ws
                                        dBound
                                        (ltSuccToLe (ltLeTrans lt wBound))
                                        frames
                                        (preserveOpen sig local ws e de st)
                    OpenBlocked (Is i) act ->
                        case fromActiveContext e i act of
                            FromActive (Is q) rq eqFill ->
                                case activeOrigin sig r ps i frames (activeBinding local act) of
                                    Origin (Is parents) (Is p) sel parentFrames dp ->
                                        let lt = fieldFrameLt ps i p parents sel
                                         in case d of
                                                Zero -> case notLtZero (ltLeTrans lt dBound) of {}
                                                Succ d' ->
                                                    case progressInFramesBound
                                                        sig
                                                        r
                                                        d'
                                                        parents
                                                        (headCastWeight p)
                                                        p
                                                        ws
                                                        (ltSuccToLe (ltLeTrans lt dBound))
                                                        (leRefl (headCastWeight p))
                                                        parentFrames
                                                        dp of
                                                        Right (RStepOut (Is pOut) rp) ->
                                                            case eqFill of
                                                                Refl -> case initialRuntimeFrames ps q i of
                                                                    Refl -> case fieldFrameClose ps i p parents sel of
                                                                        Refl ->
                                                                            Right (RStepOut (Is (runtimeAtFrames ps q pOut)) (runtimeStepFrames ps q rq rp))
                                                        Left rv ->
                                                            case releaseAnyHeadStack sig r ps i p parents ws frames sel parentFrames rv of
                                                                FoundReadyStack (Is j) (StackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose) ->
                                                                    case applyOpen sig j local local' rW rO rObs e op de of
                                                                        OpenedExpr de' eqE ->
                                                                            let e' = substE j rO (substE (Succ j) rW e)
                                                                             in case removedLen ps ps' rem' of
                                                                                    Refl -> case dBound of
                                                                                        LESucc dBound' -> case eqClose (eraseTerm e) of
                                                                                            Refl -> case eqE of
                                                                                                Refl ->
                                                                                                    progressInFramesBound
                                                                                                        sig
                                                                                                        r
                                                                                                        d'
                                                                                                        ps'
                                                                                                        (headCastWeight e')
                                                                                                        e'
                                                                                                        ws
                                                                                                        dBound'
                                                                                                        (leRefl (headCastWeight e'))
                                                                                                        frames'
                                                                                                        de'

-- | Every well-typed expression under a frame stack either erases to a runtime value or takes a runtime step.
progressInFrames ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Frames sig [] r ps local frameT ->
    HasType sig local e ty ->
    Either (RValue (closeFrames ps (eraseTerm e))) (RStepOut (closeFrames ps (eraseTerm e)))
progressInFrames sig r ps e ws = progressInFramesBound sig r (stackLen ps) ps (headCastWeight e) e ws (leRefl (stackLen ps)) (leRefl (headCastWeight e))

-- | Every well-typed nested lexical configuration either erases to a runtime value or takes a runtime step.
progressNested ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Nested sig [] r ps e ->
    Either (RValue (closeFrames ps (eraseTerm e))) (RStepOut (closeFrames ps (eraseTerm e)))
progressNested sig r ps e ws (Nested frames de) = progressInFrames sig r ps e ws frames de

-- | Progress for an 'ActiveFocus', bounded by @stackLen ps@.
progressActiveFocusBound ::
    foreach (sig :: Sig) (r :: Ty) (d :: Nat) (ps :: List Expr) (local :: List Entry) (frameT :: Ty) (ty :: Ty) (e :: Expr) (rt :: RTerm) ->
    WfSig sig ->
    LE (stackLen ps) d ->
    ActiveFocus sig r ps local frameT ty e rt ->
    Either (RValue rt) (RStepOut rt)
progressActiveFocusBound sig r d ps local frameT ty e _ ws dBound (DirectFocus (Is i) (Is p) (Is parents) (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) (Is cur) (Is q) sp parentFrames de eqFill rq dp dcur trace) =
    case progressInFrames sig r parents cur ws parentFrames dcur of
        Right (RStepOut (Is curOut) rsCur) -> Right (RStepOut (Is (runtimeAtFrames ps q curOut)) (runtimeStepFrames ps q rq rsCur))
        Left rvCur ->
            case releaseDirectValue sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q ws sp parentFrames de eqFill rq dp dcur trace rvCur of
                QuietToNested _ (Is ps') _ _ _ _ (Is eFinal) _ frames' _ _ deFinal _ eqRt ->
                    case eqRt of
                        Refl -> progressInFrames sig r ps' eFinal ws frames' deFinal
                QuietToFocus (Is c) (Is ps') (Is local') (Is rW) (Is rO) _ rem' _ _ _ af' ->
                    case removedLen ps ps' rem' of
                        Refl -> case d of
                            Zero -> case dBound of {}
                            Succ d' -> case dBound of
                                LESucc dBound' ->
                                    progressActiveFocusBound
                                        sig
                                        r
                                        d'
                                        ps'
                                        local'
                                        (substTy c rO (substTy (Succ c) rW frameT))
                                        (substTy c rO (substTy (Succ c) rW ty))
                                        (substE c rO (substE (Succ c) rW e))
                                        (runtimeAtFrames ps q (closeFrames parents (eraseTerm cur)))
                                        ws
                                        dBound'
                                        af'
progressActiveFocusBound sig r d ps local frameT ty e _ ws dBound (ChainFocus (Is i) (Is p) (Is parents) (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) (Is cur) (Is q) (Is subRt) sp parentFrames de eqFill rq dp dcur trace subFocus) =
    let lt = fieldFrameLt ps i p parents (splitToFieldFrame sp)
     in case d of
            Zero -> case notLtZero (ltLeTrans lt dBound) of {}
            Succ d' ->
                case progressActiveFocusBound sig r d' parents parentLocal t0 (TExists f k a) cur subRt ws (ltSuccToLe (ltLeTrans lt dBound)) subFocus of
                    Right (RStepOut (Is subOut) rsSub) -> Right (RStepOut (Is (runtimeAtFrames ps q subOut)) (runtimeStepFrames ps q rq rsSub))
                    Left rvSub ->
                        let subOut = releaseValueFocus sig r parents parentLocal t0 (TExists f k a) cur subRt ws subFocus rvSub
                         in case liftChainQuiet sig r ps local frameT ty e i p parents parentLocal t0 f k a cur q subRt sp parentFrames de eqFill rq dp dcur trace subOut of
                                QuietToNested _ (Is ps') _ _ _ _ (Is eFinal) _ frames' _ _ deFinal _ eqRt ->
                                    case eqRt of
                                        Refl -> progressInFrames sig r ps' eFinal ws frames' deFinal
                                QuietToFocus (Is c) (Is ps') (Is local') (Is rW) (Is rO) _ rem' _ _ _ af' ->
                                    case removedLen ps ps' rem' of
                                        Refl -> case dBound of
                                            LESucc dBound' ->
                                                progressActiveFocusBound
                                                    sig
                                                    r
                                                    d'
                                                    ps'
                                                    local'
                                                    (substTy c rO (substTy (Succ c) rW frameT))
                                                    (substTy c rO (substTy (Succ c) rW ty))
                                                    (substE c rO (substE (Succ c) rW e))
                                                    (runtimeAtFrames ps q subRt)
                                                    ws
                                                    dBound'
                                                    af'

-- | Unconditional progress outcome for the multi-frame lazy existential machine.
data MachineProgress (sig :: Sig) (r :: Ty) (rt :: RTerm) where
    MachineValue :: RValue rt -> MachineProgress sig r rt
    MachineSteps :: Is out -> RStep rt out -> MachineTransition sig r rt out -> MachineProgress sig r rt

{- | Full multi-frame progress: every well-typed 'MachineState' either has a
closed runtime value or takes a verified 'MachineTransition' matching an 'RStep'.
-}
progressMachine ::
    foreach (sig :: Sig) (r :: Ty) (rt :: RTerm) ->
    WfSig sig ->
    MachineState sig r rt ->
    MachineProgress sig r rt
progressMachine sig r _ ws st@(Plain (Is ps) (Is e) nested) =
    case progressNested sig r ps e ws nested of
        Left rv -> MachineValue rv
        Right (RStepOut (Is out) rs) -> MachineSteps (Is out) rs (reflectMachineStep sig r (closeFrames ps (eraseTerm e)) ws st rs)
progressMachine sig r rt ws st@(Focused (Is ps) (Is local) (Is t) (Is e) af) =
    case progressActiveFocusBound sig r (stackLen ps) ps local t t e rt ws (leRefl (stackLen ps)) af of
        Left rv -> MachineValue rv
        Right (RStepOut (Is out) rs) -> MachineSteps (Is out) rs (reflectMachineStep sig r rt ws st rs)
