{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Consistency-free fragment-F overlay over 'HasKind', 'HasType', 'CoHas',
and 'RCoHas' for function extensionality, implementing R1 through R9, LAD
items 1 through 10 (including Inv / item 6), G1-R, R-Dep, binder-finiteness
rows (i) through (iv), Q1 decision (B), 'ELet', 'LTyFixNat', 'LTyFixNatR',
and the Stage B 'CFunExt' hook slot.

See Note [Fragment-F overlay and Q1 decision (B)].
-}
module DHCore.Dep.FunExt.Overlay (
    -- * Binder finiteness status and mode contexts
    VarStatus (..),
    eqVarStatus,
    isFiniteStatus (..),
    rdepAllowInTy (..),
    rdepMask (..),
    modeOfGround (..),
    modeOfTermMode (..),
    ModeCtx,
    ModeCtxAligned (..),
    coerModeCtx (..),
    worldModeCtx,
    lookupVarStatus (..),
    exprVarsFinite (..),
    letGroundStatus (..),
    letGroundStatusAux (..),
    letOtherStatus (..),
    letOtherStatusAux (..),
    letBinderStatus (..),
    fieldBinderStatus (..),
    fieldBinderStatusAux (..),
    rdepLetOther,
    AppFiniteOk (..),
    MaskFree (..),
    TermBinderKind (..),
    LetBinderKind (..),
    telModeCtx (..),

    -- * Fragment-F restrictions (R2, R6, R7, G1-R, R-Dep)
    FCoKind (..),
    fCoKindClosed,
    ModeLRestriction (..),
    FProArgs (..),
    FCallArgs (..),
    FRoleArgsEq (..),

    -- * Mutually inductive fragment-F overlay judgments
    FHasKind (..),
    FHasType (..),
    FNatSuccAlt (..),
    FNatRSuccAlt (..),
    FCoHas (..),
    FRCoHas (..),
    FCoFunExtPremise (..),
    FProCoArgs (..),
    FTelKinds (..),
    FAppSpine (..),
    eqLeft (..),
    eqRight (..),
    eqAltTy (..),
    lowerShiftTy,
    mkRetFunShift,
    mkRetFunNatRSucc,

    -- * Embeddings into kernel judgments
    fHasKindToHasKind,
    fHasKindToFKinded,
    fHasTypeToHasType,
    fCoHasToCoHas,
    fRCoHasToRCoHas,

    -- * Negative-control / fail-closed predicates
    isClosedG1RKind,
    isGroundType,
    modeLRestrictionCheck,
) where

import DHCore.Dep.AlmostDevoid (DevoidCo)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseE (..), eraseTy (..))
import DHCore.Dep.EraseCoerFree (NoVarU)
import DHCore.Dep.Fresh (FreshDecision (..), FreshTy, LetIndexOk, freshDecisionTy, freshShiftedTy)
import DHCore.Dep.FunExt.GroundArrow (GroundDatatype (..), GroundDecl (..))
import DHCore.Dep.FunExt.IdxEq (IdxKindF (..))
import DHCore.Dep.FunExt.SemRel (EqOrientation (..), NominalEqDecl (..), eqSlotFor (..))
import DHCore.Dep.FunExt.TyEq (ClosedKind (..), ClosedTy (..), FKinded, FunExtWorld (..), idxKindFToClosed)
import DHCore.Dep.FunExt.TyEq qualified as TyEq
import DHCore.Dep.FunExt.World (isSizeTy (..))
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Logical.FixNatSyntax (
    LamB (..),
    NatDecl,
    RetIhTy,
    RetSuccCtx,
    RetZeroCtx,
    arrsTy (..),
    lamsLen (..),
    natFixN (..),
    natFixR (..),
    telCtx (..),
    telLift (..),
 )
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    FieldsOf (..),
    Lookup (..),
    MultProd (..),
    Role (..),
    Sig,
    lookupAlgInd,
 )
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    applyArgs (..),
    instCo (..),
    instTm (..),
    lowerTy (..),
    reflect (..),
    shiftCo (..),
    shiftE (..),
    shiftTy (..),
    shiftTyN (..),
    substParamsD (..),
    tConApp (..),
    tConSpine (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
    Apart,
    CoArgs (..),
    CoHas (..),
    Entry (..),
    EvalMode (..),
    FieldMultsOk (..),
    FunView (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    KArgs (..),
    LookupEntry (..),
    RCoArgs (..),
    RCoHas (..),
    RolesSig,
    SlotMultsOk (..),
    SlotsOkM (..),
    Step,
    TypeRetKind (..),
    WfResultKind (..),
    icrLifted,
    kArrLifted,
    liftedResult,
    relCtx (..),
    wfKTyLifted,
    wfKType,
 )
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (absurd)
import GHC.List (List)

{- Note [Fragment-F overlay and Q1 decision (B)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module defines the consistency-free fragment-F overlay judgments
'FHasKind', 'FHasType', 'FCoHas', and 'FRCoHas'. Every constructor enforces
the restrictions required by the semantic consistency model:

  1. R2 and R6: ground datatypes are limited to @Bool@, @Nat@, and @E@
     ('GroundDecl'), and propositional equality is 'NominalEqDecl'.
  2. R7: every @ModeL@ lambda or arrow domain is a ground datatype in @U_F@
     ('ModeLRestriction').
  3. G1-R: every coercion equation in @TCoArr@, @ECoLam@, and @CCoArr@ has
     endpoint kinds in 'FCoKind' (either @KType@ or a closed 'IdxKindF').
  4. R-Dep: variables occurring in types ('FKVarO', 'FKVarR') have closed
     fragment-F index kinds ('IdxKindF').
  5. LAD item 1 (finiteness at L-positions): an argument applied to a @ModeL@
     function must pass 'exprVarsFinite' in the current 'ModeCtx'.
  6. LAD item 6 (Inv): 'FRCFunInst' and 'FRCCoInst' carry 'FHasKind'
     derivations for both endpoints of the underlying representational
     coercion.
  7. LAD items 8 and 9: 'FCCall' requires a logical 'FHasType' function and
     ground-typed arguments; 'FCStep' requires endpoints at a closed
     'IdxKindF'.
  8. Binder-finiteness rows (i) through (iv):
       (i)   @ELam ModeL@ / @ELamR ModeL@ binds 'VSFinite'; @ModeP@ binds
             'VSProg'.
       (ii)  @ELet@ binds 'VSFinite' when its right-hand side passes
             'exprVarsFinite', and 'VSProg' otherwise.
       (iii) A constructor field of @Nat@ (@S pred@) in @ECase@ / @ECaseR@
             binds 'VSFinite' when the scrutinee passes 'exprVarsFinite',
             and 'VSProg' otherwise.
       (iv)  A beta-redex @EApp (ELam ...) arg@ or @EApp (ELamR ...) arg@
             with a finite argument allows the lambda binder to be 'VSFinite'
             in 'FTyAppBeta' / 'FTyAppRBeta'.
  9. Q1 decision (B): in 'FTyFixNat' and 'FTyFixNatR', the induction
     hypothesis @ih@ is always bound as 'VSProg'. This matches the source
     checker, admits both @plus@ and @plusZ@ (including a @-O0@ @let ds = ih@
     before @case ds of Refl co1 -> ...@, because @Refl@ carries only an
     equation slot and no L-position), and needs no R7 exception. Option (A)
     (marking @ih@ finite when the fixed point is finite and @x@ is @ModeL@)
     remains a possible future widening if real Core places a recursive
     result at a logical position.
 10. Stage B plug-in slot: 'FCFunExtSlot' records the exact premises of the
     planned @CFunExt@ rule without modifying "DHCore.Dep.Syntax" or
     "DHCore.Dep.Typing" yet.
-}

--------------------------------------------------------------------------------
-- Part 1: Binder finiteness status and mode contexts
--------------------------------------------------------------------------------

{- | Finiteness and R-Dep type-occurrence status of a local context binder in
fragment F. Binders with 'rdepAllowInTy' equal to 'True' have ground datatypes
in @U_F@ (or are coercion binders), so their closing-pair erasures join and
they may occur in types. Non-ground term binders ('VSFiniteOther',
'VSProgOther') may not occur in types (R-Dep).
-}
data VarStatus
    = VSFiniteGround
    | VSFiniteOther
    | VSProgGround
    | VSProgOther
    | VSCoer

-- | Decidable equality on 'VarStatus' (explicit for strict totality).
eqVarStatus :: VarStatus -> VarStatus -> Bool
eqVarStatus VSFiniteGround VSFiniteGround = True
eqVarStatus VSFiniteOther VSFiniteOther = True
eqVarStatus VSProgGround VSProgGround = True
eqVarStatus VSProgOther VSProgOther = True
eqVarStatus VSCoer VSCoer = True
eqVarStatus VSFiniteGround VSFiniteOther = False
eqVarStatus VSFiniteGround VSProgGround = False
eqVarStatus VSFiniteGround VSProgOther = False
eqVarStatus VSFiniteGround VSCoer = False
eqVarStatus VSFiniteOther VSFiniteGround = False
eqVarStatus VSFiniteOther VSProgGround = False
eqVarStatus VSFiniteOther VSProgOther = False
eqVarStatus VSFiniteOther VSCoer = False
eqVarStatus VSProgGround VSFiniteGround = False
eqVarStatus VSProgGround VSFiniteOther = False
eqVarStatus VSProgGround VSProgOther = False
eqVarStatus VSProgGround VSCoer = False
eqVarStatus VSProgOther VSFiniteGround = False
eqVarStatus VSProgOther VSFiniteOther = False
eqVarStatus VSProgOther VSProgGround = False
eqVarStatus VSProgOther VSCoer = False
eqVarStatus VSCoer VSFiniteGround = False
eqVarStatus VSCoer VSFiniteOther = False
eqVarStatus VSCoer VSProgGround = False
eqVarStatus VSCoer VSProgOther = False

-- | Whether a binder counts as finite at a @ModeL@ application position.
isFiniteStatus :: VarStatus -> Bool
isFiniteStatus VSFiniteGround = True
isFiniteStatus VSFiniteOther = True
isFiniteStatus VSProgGround = False
isFiniteStatus VSProgOther = False
isFiniteStatus VSCoer = False

-- | Whether R-Dep permits a binder to occur free in a type.
rdepAllowInTy :: VarStatus -> Bool
rdepAllowInTy VSFiniteGround = True
rdepAllowInTy VSFiniteOther = False
rdepAllowInTy VSProgGround = True
rdepAllowInTy VSProgOther = False
rdepAllowInTy VSCoer = True

-- | Map a 'ModeCtx' to its R-Dep type-occurrence mask.
rdepMask :: ModeCtx -> List Bool
rdepMask [] = []
rdepMask (st : rest) = rdepAllowInTy st : rdepMask rest

-- | Map a kernel lambda 'TermMode' at a ground domain to its 'VarStatus'.
modeOfGround :: TermMode -> VarStatus
modeOfGround ModeL = VSFiniteGround
modeOfGround ModeP = VSProgGround

-- | Map a kernel lambda 'TermMode' to its overlay 'VarStatus' (row (i)).
modeOfTermMode :: TermMode -> VarStatus
modeOfTermMode ModeL = VSFiniteGround
modeOfTermMode ModeP = VSProgOther

-- | Parallel finiteness and R-Dep context aligned with a kernel context @List Entry@.
type ModeCtx = List VarStatus

-- | Build the all-coercion 'ModeCtx' aligned with a coercion-only world.
coerModeCtx :: List Entry -> ModeCtx
coerModeCtx [] = []
coerModeCtx (_ : rest) = VSCoer : coerModeCtx rest

-- | Structural alignment between a fragment-F kernel context and its 'ModeCtx'.
type ModeCtxAligned :: List Entry -> ModeCtx -> Type
data ModeCtxAligned g mctx where
    MCANil :: ModeCtxAligned [] []
    MCATerm :: ModeCtxAligned g mctx -> ModeCtxAligned (ETerm a : g) (st : mctx)
    MCARet :: ModeCtxAligned g mctx -> ModeCtxAligned (ERet a : g) (st : mctx)
    MCACoer :: ModeCtxAligned g mctx -> ModeCtxAligned (ECoer l r : g) (VSCoer : mctx)

-- | Every semantic world aligns with 'coerModeCtx'.
worldModeCtx :: FunExtWorld sig w -> ModeCtxAligned w (coerModeCtx w)
worldModeCtx WEmpty = MCANil
worldModeCtx (WCons fw _ _) = MCACoer (worldModeCtx fw)

-- | Look up the finiteness status of de Bruijn variable @x@ in a 'ModeCtx'.
lookupVarStatus :: ModeCtx -> Nat -> VarStatus
lookupVarStatus [] _ = VSProgOther
lookupVarStatus (st : _) Zero = st
lookupVarStatus (_ : rest) (Succ x) = lookupVarStatus rest x

-- | Boolean conjunction (explicit for strict totality).
andBool :: Bool -> Bool -> Bool
andBool True b = b
andBool False _ = False

-- | Map finiteness to ground-binder 'VarStatus'.
letGroundStatusAux :: Bool -> VarStatus
letGroundStatusAux True = VSFiniteGround
letGroundStatusAux False = VSProgGround

-- | Map finiteness to non-ground-binder 'VarStatus'.
letOtherStatusAux :: Bool -> VarStatus
letOtherStatusAux True = VSFiniteOther
letOtherStatusAux False = VSProgOther

-- | Map scrutinee finiteness to @Nat@ constructor-field 'VarStatus'.
fieldBinderStatusAux :: Bool -> VarStatus
fieldBinderStatusAux True = VSFiniteGround
fieldBinderStatusAux False = VSProgGround

{- | Check whether every free term or retained variable of an expression in
fragment F is finite in the given 'ModeCtx' (R1 / LAD item 1).
Under Q1 decision (B), @ih@ in 'FTyFixNat' / 'FTyFixNatR' is bound as
non-finite ('VSProgGround' or 'VSProgOther'), so any use of @ih@ at an
L-position fails this check.
-}
exprVarsFinite :: ModeCtx -> Expr -> Bool
exprVarsFinite mctx (EVar x) = isFiniteStatus (lookupVarStatus mctx x)
exprVarsFinite _ (EMatch _) = True
exprVarsFinite _ EMultOne = True
exprVarsFinite _ EMultMany = True
exprVarsFinite mctx (EMultMul p q) = andBool (exprVarsFinite mctx p) (exprVarsFinite mctx q)
exprVarsFinite mctx (ELam tm _ _ body) = exprVarsFinite (modeOfTermMode tm : mctx) body
exprVarsFinite mctx (ELamR tm _ _ _ body) = exprVarsFinite (modeOfTermMode tm : mctx) body
exprVarsFinite mctx (EApp f a) = andBool (exprVarsFinite mctx f) (exprVarsFinite mctx a)
exprVarsFinite mctx (ECoLam _ _ body) = exprVarsFinite (VSCoer : mctx) body
exprVarsFinite mctx (ECoApp f _) = exprVarsFinite mctx f
exprVarsFinite mctx (ECast e _) = exprVarsFinite mctx e
exprVarsFinite mctx (ECastR e _) = exprVarsFinite mctx e
exprVarsFinite mctx (ECon _ _ _ _ _ _ es) = exprsVarsFinite mctx es
exprVarsFinite mctx (ECase _ s _ alts) = andBool (exprVarsFinite mctx s) (caseAltsFinite (fieldBinderStatusAux (exprVarsFinite mctx s)) mctx alts)
exprVarsFinite mctx (ECaseR _ _ s _ _ alts) = andBool (exprVarsFinite mctx s) (caseRAltsFinite (fieldBinderStatusAux (exprVarsFinite mctx s)) mctx alts)
exprVarsFinite mctx (ELet _ _ e body) = andBool (exprVarsFinite mctx e) (exprVarsFinite (letOtherStatusAux (exprVarsFinite mctx e) : mctx) body)
exprVarsFinite _ (EAbsurd _ _) = True
exprVarsFinite _ (EFix _ _) = False
exprVarsFinite _ (ELit _) = False
exprVarsFinite _ (ESolo _) = False
exprVarsFinite _ (ECaseSolo _ _) = False
exprVarsFinite _ (EIntAdd _ _ _) = False
exprVarsFinite _ (EPrimOp1 _ _ _) = False
exprVarsFinite _ (EPrimOp2 _ _ _ _) = False
exprVarsFinite _ (EUTuple _ _ _) = False
exprVarsFinite _ (ECaseUTuple _ _ _) = False
exprVarsFinite _ (EUSum _ _ _ _) = False
exprVarsFinite _ (ECaseUSum _ _ _) = False
exprVarsFinite _ (ECaseLit _ _ _ _ _) = False
exprVarsFinite _ (ECaseMatch _ _ _ _) = False
exprVarsFinite _ (ETLam _ _ _) = False
exprVarsFinite _ (ETApp _ _) = False
exprVarsFinite _ (ECoLamR _ _ _) = False
exprVarsFinite _ (ECoAppR _ _) = False
exprVarsFinite _ (ESubMult _ _) = False
exprVarsFinite _ (EPack _ _ _) = False
exprVarsFinite _ (EUnpack _ _ _ _ _) = False
exprVarsFinite _ (EUnpackPack _ _ _ _ _) = False
exprVarsFinite _ (EUnpackNested _ _ _ _) = False
exprVarsFinite _ (EUnpackCase _ _ _ _) = False
exprVarsFinite _ (EObservedField _ _ _) = False
exprVarsFinite _ (EPrivateField _ _ _) = False
exprVarsFinite _ (EObservedCase _ _ _ _ _) = False
exprVarsFinite _ (ETy _) = False
exprVarsFinite _ ESize0 = False
exprVarsFinite _ (ESizeUp _) = False
exprVarsFinite _ (ESizeMax _ _) = False
exprVarsFinite _ (ESizeFin _) = False
exprVarsFinite _ ESizeInfty = False
exprVarsFinite _ (ESizeOrdLam _ _) = False
exprVarsFinite _ (ESizeSubLam _ _ _) = False
exprVarsFinite _ (ESizeOrdApp _ _) = False
exprVarsFinite _ (ESizeSubApp _ _) = False
exprVarsFinite _ (EDelay _ _ _ _) = False
exprVarsFinite _ (EForce _ _ _) = False
exprVarsFinite _ (ECoerceSize _ _) = False
exprVarsFinite _ (ECloseCo _ _) = False

-- | List form of 'exprVarsFinite'.
exprsVarsFinite :: ModeCtx -> List Expr -> Bool
exprsVarsFinite _ [] = True
exprsVarsFinite mctx (e : es) = andBool (exprVarsFinite mctx e) (exprsVarsFinite mctx es)

-- | Check finiteness of non-retained case alternatives (applying row (iii) to a field lambda).
caseAltsFinite :: VarStatus -> ModeCtx -> List Expr -> Bool
caseAltsFinite _ _ [] = True
caseAltsFinite fieldSt mctx (ELam _ _ _ body : alts) =
    andBool (exprVarsFinite (fieldSt : mctx) body) (caseAltsFinite fieldSt mctx alts)
caseAltsFinite fieldSt mctx (ECoLam _ _ body : alts) =
    andBool (exprVarsFinite (VSCoer : mctx) body) (caseAltsFinite fieldSt mctx alts)
caseAltsFinite fieldSt mctx (alt : alts) =
    andBool (exprVarsFinite mctx alt) (caseAltsFinite fieldSt mctx alts)

-- | Check finiteness of retained case alternatives (applying row (iii) and binding the case equation as 'VSCoer').
caseRAltsFinite :: VarStatus -> ModeCtx -> List Expr -> Bool
caseRAltsFinite _ _ [] = True
caseRAltsFinite fieldSt mctx (ECoLam _ _ body : alts) =
    andBool (exprVarsFinite (VSCoer : mctx) body) (caseRAltsFinite fieldSt mctx alts)
caseRAltsFinite fieldSt mctx (ELamR _ _ _ _ (ECoLam _ _ body) : alts) =
    andBool (exprVarsFinite (VSCoer : fieldSt : mctx) body) (caseRAltsFinite fieldSt mctx alts)
caseRAltsFinite fieldSt mctx (alt : alts) =
    andBool (exprVarsFinite mctx alt) (caseRAltsFinite fieldSt mctx alts)

-- | Compute the binder status of a ground-typed @ELet@ from finiteness (row (ii)).
letGroundStatus :: ModeCtx -> Expr -> VarStatus
letGroundStatus mctx e = letGroundStatusAux (exprVarsFinite mctx e)

-- | Compute the binder status of a non-ground @ELet@ from finiteness (row (ii)).
letOtherStatus :: ModeCtx -> Expr -> VarStatus
letOtherStatus mctx e = letOtherStatusAux (exprVarsFinite mctx e)

-- | A non-ground @ELet@ binder is never allowed in R-Dep types.
rdepLetOther :: foreach (mctx :: ModeCtx) (e :: Expr) -> rdepAllowInTy (letOtherStatus mctx e) :~: False
rdepLetOther mctx e = go (exprVarsFinite mctx e)
  where
    go :: foreach (b :: Bool) -> rdepAllowInTy (letOtherStatusAux b) :~: False
    go True = Refl
    go False = Refl

-- | Compute the binder status of @ELet@ from the finiteness of its right-hand side (row (ii)).
letBinderStatus :: ModeCtx -> Expr -> VarStatus
letBinderStatus = letOtherStatus

-- | Compute the binder status of a @Nat@ constructor field from the scrutinee (row (iii)).
fieldBinderStatus :: ModeCtx -> Expr -> VarStatus
fieldBinderStatus mctx scrut = fieldBinderStatusAux (exprVarsFinite mctx scrut)

-- | LAD item 1 witness: a @ModeL@ application requires a finite argument.
type AppFiniteOk :: TermMode -> ModeCtx -> Expr -> Type
data AppFiniteOk tm mctx e where
    AppFiniteP :: AppFiniteOk ModeP mctx e
    AppFiniteL :: exprVarsFinite mctx e :~: True -> AppFiniteOk ModeL mctx e

{- | R-Dep mask witness: every binder whose mask bit is 'False' (a non-ground
term binder) does not occur free in the erased term @u@ at offset @c@.
-}
type MaskFree :: Nat -> List Bool -> U -> Type
data MaskFree c bs u where
    MFNil :: MaskFree c [] u
    MFTrue :: MaskFree (Succ c) bs u -> MaskFree c (True : bs) u
    MFFalse :: NoVarU c u -> MaskFree (Succ c) bs u -> MaskFree c (False : bs) u

{- | Classification of a lambda or recursion binder combining R7 (every
@ModeL@ domain is ground in @U_F@) and R-Dep (tracking whether the bound
variable is ground in @U_F@ and hence permitted in types).
-}
type TermBinderKind :: Sig -> TermMode -> Ty -> VarStatus -> Type
data TermBinderKind sig tm a st where
    TBKLogGround :: GroundDecl sig dom d -> TermBinderKind sig ModeL (TCon d) VSFiniteGround
    TBKProgGround :: GroundDecl sig dom d -> TermBinderKind sig ModeP (TCon d) VSProgGround
    TBKProgOther :: TermBinderKind sig ModeP a VSProgOther

{- | Classification of an @ELet@ or beta-redex binder combining row (ii)/(iv)
finiteness with R-Dep ground tracking.
-}
type LetBinderKind :: Sig -> ModeCtx -> Expr -> Ty -> VarStatus -> Type
data LetBinderKind sig mctx e a st where
    LBKGround :: GroundDecl sig dom d -> LetBinderKind sig mctx e (TCon d) (letGroundStatus mctx e)
    LBKOther :: LetBinderKind sig mctx e a (letOtherStatus mctx e)

--------------------------------------------------------------------------------
-- Part 2: Fragment-F restrictions (R2, R6, R7, G1-R, R-Dep)
--------------------------------------------------------------------------------

-- | G1-R restriction: every coercion equation endpoint kind in F is @KType@ or a closed 'IdxKindF'.
type FCoKind :: Sig -> Kind -> Type
data FCoKind sig k where
    FCKType :: FCoKind sig KType
    FCKIdx :: IdxKindF sig k -> FCoKind sig k

-- | Every G1-R coercion endpoint kind is a 'ClosedKind'.
fCoKindClosed :: FCoKind sig k -> ClosedKind k
fCoKindClosed FCKType = CKType
fCoKindClosed (FCKIdx ik) = idxKindFToClosed ik

-- | R7 restriction: every @ModeL@ arrow or lambda domain must be a ground datatype in @U_F@.
type ModeLRestriction :: Sig -> TermMode -> Ty -> Type
data ModeLRestriction sig tm a where
    MLRProg :: ModeLRestriction sig ModeP a
    MLRLog :: GroundDecl sig dom d -> ModeLRestriction sig ModeL (TCon d)

-- | Promoted constructor argument list in fragment F (@Bool@ and @Nat@ only).
type FProArgs :: Sig -> List Entry -> ModeCtx -> List Ty -> Type
data FProArgs sig g mctx fs where
    FProNil :: FProArgs sig g mctx []
    FProNat ::
        GroundDecl sig NatDatatype d ->
        FHasKind sig g mctx n (KVal (TCon d)) ->
        FProArgs sig g mctx [n]

-- | Argument coercions and typed endpoints of a fragment-F 'CoCall' (LAD item 8).
type FCallArgs :: Sig -> List Entry -> ModeCtx -> Ty -> List Co -> List Ty -> List Ty -> Ty -> Type
data FCallArgs sig g mctx fTy kos ts1 ts2 resTy where
    FCANil ::
        IdxKindF sig (KVal resTy) ->
        FCallArgs sig g mctx resTy [] [] [] resTy
    FCAConsArr ::
        forall sig g mctx tm mf mp d b kos ts1 ts2 resTy dom co t1 t2.
        GroundDecl sig dom d ->
        FCoHas sig g mctx co t1 t2 ->
        FHasType sig g mctx (unreflect t1) (TCon d) ->
        FHasType sig g mctx (unreflect t2) (TCon d) ->
        reflect (unreflect t1) :~: t1 ->
        reflect (unreflect t2) :~: t2 ->
        FCallArgs sig g mctx b kos ts1 ts2 resTy ->
        FCallArgs sig g mctx (TArr tm mf mp TypeHeadLifted TypeHeadLifted (TCon d) b) (co : kos) (t1 : ts1) (t2 : ts2) resTy

-- | Telescope kindings for trailing lambdas of 'FTyFixNat' and 'FTyFixNatR'.
type FTelKinds :: Sig -> List Entry -> ModeCtx -> List LamB -> ModeCtx -> ModeCtx -> Type
data FTelKinds sig g mctx cbs mctxAcc mctxOut where
    FTelNil :: FTelKinds sig g mctx [] mctxAcc mctxAcc
    FTelCons ::
        TermBinderKind sig tm a st ->
        FHasKind sig g mctx mp (KVal TMultiplicity) ->
        FHasKind sig g mctx a KType ->
        isSizeTy a :~: False ->
        FTelKinds sig g mctx bs (st : mctxAcc) mctxOut ->
        FTelKinds sig g mctx (MkLamB tm mp a : bs) mctxAcc mctxOut

-- | Representational arguments on an equality spine @tConApp d [kArg, l, r]@ (all nominal).
type FRoleArgsEq :: Sig -> List Entry -> ModeCtx -> List RArg -> List Role -> List Ty -> List Ty -> Type
data FRoleArgsEq sig g mctx rargs rs ts1 ts2 where
    FRoleArgsEq ::
        FCoHas sig g mctx cK k1 k2 ->
        FCoHas sig g mctx cL l1 l2 ->
        FCoHas sig g mctx cR r1 r2 ->
        FRoleArgsEq sig g mctx [RANom cK, RANom cL, RANom cR] [RNom, RNom, RNom] [k1, l1, r1] [k2, l2, r2]

-- | Spine application helper for 'FCallArgs' (extracts 'CoArgs').
fCallArgsToCoArgs :: FCallArgs sig g mctx fTy kos ts1 ts2 resTy -> CoArgs sig g kos ts1 ts2
fCallArgsToCoArgs (FCANil _) = CoArgsNil
fCallArgsToCoArgs (FCAConsArr _ fc _ _ _ _ rest) = CoArgsCons (fCoHasToCoHas fc) (fCallArgsToCoArgs rest)

-- | Spine witness connecting 'FAppSpine' to curried application.
type FAppSpine :: Sig -> List Entry -> ModeCtx -> Ty -> List Expr -> Ty -> Type
data FAppSpine sig g mctx fTy es resTy where
    FASNil :: FAppSpine sig g mctx resTy [] resTy
    FASCons ::
        FHasType sig g mctx e a ->
        AppFiniteOk tm mctx e ->
        FAppSpine sig g mctx b es resTy ->
        FAppSpine sig g mctx (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b) (e : es) resTy

--------------------------------------------------------------------------------
-- Part 3: Mutually inductive fragment-F overlay judgments
--------------------------------------------------------------------------------

-- | Left endpoint of the nominal equality slot under a given 'EqOrientation'.
eqLeft :: EqOrientation -> Ty -> Ty -> Ty
eqLeft EqOrientAB l _ = l
eqLeft EqOrientBA _ r = r

-- | Right endpoint of the nominal equality slot under a given 'EqOrientation'.
eqRight :: EqOrientation -> Ty -> Ty -> Ty
eqRight EqOrientAB _ r = r
eqRight EqOrientBA l _ = l

-- | Case alternative type for nominal equality @(:~:)@ under a given 'EqOrientation'.
eqAltTy :: Ty -> EqOrientation -> Ty -> Ty -> Ty -> Ty
eqAltTy k0 orient l rEq r =
    TCoArr
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0)
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) k0)
        (eqLeft orient l rEq)
        (eqRight orient l rEq)
        (shiftTy Zero r)

-- | Lowering a shifted type at index 0 returns the original type.
lowerShiftTy :: foreach (r :: Ty) -> lowerTy (shiftTy Zero r) :~: r
lowerShiftTy r =
    substShiftTy
        Zero
        ( Repl
            TMatchability
            (RANom (CoRefl TMatchability))
            (ETy TMatchability)
        )
        r

-- | 'mkRetFun' over a shifted codomain reduces to a non-dependent arrow 'TArr'.
mkRetFunShift ::
    forall (tm :: TermMode) (mp :: Ty) (a :: Ty).
    foreach (r :: Ty) ->
    mkRetFun tm Required mp a (shiftTy Zero r) :~: TArr tm (TTm (EMatch Unmatchable)) mp TypeHeadLifted TypeHeadLifted a r
mkRetFunShift r = case freshDecisionTy Zero (shiftTy Zero r) of
    ProvenFresh _ -> case lowerShiftTy r of
        Refl -> Refl
    Mentioned refute -> absurd (refute (freshShiftedTy Zero r))

-- | 'mkRetFun' for the @Succ@ arm of a retained @Nat@ case reduces to 'TPi'.
mkRetFunNatRSucc ::
    forall (mp :: Ty) (d :: Nat) (r :: Ty).
    foreach (idx :: Ty) ->
    mkRetFun ModeP Required mp (TCon d) (TCoArr (KVal (TCon d)) (KVal (TCon d)) (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) (shiftTy Zero (shiftTy Zero r)))
        :~: TPi ModeP Required mp (TCon d) (TCoArr (KVal (TCon d)) (KVal (TCon d)) (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) (shiftTy Zero (shiftTy Zero r)))
mkRetFunNatRSucc idx = case freshDecisionTy Zero (shiftTy Zero idx) of
    ProvenFresh _ -> Refl
    Mentioned refute -> absurd (refute (freshShiftedTy Zero idx))

{- | Alternative typing for the @Succ@ branch of a non-retained @Nat@ case,
allowing either a general arrow term or a lambda whose predecessor binder
inherits 'fieldBinderStatus' from the scrutinee (row (iii)).
-}
type FNatSuccAlt :: Sig -> List Entry -> ModeCtx -> Expr -> Ty -> Nat -> Ty -> Expr -> Type
data FNatSuccAlt sig g mctx s altPi d r altS where
    FNatSuccAltGen ::
        FHasType sig g mctx altS (TArr ModeP (TTm (EMatch Unmatchable)) altPi TypeHeadLifted TypeHeadLifted (TCon d) r) ->
        FNatSuccAlt sig g mctx s altPi d r altS
    FNatSuccAltLam ::
        FHasKind sig g mctx altPi (KVal TMultiplicity) ->
        FHasType sig (ETerm (TCon d) : g) (fieldBinderStatus mctx s : mctx) body r' ->
        FreshTy Zero r' ->
        lowerTy r' :~: r ->
        FNatSuccAlt sig g mctx s altPi d r (ELam ModeP altPi (TCon d) body)

{- | Alternative typing for the @Succ@ branch of a retained @Nat@ case,
allowing either a general retained-function term or a @ELamR@/@ECoLam@
pair whose predecessor binder inherits 'fieldBinderStatus' from the
scrutinee (row (iii)).
-}
type FNatRSuccAlt :: Sig -> List Entry -> ModeCtx -> Expr -> Ty -> Ty -> Nat -> Ty -> Expr -> Type
data FNatRSuccAlt sig g mctx s altPi idx d r altS where
    FNatRSuccAltGen ::
        FHasType
            sig
            g
            mctx
            altS
            (TPi ModeP Required altPi (TCon d) (TCoArr (KVal (TCon d)) (KVal (TCon d)) (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) (shiftTy Zero (shiftTy Zero r)))) ->
        FNatRSuccAlt sig g mctx s altPi idx d r altS
    FNatRSuccAltLam ::
        FHasKind sig g mctx altPi (KVal TMultiplicity) ->
        FHasKind sig (ERet (TCon d) : g) (fieldBinderStatus mctx s : mctx) (shiftTy Zero idx) (KVal (TCon d)) ->
        HasKind sig (ERet (TCon d) : g) (TPro d (Succ Zero) [] [TVar Zero]) (KVal (TCon d)) ->
        HasKind sig (ECoer (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : g) (shiftTy Zero (shiftTy Zero r)) KType ->
        FHasType
            sig
            (ECoer (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : g)
            (VSCoer : fieldBinderStatus mctx s : mctx)
            body
            (shiftTy Zero (shiftTy Zero r)) ->
        FNatRSuccAlt
            sig
            g
            mctx
            s
            altPi
            idx
            d
            r
            (ELamR ModeP Required altPi (TCon d) (ECoLam (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) body))

-- | Fragment-F kinding derivation (enforces R2, R6, R7, G1-R, R-Dep).
type FHasKind :: Sig -> List Entry -> ModeCtx -> Ty -> Kind -> Type
data FHasKind sig g mctx t k where
    FKMatchability :: FHasKind sig g mctx TMatchability KType
    FKMatch :: foreach (m :: MatchFlag) -> FHasKind sig g mctx (TTm (EMatch m)) (KVal TMatchability)
    FKMultiplicity :: FHasKind sig g mctx TMultiplicity KType
    FKMultOne :: FHasKind sig g mctx TMultOne (KVal TMultiplicity)
    FKMultMany :: FHasKind sig g mctx TMultMany (KVal TMultiplicity)
    FKMultMul ::
        FHasKind sig g mctx p (KVal TMultiplicity) ->
        FHasKind sig g mctx q (KVal TMultiplicity) ->
        FHasKind sig g mctx (TMultMul p q) (KVal TMultiplicity)
    FKGroundCon ::
        GroundDecl sig dom d ->
        HasKind sig g (TCon d) KType ->
        FHasKind sig g mctx (TCon d) KType
    FKEq ::
        NominalEqDecl sig d ->
        IdxKindF sig (KVal k0) ->
        FHasKind sig g mctx k0 KType ->
        FHasKind sig g mctx l (KVal k0) ->
        FHasKind sig g mctx r (KVal k0) ->
        HasKind sig g (tConApp d [k0, l, r]) KType ->
        FHasKind sig g mctx (tConApp d [k0, l, r]) KType
    FKArr ::
        ModeLRestriction sig tm a ->
        FHasKind sig g mctx mf (KVal TMatchability) ->
        FHasKind sig g mctx mp (KVal TMultiplicity) ->
        FHasKind sig g mctx a KType ->
        FHasKind sig g mctx b KType ->
        isSizeTy a :~: False ->
        isSizeTy b :~: False ->
        FHasKind sig g mctx (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b) KType
    FKPi ::
        forall sig g mctx tm vis mp d b dom.
        mkRetFun tm vis mp (TCon d) b :~: TPi tm vis mp (TCon d) b ->
        GroundDecl sig dom d ->
        HasKind sig g (TCon d) KType ->
        FHasKind sig g mctx mp (KVal TMultiplicity) ->
        FHasKind sig (ERet (TCon d) : g) (modeOfGround tm : mctx) b KType ->
        FHasKind sig g mctx (TPi tm vis mp (TCon d) b) KType
    FKCoArr ::
        FCoKind sig k1 ->
        FCoKind sig k2 ->
        FHasKind sig g mctx l k1 ->
        FHasKind sig g mctx r k2 ->
        FHasKind sig (ECoer l r : g) (VSCoer : mctx) b KType ->
        NoVarU Zero (eraseTy b) ->
        FHasKind sig g mctx (TCoArr k1 k2 l r b) KType
    FKVarO ::
        LookupEntry g x (ETerm a) ->
        IdxKindF sig (KVal a) ->
        MaskFree Zero (rdepMask mctx) (UVar x) ->
        FHasKind sig g mctx (TVar x) (KVal a)
    FKVarR ::
        LookupEntry g x (ERet a) ->
        IdxKindF sig (KVal a) ->
        MaskFree Zero (rdepMask mctx) (UVar x) ->
        FHasKind sig g mctx (TVar x) (KVal a)
    FKPro ::
        GroundDecl sig dom d ->
        HasKind sig g (TPro d i [] fs) (KVal (TCon d)) ->
        FProArgs sig g mctx fs ->
        FHasKind sig g mctx (TPro d i [] fs) (KVal (TCon d))
    FKTm ::
        IdxKindF sig (KVal a) ->
        FHasType sig g mctx e a ->
        reflect e :~: TTm e ->
        HasKind sig g (TTm e) (KVal a) ->
        MaskFree Zero (rdepMask mctx) (eraseE e) ->
        FHasKind sig g mctx (TTm e) (KVal a)

-- | Fragment-F typing derivation (covers all F terms, A1, A2, ELet, and Peano recursors under Q1 = (B)).
type FHasType :: Sig -> List Entry -> ModeCtx -> Expr -> Ty -> Type
data FHasType sig g mctx e a where
    FTyVar ::
        LookupEntry g x (ETerm a) ->
        FHasType sig g mctx (EVar x) a
    FTyVarR ::
        LookupEntry g x (ERet a) ->
        FHasType sig g mctx (EVar x) a
    FTyLam ::
        TermBinderKind sig tm a st ->
        FHasKind sig g mctx mp (KVal TMultiplicity) ->
        FHasKind sig g mctx a KType ->
        isSizeTy a :~: False ->
        FHasKind sig g mctx (lowerTy r) KType ->
        isSizeTy (lowerTy r) :~: False ->
        FHasType sig (ETerm a : g) (st : mctx) body r ->
        FreshTy Zero r ->
        FHasType sig g mctx (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp TypeHeadLifted TypeHeadLifted a (lowerTy r))
    FTyLamR ::
        forall sig g mctx tm vis mp d body b dom.
        mkRetFun tm vis mp (TCon d) b :~: TPi tm vis mp (TCon d) b ->
        GroundDecl sig dom d ->
        FHasKind sig g mctx mp (KVal TMultiplicity) ->
        HasKind sig g (TCon d) KType ->
        FHasKind sig (ERet (TCon d) : g) (modeOfGround tm : mctx) b KType ->
        FHasType sig (ERet (TCon d) : g) (modeOfGround tm : mctx) body b ->
        FHasType sig g mctx (ELamR tm vis mp (TCon d) body) (TPi tm vis mp (TCon d) b)
    FTyApp ::
        FHasType sig g mctx f (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b) ->
        FHasType sig g mctx e a ->
        AppFiniteOk tm mctx e ->
        FHasType sig g mctx (EApp f e) b
    FTyAppBeta ::
        ModeLRestriction sig tm a ->
        LetBinderKind sig mctx e a st ->
        FHasKind sig g mctx mp (KVal TMultiplicity) ->
        FHasKind sig g mctx a KType ->
        isSizeTy a :~: False ->
        FHasType sig g mctx e a ->
        AppFiniteOk tm mctx e ->
        FHasType sig (ETerm a : g) (st : mctx) body r ->
        FreshTy Zero r ->
        FHasKind sig g mctx (lowerTy r) KType ->
        FHasType sig g mctx (EApp (ELam tm mp a body) e) (lowerTy r)
    FTyAppR ::
        forall sig g mctx tm vis mp d b f e dom.
        GroundDecl sig dom d ->
        FHasType sig g mctx f (TPi tm vis mp (TCon d) b) ->
        FHasType sig g mctx e (TCon d) ->
        AppFiniteOk tm mctx e ->
        FHasKind sig (ERet (TCon d) : g) (modeOfGround tm : mctx) b KType ->
        FHasType sig g mctx (EApp f e) (instTm b e)
    FTyCoLam ::
        FCoKind sig k1 ->
        FCoKind sig k2 ->
        FHasKind sig g mctx l k1 ->
        FHasKind sig g mctx r k2 ->
        FHasKind sig (ECoer l r : g) (VSCoer : mctx) b KType ->
        NoVarU Zero (eraseTy b) ->
        FHasType sig (ECoer l r : g) (VSCoer : mctx) body b ->
        FHasType sig g mctx (ECoLam l r body) (TCoArr k1 k2 l r b)
    FTyCoApp ::
        FHasType sig g mctx f (TCoArr k1 k2 l r b) ->
        FCoHas sig g mctx co l r ->
        FHasKind sig (ECoer l r : g) (VSCoer : mctx) b KType ->
        NoVarU Zero (eraseTy b) ->
        FHasType sig g mctx (ECoApp f co) (instCo b co)
    FTyConBoolFalse ::
        Lookup sig d (MkDecl [] [MkCon [], MkCon []]) ->
        FHasType sig g mctx (ECon d Zero [] [] [] [] []) (TCon d)
    FTyConBoolTrue ::
        Lookup sig d (MkDecl [] [MkCon [], MkCon []]) ->
        FHasType sig g mctx (ECon d (Succ Zero) [] [] [] [] []) (TCon d)
    FTyConNatZero ::
        Lookup sig d (NatDecl m d) ->
        FHasType sig g mctx (ECon d Zero [] [] [] [] []) (TCon d)
    FTyConNatSucc ::
        Lookup sig d (NatDecl m d) ->
        FHasType sig g mctx n (TCon d) ->
        FHasType sig g mctx (ECon d (Succ Zero) [] [TagTm] [] [] [n]) (TCon d)
    FTyConRefl ::
        forall sig g mctx d k0 l r co.
        foreach (orient :: EqOrientation) ->
        Lookup sig d (MkDecl [KType, KVal (TVar Zero), KVal (TVar (Succ Zero))] [MkCon [eqSlotFor orient]]) ->
        IdxKindF sig (KVal k0) ->
        FHasKind sig g mctx k0 KType ->
        FHasKind sig g mctx l (KVal k0) ->
        FHasKind sig g mctx r (KVal k0) ->
        FCoHas sig g mctx co (eqLeft orient l r) (eqRight orient l r) ->
        FHasType sig g mctx (ECon d Zero [k0, l, r] [TagCo] [] [RANom co] []) (tConApp d [k0, l, r])
    FTyCaseBool ::
        Lookup sig d (MkDecl [] [MkCon [], MkCon []]) ->
        HasKind sig g q (KVal TMultiplicity) ->
        FHasType sig g mctx s (TCon d) ->
        FHasKind sig g mctx r KType ->
        isSizeTy r :~: False ->
        FHasType sig g mctx altF r ->
        FHasType sig g mctx altT r ->
        FHasType sig g mctx (ECase q s r [altF, altT]) r
    FTyCaseNat ::
        Is r ->
        Lookup sig d (NatDecl m d) ->
        HasKind sig g q (KVal TMultiplicity) ->
        FHasType sig g mctx s (TCon d) ->
        FHasKind sig g mctx r KType ->
        isSizeTy r :~: False ->
        MultProd q (substParamsD Zero [] m) altPi ->
        FHasType sig g mctx altZ r ->
        FNatSuccAlt sig g mctx s altPi d r altS ->
        FHasType sig g mctx (ECase q s r [altZ, altS]) r
    FTyCaseEmpty ::
        Lookup sig d (MkDecl [] []) ->
        HasKind sig g q (KVal TMultiplicity) ->
        FHasType sig g mctx s (TCon d) ->
        FHasKind sig g mctx r KType ->
        isSizeTy r :~: False ->
        FHasType sig g mctx (ECase q s r []) r
    FTyCaseEq ::
        forall sig g mctx r d k0 q l rEq s alt orient.
        Is orient ->
        Lookup sig d (MkDecl [KType, KVal (TVar Zero), KVal (TVar (Succ Zero))] [MkCon [eqSlotFor orient]]) ->
        IdxKindF sig (KVal k0) ->
        HasKind sig g q (KVal TMultiplicity) ->
        FHasKind sig g mctx k0 KType ->
        FHasKind sig g mctx l (KVal k0) ->
        FHasKind sig g mctx rEq (KVal k0) ->
        FHasType sig g mctx s (tConApp d [k0, l, rEq]) ->
        FHasKind sig g mctx r KType ->
        isSizeTy r :~: False ->
        FHasType sig g mctx alt (eqAltTy k0 orient l rEq r) ->
        FHasType sig g mctx (ECase q s r [alt]) r
    FTyCaseRBool ::
        Lookup sig d (MkDecl [] [MkCon [], MkCon []]) ->
        HasKind sig g q (KVal TMultiplicity) ->
        FHasType sig g mctx s (TCon d) ->
        FHasKind sig g mctx idx (KVal (TCon d)) ->
        FCoHas sig g mctx co idx (reflect s) ->
        FHasKind sig g mctx r KType ->
        isSizeTy r :~: False ->
        FHasType sig g mctx altF (TCoArr (KVal (TCon d)) (KVal (TCon d)) idx (TPro d Zero [] []) (shiftTy Zero r)) ->
        FHasType sig g mctx altT (TCoArr (KVal (TCon d)) (KVal (TCon d)) idx (TPro d (Succ Zero) [] []) (shiftTy Zero r)) ->
        FHasType sig g mctx (ECaseR q idx s co r [altF, altT]) r
    FTyCaseRNat ::
        Is idx ->
        Lookup sig d (NatDecl m d) ->
        HasKind sig g q (KVal TMultiplicity) ->
        FHasType sig g mctx s (TCon d) ->
        FHasKind sig g mctx idx (KVal (TCon d)) ->
        FCoHas sig g mctx co idx (reflect s) ->
        FHasKind sig g mctx r KType ->
        isSizeTy r :~: False ->
        MultProd q (substParamsD Zero [] m) altPi ->
        FHasType sig g mctx altZ (TCoArr (KVal (TCon d)) (KVal (TCon d)) idx (TPro d Zero [] []) (shiftTy Zero r)) ->
        FNatRSuccAlt sig g mctx s altPi idx d r altS ->
        FHasType sig g mctx (ECaseR q idx s co r [altZ, altS]) r
    FTyAbsurd ::
        FCoHas sig g mctx co t1 t2 ->
        Apart t1 t2 ->
        FHasKind sig g mctx r KType ->
        isSizeTy r :~: False ->
        FHasType sig g mctx (EAbsurd r co) r
    FTyCast ::
        FHasType sig g mctx e t1 ->
        FCoHas sig g mctx co t1 t2 ->
        FHasKind sig g mctx t2 KType ->
        isSizeTy t2 :~: False ->
        FHasType sig g mctx (ECast e co) t2
    FTyCastR ::
        FHasType sig g mctx e t1 ->
        FRCoHas sig g mctx rco t1 t2 ->
        FHasKind sig g mctx t2 KType ->
        isSizeTy t2 :~: False ->
        FHasType sig g mctx (ECastR e rco) t2
    FTyLet ::
        LetBinderKind sig mctx e a st ->
        HasKind sig g mp (KVal TMultiplicity) ->
        FHasKind sig g mctx a KType ->
        isSizeTy a :~: False ->
        FHasType sig g mctx e a ->
        FHasType sig (ETerm a : g) (st : mctx) body r ->
        FreshTy Zero r ->
        LetIndexOk mp body ->
        FHasType sig g mctx (ELet mp a e body) (lowerTy r)
    {- | Peano recursor fixed point ('natFixN') under Q1 decision (B):
    @ih@ is always bound as non-finite ('ModeP' in 'TermBinderKind'), while
    @pred@ gets 'modeOfGround tm' by row (iii) from the scrutinee @x@.
    -}
    FTyFixNat ::
        forall sig g mctx d m a tm mp cbs mctxTel stIh rB q r z tm2 mp2 a2 s mfA mpA.
        Is d ->
        Is m ->
        Is a ->
        Is tm ->
        Is mp ->
        Is cbs ->
        Is rB ->
        Is q ->
        Is r ->
        Is z ->
        Is tm2 ->
        Is mp2 ->
        Is a2 ->
        Is s ->
        Is mfA ->
        Is mpA ->
        Lookup sig d (NatDecl m d) ->
        HasType sig g (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tm mfA mpA TypeHeadLifted TypeHeadLifted (TCon d) (arrsTy cbs rB)) ->
        FTelKinds sig g mctx cbs (modeOfGround tm : mctx) mctxTel ->
        TermBinderKind sig ModeP (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) stIh ->
        FHasKind sig g mctx rB KType ->
        isSizeTy rB :~: False ->
        FHasKind sig g mctx (TArr tm mfA mpA TypeHeadLifted TypeHeadLifted (TCon d) (arrsTy cbs rB)) KType ->
        FHasType sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) mctxTel z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
        FHasType
            sig
            (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
            (stIh : modeOfGround tm : mctxTel)
            s
            (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
        FHasType sig g mctx (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tm mfA mpA TypeHeadLifted TypeHeadLifted (TCon d) (arrsTy cbs rB))
    {- | Retained Peano recursor fixed point ('natFixR') under Q1 decision (B):
    @ih@ is always bound as non-finite ('ModeP' in 'TermBinderKind'), @co@ as
    'VSCoer', and @pred@ as 'modeOfGround tm' by row (iii).
    -}
    FTyFixNatR ::
        forall sig g mctx d m a tm vis mp cbs mctxTel stIh rB q i co r z tm2 vis2 mp2 a2 s mpA.
        Is d ->
        Is m ->
        Is a ->
        Is tm ->
        Is vis ->
        Is mp ->
        Is cbs ->
        Is rB ->
        Is q ->
        Is i ->
        Is co ->
        Is r ->
        Is z ->
        Is tm2 ->
        Is vis2 ->
        Is mp2 ->
        Is a2 ->
        Is s ->
        Is mpA ->
        Lookup sig d (NatDecl m d) ->
        HasType sig g (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tm vis mpA (TCon d) (arrsTy cbs rB)) ->
        FTelKinds sig (ERet (TCon d) : g) (modeOfGround tm : mctx) cbs (modeOfGround tm : mctx) mctxTel ->
        TermBinderKind sig ModeP (RetIhTy (lamsLen Zero cbs) (arrsTy cbs rB)) stIh ->
        FHasKind sig (ERet (TCon d) : g) (modeOfGround tm : mctx) rB KType ->
        isSizeTy rB :~: False ->
        FHasKind sig g mctx (TPi tm vis mpA (TCon d) (arrsTy cbs rB)) KType ->
        FHasKind sig (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) mctxTel i (KVal (TCon d)) ->
        FCoHas sig (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) mctxTel co i (TVar (lamsLen Zero cbs)) ->
        FHasType sig (RetZeroCtx d cbs i g) (VSCoer : mctxTel) z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
        FHasType
            sig
            (RetSuccCtx d cbs i rB g)
            (stIh : VSCoer : modeOfGround tm : mctxTel)
            s
            (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
        FHasType sig g mctx (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tm vis mpA (TCon d) (arrsTy cbs rB))

-- | Push the binder finiteness statuses of a lambda telescope onto a 'ModeCtx'.
telModeCtx :: List LamB -> ModeCtx -> ModeCtx
telModeCtx [] mctx = mctx
telModeCtx (MkLamB tm _ _ : bs) mctx = telModeCtx bs (modeOfTermMode tm : mctx)

-- | Fragment-F nominal coercion derivation (plus Stage B 'CFunExt' hook slot).
type FCoHas :: Sig -> List Entry -> ModeCtx -> Co -> Ty -> Ty -> Type
data FCoHas sig g mctx co t1 t2 where
    FCRefl ::
        HasKind sig g t k ->
        FCoHas sig g mctx (CoRefl t) t t
    FCSym ::
        FCoHas sig g mctx co t1 t2 ->
        FCoHas sig g mctx (CoSym co) t2 t1
    FCTrans ::
        FCoHas sig g mctx c1 t1 t2 ->
        FCoHas sig g mctx c2 t2 t3 ->
        FCoHas sig g mctx (CoTrans c1 c2) t1 t3
    FCVar ::
        LookupEntry g x (ECoer t1 t2) ->
        FCoHas sig g mctx (CoVar x) t1 t2
    FCConEq ::
        NominalEqDecl sig d ->
        FCoHas sig g mctx cK k1 k2 ->
        FCoHas sig g mctx cL l1 l2 ->
        FCoHas sig g mctx cR r1 r2 ->
        HasKind sig g (tConApp d [k1, l1, r1]) KType ->
        HasKind sig g (tConApp d [k2, l2, r2]) KType ->
        FCoHas sig g mctx (CoCon d [cK, cL, cR]) (tConApp d [k1, l1, r1]) (tConApp d [k2, l2, r2])
    FCPro ::
        GroundDecl sig dom d ->
        FProCoArgs sig g mctx kos fs1 fs2 ->
        HasKind sig g (TPro d i [] fs1) (KVal (TCon d)) ->
        HasKind sig g (TPro d i [] fs2) (KVal (TCon d)) ->
        FCoHas sig g mctx (CoPro d i [] kos) (TPro d i [] fs1) (TPro d i [] fs2)
    FCStep ::
        IdxKindF sig (KVal a) ->
        Step sig (relCtx g) e e' ->
        HasTypeM Irrel sig (relCtx g) e' a ->
        HasTypeM Irrel sig (relCtx g) e a ->
        FCoHas sig g mctx (CoStep e e') (TTm e) (reflect e')
    FCCall ::
        FHasType sig g mctx f fTy ->
        FCallArgs sig g mctx fTy kos ts1 ts2 resTy ->
        HasTypeM Irrel sig (relCtx g) (applyArgs f (unreflects ts1)) resTy ->
        HasTypeM Irrel sig (relCtx g) (applyArgs f (unreflects ts2)) resTy ->
        FCoHas sig g mctx (CoCall f kos) (reflect (applyArgs f (unreflects ts1))) (reflect (applyArgs f (unreflects ts2)))
    FCCoArr ::
        FCoKind sig k1 ->
        FCoKind sig k1' ->
        FCoKind sig k2 ->
        FCoKind sig k2' ->
        FHasKind sig g mctx t1 k1 ->
        FHasKind sig g mctx s1 k1' ->
        FHasKind sig g mctx t2 k2 ->
        FHasKind sig g mctx s2 k2' ->
        FHasKind sig (ECoer t1 s1 : g) (VSCoer : mctx) b1 KType ->
        FHasKind sig (ECoer t1 s1 : g) (VSCoer : mctx) b2 KType ->
        NoVarU Zero (eraseTy b1) ->
        NoVarU Zero (eraseTy b2) ->
        FCoHas sig g mctx e1 t1 t2 ->
        FCoHas sig g mctx e2 s1 s2 ->
        FCoHas sig (ECoer t1 s1 : g) (VSCoer : mctx) b b1 b2 ->
        DevoidCo (True : []) b ->
        FCoHas
            sig
            g
            mctx
            (CoCoArr e1 e2 b)
            (TCoArr k1 k1' t1 s1 b1)
            (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))))
    FCNthCon ::
        FCoHas sig g mctx co u1 u2 ->
        tConSpine u1 :~: IsConSpine d1 ts1 ->
        tConSpine u2 :~: IsConSpine d2 ts2 ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        FCoHas sig g mctx (CoNth k co) t1 t2
    FCFieldREq ::
        NominalEqDecl sig d ->
        FRCoHas sig g mctx rco (tConApp d [k1, l1, r1]) (tConApp d [k2, l2, r2]) ->
        CoHas sig g (CoFieldR Zero k xs kos es rco) t1 t2 ->
        Lookup [k1, l1, r1] paramIdx t1 ->
        Lookup [k2, l2, r2] paramIdx t2 ->
        FCoHas sig g mctx (CoFieldR Zero k xs kos es rco) t1 t2
    FCCoArrL ::
        FRCoHas sig g mctx rco (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
        FCoHas sig g mctx (CoCoArrL rco) t1 u1
    FCCoArrR ::
        FRCoHas sig g mctx rco (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
        FCoHas sig g mctx (CoCoArrR rco) t2 u2

{- | Stage B plug-in premise bundle for @CFunExt@ (extensionality at @D1 ->L D2@).
Once Stage B adds @CoFunExt@ / @CFunExt@ to "DHCore.Dep.Syntax" and
"DHCore.Dep.Typing", adding one constructor to 'FCoHas' wrapping this bundle
wires @funExtSemStep@ in "DHCore.Dep.FunExt.Fundamental" directly into @T-sem@.
-}
type FCoFunExtPremise :: Sig -> List Entry -> ModeCtx -> Ty -> Ty -> Type
data FCoFunExtPremise sig g mctx f gTm where
    MkFCoFunExtPremise ::
        forall sig g mctx f gTm dom1 dom2.
        foreach (d1 :: Nat) (d2 :: Nat) (dEq :: Nat) (vis :: RetVis) (mp :: Ty) (p :: Expr) ->
        GroundDecl sig dom1 d1 ->
        GroundDecl sig dom2 d2 ->
        NominalEqDecl sig dEq ->
        FHasKind sig g mctx f (KVal (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon d1) (TCon d2))) ->
        FHasKind sig g mctx gTm (KVal (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon d1) (TCon d2))) ->
        FHasType
            sig
            g
            mctx
            p
            ( TPi
                ModeL
                vis
                mp
                (TCon d1)
                ( tConApp
                    dEq
                    [ TCon d2
                    , TTm (EApp (shiftE Zero (unreflect f)) (EVar Zero))
                    , TTm (EApp (shiftE Zero (unreflect gTm)) (EVar Zero))
                    ]
                )
            ) ->
        FCoFunExtPremise sig g mctx f gTm

-- | Promoted constructor argument coercions in fragment F (@Bool@ / @Nat@).
type FProCoArgs :: Sig -> List Entry -> ModeCtx -> List Co -> List Ty -> List Ty -> Type
data FProCoArgs sig g mctx kos fs1 fs2 where
    FProCoNil :: FProCoArgs sig g mctx [] [] []
    FProCoNat ::
        GroundDecl sig NatDatatype d ->
        FCoHas sig g mctx co n1 n2 ->
        HasKind sig g n1 (KVal (TCon d)) ->
        HasKind sig g n2 (KVal (TCon d)) ->
        FProCoArgs sig g mctx [co] [n1] [n2]

-- | Convert 'FProCoArgs' to kernel 'CoArgs'.
fProCoArgsToCoArgs :: FProCoArgs sig g mctx kos fs1 fs2 -> CoArgs sig g kos fs1 fs2
fProCoArgsToCoArgs FProCoNil = CoArgsNil
fProCoArgsToCoArgs (FProCoNat _ fc _ _) = CoArgsCons (fCoHasToCoHas fc) CoArgsNil

-- | Fragment-F representational coercion derivation (enforces LAD item 6 / Inv).
type FRCoHas :: Sig -> List Entry -> ModeCtx -> RCo -> Ty -> Ty -> Type
data FRCoHas sig g mctx rco t1 t2 where
    FRCRefl ::
        HasKind sig g t k ->
        FRCoHas sig g mctx (RCoRefl t) t t
    FRCSym ::
        FRCoHas sig g mctx rco t1 t2 ->
        FRCoHas sig g mctx (RCoSym rco) t2 t1
    FRCTrans ::
        FRCoHas sig g mctx r1 t1 t2 ->
        FRCoHas sig g mctx r2 t2 t3 ->
        FRCoHas sig g mctx (RCoTrans r1 r2) t1 t3
    FRCSub ::
        FCoHas sig g mctx co t1 t2 ->
        FRCoHas sig g mctx (RCoSub co) t1 t2
    FRCConEq ::
        NominalEqDecl sig d ->
        RolesSig sig rt ->
        Lookup rt d [RNom, RNom, RNom] ->
        FRoleArgsEq sig g mctx rargs [RNom, RNom, RNom] [k1, l1, r1] [k2, l2, r2] ->
        HasKind sig g (tConApp d [k1, l1, r1]) KType ->
        HasKind sig g (tConApp d [k2, l2, r2]) KType ->
        FRCoHas sig g mctx (RCoCon d rargs) (tConApp d [k1, l1, r1]) (tConApp d [k2, l2, r2])
    FRCFunDom ::
        FunView t1 tm1 mp1 a1 b1 ->
        FunView t2 tm2 mp2 a2 b2 ->
        FRCoHas sig g mctx rco t1 t2 ->
        FRCoHas sig g mctx (RCoFunDom rco) a1 a2
    FRCFunInst ::
        FunView t1 tm1 mp1 a1 b1 ->
        FunView t2 tm2 mp2 a2 b2 ->
        FRCoHas sig g mctx rco t1 t2 ->
        FHasKind sig g mctx t1 KType ->
        FHasKind sig g mctx t2 KType ->
        FHasType sig g mctx e a2 ->
        FRCoHas sig g mctx (RCoFunInst rco e) (instTm b1 (ECastR e (RCoSym (RCoFunDom rco)))) (instTm b2 e)
    FRCCoInst ::
        FRCoHas sig g mctx rco (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
        FHasKind sig g mctx (TCoArr k1 k1' t1 t2 b1) KType ->
        FHasKind sig g mctx (TCoArr k2 k2' u1 u2 b2) KType ->
        FCoHas sig g mctx co u1 u2 ->
        FRCoHas
            sig
            g
            mctx
            (RCoCoInst rco co)
            (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))))
            (instCo b2 co)
    FRCFieldNat ::
        Lookup sig d (NatDecl m d) ->
        FRCoHas sig g mctx rco (TCon d) (TCon d) ->
        RCoHas sig g (RCoField (Succ Zero) Zero xs kos es rco) (TCon d) (TCon d) ->
        FRCoHas sig g mctx (RCoField (Succ Zero) Zero xs kos es rco) (TCon d) (TCon d)
    FRCFieldEq ::
        NominalEqDecl sig d ->
        FRCoHas sig g mctx rco (tConApp d [k1, l1, r1]) (tConApp d [k2, l2, r2]) ->
        RCoHas sig g (RCoField Zero k xs kos es rco) t1 t2 ->
        Lookup [k1, l1, r1] paramIdx t1 ->
        Lookup [k2, l2, r2] paramIdx t2 ->
        FRCoHas sig g mctx (RCoField Zero k xs kos es rco) t1 t2

--------------------------------------------------------------------------------
-- Part 4: Embeddings into kernel judgments
--------------------------------------------------------------------------------

-- | Extract kernel 'HasKind' for a closed ground datatype declaration in any context.
groundDeclToHasKind :: GroundDecl sig dom d -> HasKind sig g (TCon d) KType
groundDeclToHasKind (GroundEmptyDecl lk) = KCon lk
groundDeclToHasKind (GroundBoolDecl lk) = KCon lk
groundDeclToHasKind (GroundNatDecl lk) = KCon lk

-- | Extract kernel 'HasKind' for a closed fragment-F index type in any context.
idxKindFToHasKind :: IdxKindF sig (KVal a) -> HasKind sig g a KType
idxKindFToHasKind (IKFData decl) = groundDeclToHasKind decl
idxKindFToHasKind (IKFFun decl1 decl2) =
    kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (groundDeclToHasKind decl1) (groundDeclToHasKind decl2)
idxKindFToHasKind IKFMatch = KMatchability
idxKindFToHasKind IKFMult = KMultiplicity

-- | Derive 'WfResultKind' from a G1-R coercion endpoint kind in any context.
fCoKindToWfResultKind :: FCoKind sig k -> WfResultKind sig g k
fCoKindToWfResultKind FCKType = WRKBind wfKType
fCoKindToWfResultKind (FCKIdx (IKFData decl)) = WRKBind (wfKTyLifted (groundDeclToHasKind decl))
fCoKindToWfResultKind (FCKIdx (IKFFun decl1 decl2)) =
    WRKBind
        ( wfKTyLifted
            (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (groundDeclToHasKind decl1) (groundDeclToHasKind decl2))
        )
fCoKindToWfResultKind (FCKIdx IKFMatch) = WRKBind (wfKTyLifted KMatchability)
fCoKindToWfResultKind (FCKIdx IKFMult) = WRKBind (wfKTyLifted KMultiplicity)

-- | Forget fragment-F restrictions on 'FHasKind' to obtain kernel 'HasKind'.
fHasKindToHasKind :: FHasKind sig g mctx t k -> HasKind sig g t k
fHasKindToHasKind FKMatchability = KMatchability
fHasKindToHasKind (FKMatch _) = KTm TyMatch (liftedResult KMatchability) Refl
fHasKindToHasKind FKMultiplicity = KMultiplicity
fHasKindToHasKind FKMultOne = KMultOne
fHasKindToHasKind FKMultMany = KMultMany
fHasKindToHasKind (FKMultMul fp fq) = KMultMul (fHasKindToHasKind fp) (fHasKindToHasKind fq)
fHasKindToHasKind (FKGroundCon _ hk) = hk
fHasKindToHasKind (FKEq _ _ _ _ _ hk) = hk
fHasKindToHasKind (FKArr _ fmf fmp fa fb _ _) =
    kArrLifted (fHasKindToHasKind fmf) (fHasKindToHasKind fmp) (fHasKindToHasKind fa) (fHasKindToHasKind fb)
fHasKindToHasKind (FKPi eqPi _ kd fmp fb) =
    KPi eqPi (fHasKindToHasKind fmp) kd (fHasKindToHasKind fb)
fHasKindToHasKind (FKCoArr fk1 fk2 fl fr fb _) =
    KCoArr (fCoKindToWfResultKind fk1) (fCoKindToWfResultKind fk2) (fHasKindToHasKind fl) (fHasKindToHasKind fr) (fHasKindToHasKind fb)
fHasKindToHasKind (FKVarO lk ik _) = KVarO lk (liftedResult (idxKindFToHasKind ik))
fHasKindToHasKind (FKVarR lk ik _) = KVarR lk (liftedResult (idxKindFToHasKind ik))
fHasKindToHasKind (FKPro _ hk _) = hk
fHasKindToHasKind (FKTm _ _ _ hk _) = hk

-- | Embed an equality-spine kinding into 'FKinded' (dispatches on closed @k0@).
fkeqToFKinded ::
    NominalEqDecl sig d ->
    IdxKindF sig (KVal k0) ->
    FKinded sig g k0 KType ->
    FKinded sig g l (KVal k0) ->
    FKinded sig g r (KVal k0) ->
    HasKind sig g k0 KType ->
    HasKind sig g l (KVal k0) ->
    HasKind sig g r (KVal k0) ->
    FKinded sig g (tConApp d [k0, l, r]) KType
fkeqToFKinded (MkNominalEqDecl _ lk) (IKFData _) fk0 fl fr hk0 hl hr =
    let hkCon = KCon lk
        hk1 = KApp hkCon hk0 TRKFun
        hk2 = KApp hk1 hl TRKFun
        hk3 = KApp hk2 hr TRKType
     in TyEq.FKApp (TyEq.FKApp (TyEq.FKApp (TyEq.FKCon hkCon) fk0 hk1) fl hk2) fr hk3
fkeqToFKinded (MkNominalEqDecl _ lk) (IKFFun _ _) fk0 fl fr hk0 hl hr =
    let hkCon = KCon lk
        hk1 = KApp hkCon hk0 TRKFun
        hk2 = KApp hk1 hl TRKFun
        hk3 = KApp hk2 hr TRKType
     in TyEq.FKApp (TyEq.FKApp (TyEq.FKApp (TyEq.FKCon hkCon) fk0 hk1) fl hk2) fr hk3
fkeqToFKinded (MkNominalEqDecl _ lk) IKFMatch fk0 fl fr hk0 hl hr =
    let hkCon = KCon lk
        hk1 = KApp hkCon hk0 TRKFun
        hk2 = KApp hk1 hl TRKFun
        hk3 = KApp hk2 hr TRKType
     in TyEq.FKApp (TyEq.FKApp (TyEq.FKApp (TyEq.FKCon hkCon) fk0 hk1) fl hk2) fr hk3
fkeqToFKinded (MkNominalEqDecl _ lk) IKFMult fk0 fl fr hk0 hl hr =
    let hkCon = KCon lk
        hk1 = KApp hkCon hk0 TRKFun
        hk2 = KApp hk1 hl TRKFun
        hk3 = KApp hk2 hr TRKType
     in TyEq.FKApp (TyEq.FKApp (TyEq.FKApp (TyEq.FKCon hkCon) fk0 hk1) fl hk2) fr hk3

-- | Embed any 'FHasKind' derivation into 'FKinded' for standalone Lemma K, Lemma 4', and Lemma 5.
fHasKindToFKinded :: FHasKind sig g mctx t k -> FKinded sig g t k
fHasKindToFKinded FKMatchability = TyEq.FKMatchTy
fHasKindToFKinded (FKMatch _) = TyEq.FKLeaf Refl (CKTy CTMatchTy) (KTm TyMatch (liftedResult KMatchability) Refl)
fHasKindToFKinded FKMultiplicity = TyEq.FKMultTy
fHasKindToFKinded FKMultOne = TyEq.FKLeaf Refl (CKTy CTMultTy) KMultOne
fHasKindToFKinded FKMultMany = TyEq.FKLeaf Refl (CKTy CTMultTy) KMultMany
fHasKindToFKinded (FKMultMul fp fq) =
    TyEq.FKLeaf Refl (CKTy CTMultTy) (KMultMul (fHasKindToHasKind fp) (fHasKindToHasKind fq))
fHasKindToFKinded (FKGroundCon _ hk) = TyEq.FKCon hk
fHasKindToFKinded (FKEq decl ik fk0 fl fr _) =
    fkeqToFKinded
        decl
        ik
        (fHasKindToFKinded fk0)
        (fHasKindToFKinded fl)
        (fHasKindToFKinded fr)
        (fHasKindToHasKind fk0)
        (fHasKindToHasKind fl)
        (fHasKindToHasKind fr)
fHasKindToFKinded (FKArr _ fmf fmp fa fb _ _) =
    TyEq.FKArr (fHasKindToFKinded fmf) (fHasKindToFKinded fmp) (fHasKindToFKinded fa) (fHasKindToFKinded fb)
fHasKindToFKinded (FKPi eqPi decl kd fmp fb) =
    TyEq.FKPi eqPi decl kd (fHasKindToFKinded fmp) (fHasKindToFKinded fb)
fHasKindToFKinded (FKCoArr fk1 fk2 fl fr fb _) =
    TyEq.FKCoArr (fCoKindToWfResultKind fk1) (fCoKindToWfResultKind fk2) (fHasKindToFKinded fl) (fHasKindToFKinded fr) (fHasKindToFKinded fb)
fHasKindToFKinded (FKVarO lk ik _) = TyEq.FKLeaf Refl (idxKindFToClosed ik) (KVarO lk (liftedResult (idxKindFToHasKind ik)))
fHasKindToFKinded (FKVarR lk ik _) = TyEq.FKLeaf Refl (idxKindFToClosed ik) (KVarR lk (liftedResult (idxKindFToHasKind ik)))
fHasKindToFKinded (FKPro _ hk _) = TyEq.FKLeaf Refl (CKTy CTCon) hk
fHasKindToFKinded (FKTm ik _ _ hk _) = TyEq.FKLeaf Refl (idxKindFToClosed ik) hk

-- | Forget fragment-F restrictions on 'FHasType' to obtain kernel 'HasType' (when no Stage B 'FCFunExtSlot' occurs).
fHasTypeToHasType :: FHasType sig g mctx e a -> HasType sig g e a
fHasTypeToHasType (FTyVar lk) = TyVar lk
fHasTypeToHasType (FTyVarR lk) = TyVarR lk
fHasTypeToHasType (FTyLam _ fmp fa _ frB _ db fr) =
    TyLam (fHasKindToHasKind fmp) icrLifted (fHasKindToHasKind fa) (fHasTypeToHasType db) fr (liftedResult (fHasKindToHasKind frB))
fHasTypeToHasType (FTyLamR eqPi _ fmp kd fb db) =
    case eqPi of
        Refl -> TyLamR (fHasKindToHasKind fmp) kd (fHasKindToHasKind fb) (fHasTypeToHasType db)
fHasTypeToHasType (FTyApp df de _) = TyApp (fHasTypeToHasType df) (fHasTypeToHasType de)
fHasTypeToHasType (FTyAppBeta _ _ fmp fa _ de _ db fr frB) =
    TyApp (TyLam (fHasKindToHasKind fmp) icrLifted (fHasKindToHasKind fa) (fHasTypeToHasType db) fr (liftedResult (fHasKindToHasKind frB))) (fHasTypeToHasType de)
fHasTypeToHasType (FTyAppR _ df de _ _) = TyAppR (fHasTypeToHasType df) (fHasTypeToHasType de)
fHasTypeToHasType (FTyCoLam fk1 fk2 fl fr fb _ db) =
    TyCoLam (fCoKindToWfResultKind fk1) (fCoKindToWfResultKind fk2) (fHasKindToHasKind fl) (fHasKindToHasKind fr) (fHasKindToHasKind fb) (fHasTypeToHasType db)
fHasTypeToHasType (FTyCoApp df fc _ _) = TyCoApp (fHasTypeToHasType df) (fCoHasToCoHas fc)
fHasTypeToHasType (FTyConBoolFalse lk) = TyCon (lookupAlgInd lk) LHere KArgsNil SlotsNil
fHasTypeToHasType (FTyConBoolTrue lk) = TyCon (lookupAlgInd lk) (LThere LHere) KArgsNil SlotsNil
fHasTypeToHasType (FTyConNatZero lk) = TyCon (lookupAlgInd lk) LHere KArgsNil SlotsNil
fHasTypeToHasType (FTyConNatSucc lk dn) =
    TyCon (lookupAlgInd lk) (LThere LHere) KArgsNil (SlotsField (KCon lk) (fHasTypeToHasType dn) SlotsNil)
fHasTypeToHasType (FTyConRefl EqOrientAB lk _ hk0 hl hr fc) =
    TyCon
        (lookupAlgInd lk)
        LHere
        (KArgsCons (fHasKindToHasKind hk0) (KArgsCons (fHasKindToHasKind hl) (KArgsCons (fHasKindToHasKind hr) KArgsNil)))
        (SlotsEq (fCoHasToCoHas fc) SlotsNil)
fHasTypeToHasType (FTyConRefl EqOrientBA lk _ hk0 hl hr fc) =
    TyCon
        (lookupAlgInd lk)
        LHere
        (KArgsCons (fHasKindToHasKind hk0) (KArgsCons (fHasKindToHasKind hl) (KArgsCons (fHasKindToHasKind hr) KArgsNil)))
        (SlotsEq (fCoHasToCoHas fc) SlotsNil)
fHasTypeToHasType (FTyCaseBool lk hq ds hr _ dF dT) =
    TyCase
        hq
        (fHasTypeToHasType ds)
        (lookupAlgInd lk)
        KArgsNil
        (liftedResult (fHasKindToHasKind hr))
        (AltsCons SlotMultsNil (fHasTypeToHasType dF) (AltsCons SlotMultsNil (fHasTypeToHasType dT) AltsNil))
fHasTypeToHasType (FTyCaseNat (Is r) lk hq ds hr _ mpOk dZ dS) =
    TyCase
        hq
        (fHasTypeToHasType ds)
        (lookupAlgInd lk)
        KArgsNil
        (liftedResult (fHasKindToHasKind hr))
        (AltsCons SlotMultsNil (fHasTypeToHasType dZ) (AltsCons (SlotMultsField mpOk SlotMultsNil) (mkRetFunShiftWrap r (fNatSuccAltToHasType lk hr dS)) AltsNil))
fHasTypeToHasType (FTyCaseEmpty lk hq ds hr _) =
    TyCase hq (fHasTypeToHasType ds) (lookupAlgInd lk) KArgsNil (liftedResult (fHasKindToHasKind hr)) AltsNil
fHasTypeToHasType (FTyCaseEq (Is EqOrientAB) lk _ hq hk0 hl hrEq ds hr _ dAlt) =
    TyCase
        hq
        (fHasTypeToHasType ds)
        (lookupAlgInd lk)
        (KArgsCons (fHasKindToHasKind hk0) (KArgsCons (fHasKindToHasKind hl) (KArgsCons (fHasKindToHasKind hrEq) KArgsNil)))
        (liftedResult (fHasKindToHasKind hr))
        (AltsCons (SlotMultsEq SlotMultsNil) (fHasTypeToHasType dAlt) AltsNil)
fHasTypeToHasType (FTyCaseEq (Is EqOrientBA) lk _ hq hk0 hl hrEq ds hr _ dAlt) =
    TyCase
        hq
        (fHasTypeToHasType ds)
        (lookupAlgInd lk)
        (KArgsCons (fHasKindToHasKind hk0) (KArgsCons (fHasKindToHasKind hl) (KArgsCons (fHasKindToHasKind hrEq) KArgsNil)))
        (liftedResult (fHasKindToHasKind hr))
        (AltsCons (SlotMultsEq SlotMultsNil) (fHasTypeToHasType dAlt) AltsNil)
fHasTypeToHasType (FTyCaseRBool lk hq ds hi fc hr _ dF dT) =
    TyCaseR
        hq
        (fHasTypeToHasType ds)
        (fHasKindToHasKind hi)
        (fCoHasToCoHas fc)
        (lookupAlgInd lk)
        KArgsNil
        (fHasKindToHasKind hr)
        (AltsRCons FieldsOfNil FieldMultsNil (fHasTypeToHasType dF) (AltsRCons FieldsOfNil FieldMultsNil (fHasTypeToHasType dT) AltsRNil))
fHasTypeToHasType (FTyCaseRNat (Is idx) lk hq ds hi fc hr _ mpOk dZ dS) =
    TyCaseR
        hq
        (fHasTypeToHasType ds)
        (fHasKindToHasKind hi)
        (fCoHasToCoHas fc)
        (lookupAlgInd lk)
        KArgsNil
        (fHasKindToHasKind hr)
        ( AltsRCons
            FieldsOfNil
            FieldMultsNil
            (fHasTypeToHasType dZ)
            (AltsRCons (FieldsOfCons FieldsOfNil) (FieldMultsCons mpOk FieldMultsNil) (fNatRSuccAltToHasType idx lk dS) AltsRNil)
        )
fHasTypeToHasType (FTyAbsurd fc ap hr _) = TyAbsurd (fCoHasToCoHas fc) ap (liftedResult (fHasKindToHasKind hr))
fHasTypeToHasType (FTyCast de fc ht2 _) = TyCast (fHasTypeToHasType de) (fCoHasToCoHas fc) (liftedResult (fHasKindToHasKind ht2))
fHasTypeToHasType (FTyCastR de fr ht2 _) = TyCastR (fHasTypeToHasType de) (fRCoHasToRCoHas fr) (liftedResult (fHasKindToHasKind ht2))
fHasTypeToHasType (FTyLet _ hmp fa _ de db fr ok) =
    TyLet hmp (fHasKindToHasKind fa) (fHasTypeToHasType de) (fHasTypeToHasType db) fr ok
fHasTypeToHasType (FTyFixNat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _ _ _ _ _) = dF
fHasTypeToHasType (FTyFixNatR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _ _ _ _ _ _ _) = dF

-- | Rewrite a non-dependent arrow typing into a 'mkRetFun' typing over a shifted codomain.
mkRetFunShiftWrap ::
    forall sig g altS tm mp a.
    foreach (r :: Ty) ->
    HasType sig g altS (TArr tm (TTm (EMatch Unmatchable)) mp TypeHeadLifted TypeHeadLifted a r) ->
    HasType sig g altS (mkRetFun tm Required mp a (shiftTy Zero r))
mkRetFunShiftWrap r d = case mkRetFunShift @tm @mp @a r of
    Refl -> d

-- | Forget fragment-F restrictions on 'FNatSuccAlt' to obtain kernel 'HasType'.
fNatSuccAltToHasType ::
    Lookup sig d (NatDecl m d) ->
    FHasKind sig g mctx r KType ->
    FNatSuccAlt sig g mctx s altPi d r altS ->
    HasType sig g altS (TArr ModeP (TTm (EMatch Unmatchable)) altPi TypeHeadLifted TypeHeadLifted (TCon d) r)
fNatSuccAltToHasType _ _ (FNatSuccAltGen dS) = fHasTypeToHasType dS
fNatSuccAltToHasType lk hr (FNatSuccAltLam fpi dBody fr Refl) =
    TyLam (fHasKindToHasKind fpi) icrLifted (KCon lk) (fHasTypeToHasType dBody) fr (liftedResult (fHasKindToHasKind hr))

-- | Forget fragment-F restrictions on 'FNatRSuccAlt' to obtain kernel 'HasType'.
fNatRSuccAltToHasType ::
    forall sig g mctx s altPi d r altS m.
    foreach (idx :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    FNatRSuccAlt sig g mctx s altPi idx d r altS ->
    HasType sig g altS (TPi ModeP Required altPi (TCon d) (TCoArr (KVal (TCon d)) (KVal (TCon d)) (shiftTy Zero idx) (TPro d (Succ Zero) [] [TVar Zero]) (shiftTy Zero (shiftTy Zero r))))
fNatRSuccAltToHasType _ _ (FNatRSuccAltGen dS) = fHasTypeToHasType dS
fNatRSuccAltToHasType idx lk (FNatRSuccAltLam fpi fIdx kPro kr dBody) =
    case mkRetFunNatRSucc @altPi @d @r idx of
        Refl ->
            TyLamR
                (fHasKindToHasKind fpi)
                (KCon lk)
                (KCoArr (WRKBind (wfKTyLifted (KCon lk))) (WRKBind (wfKTyLifted (KCon lk))) (fHasKindToHasKind fIdx) kPro kr)
                (TyCoLam (WRKBind (wfKTyLifted (KCon lk))) (WRKBind (wfKTyLifted (KCon lk))) (fHasKindToHasKind fIdx) kPro kr (fHasTypeToHasType dBody))

-- | Forget fragment-F restrictions on 'FCoHas' to obtain kernel 'CoHas' (placeholder-free terms).
fCoHasToCoHas :: FCoHas sig g mctx co t1 t2 -> CoHas sig g co t1 t2
fCoHasToCoHas (FCRefl hk) = CRefl hk
fCoHasToCoHas (FCSym fc) = CSym (fCoHasToCoHas fc)
fCoHasToCoHas (FCTrans c1 c2) = CTrans (fCoHasToCoHas c1) (fCoHasToCoHas c2)
fCoHasToCoHas (FCVar lk) = CVar lk
fCoHasToCoHas (FCConEq _ cK cL cR h1 h2) =
    CCon (CoArgsCons (fCoHasToCoHas cK) (CoArgsCons (fCoHasToCoHas cL) (CoArgsCons (fCoHasToCoHas cR) CoArgsNil))) h1 h2
fCoHasToCoHas (FCPro _ fargs h1 h2) = CPro (fProCoArgsToCoArgs fargs) h1 h2
fCoHasToCoHas (FCStep _ st d' d) = CStep st d' d
fCoHasToCoHas (FCCall _ fargs d1 d2) = CCall (fCallArgsToCoArgs fargs) d1 d2
fCoHasToCoHas (FCCoArr _ _ _ _ ht1 hs1 ht2 hs2 hb1 hb2 _ _ fe1 fe2 fb dv) =
    CCoArr
        (fHasKindToHasKind ht1)
        (fHasKindToHasKind hs1)
        (fHasKindToHasKind ht2)
        (fHasKindToHasKind hs2)
        (fHasKindToHasKind hb1)
        (fHasKindToHasKind hb2)
        (fCoHasToCoHas fe1)
        (fCoHasToCoHas fe2)
        (fCoHasToCoHas fb)
        dv
fCoHasToCoHas (FCNthCon fc s1 s2 l1 l2) = CNthCon (fCoHasToCoHas fc) s1 s2 l1 l2
fCoHasToCoHas (FCFieldREq _ _ dc _ _) = dc
fCoHasToCoHas (FCCoArrL fr) = CCoArrL (fRCoHasToRCoHas fr)
fCoHasToCoHas (FCCoArrR fr) = CCoArrR (fRCoHasToRCoHas fr)

-- | Forget fragment-F restrictions on 'FRCoHas' to obtain kernel 'RCoHas'.
fRCoHasToRCoHas :: FRCoHas sig g mctx rco t1 t2 -> RCoHas sig g rco t1 t2
fRCoHasToRCoHas (FRCRefl hk) = RCRefl hk
fRCoHasToRCoHas (FRCSym fr) = RCSym (fRCoHasToRCoHas fr)
fRCoHasToRCoHas (FRCTrans r1 r2) = RCTrans (fRCoHasToRCoHas r1) (fRCoHasToRCoHas r2)
fRCoHasToRCoHas (FRCSub fc) = RCSub (fCoHasToCoHas fc)
fRCoHasToRCoHas (FRCConEq _ rs lk (FRoleArgsEq cK cL cR) h1 h2) =
    RCCon rs lk (RCoArgsNom (fCoHasToCoHas cK) (RCoArgsNom (fCoHasToCoHas cL) (RCoArgsNom (fCoHasToCoHas cR) RCoArgsNil))) h1 h2
fRCoHasToRCoHas (FRCFunDom v1 v2 fr) = RCFunDom v1 v2 (fRCoHasToRCoHas fr)
fRCoHasToRCoHas (FRCFunInst v1 v2 fr _ _ fe) = RCFunInst v1 v2 (fRCoHasToRCoHas fr) (toIrrelLocal (fHasTypeToHasType fe))
  where
    toIrrelLocal :: HasType sig g e a -> HasTypeM Irrel sig g e a
    toIrrelLocal = toIrrel
fRCoHasToRCoHas (FRCCoInst fr _ _ fc) = RCCoInst (fRCoHasToRCoHas fr) (fCoHasToCoHas fc)
fRCoHasToRCoHas (FRCFieldNat _ _ dr) = dr
fRCoHasToRCoHas (FRCFieldEq _ _ dr _ _) = dr

--------------------------------------------------------------------------------
-- Part 5: Decidable fail-closed checks for unit and negative controls
--------------------------------------------------------------------------------

-- | Check whether a datatype index @d@ is a declared ground datatype in @U_F@ (R2).
isGroundType :: List Nat -> Ty -> Bool
isGroundType groundDs (TCon d) = elemNat d groundDs
isGroundType _ _ = False

-- | Membership of a 'Nat' in a list (explicit for strict totality).
elemNat :: Nat -> List Nat -> Bool
elemNat _ [] = False
elemNat n (m : ms) = case eqNatLocal n m of
    True -> True
    False -> elemNat n ms

-- | Equality on 'Nat' (explicit for strict totality).
eqNatLocal :: Nat -> Nat -> Bool
eqNatLocal Zero Zero = True
eqNatLocal (Succ m) (Succ n) = eqNatLocal m n
eqNatLocal Zero (Succ _) = False
eqNatLocal (Succ _) Zero = False

-- | Check whether a kind satisfies G1-R given the list of ground datatype indices.
isClosedG1RKind :: List Nat -> Kind -> Bool
isClosedG1RKind _ (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) = True
isClosedG1RKind groundDs (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon d)) = elemNat d groundDs
isClosedG1RKind _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) = True
isClosedG1RKind _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) = True
isClosedG1RKind groundDs (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon d1) (TCon d2))) =
    andBool (elemNat d1 groundDs) (elemNat d2 groundDs)
isClosedG1RKind _ _ = False

-- | Check R7: a @ModeL@ binder requires a ground datatype domain in @U_F@.
modeLRestrictionCheck :: List Nat -> TermMode -> Ty -> Bool
modeLRestrictionCheck _ ModeP _ = True
modeLRestrictionCheck groundDs ModeL a = isGroundType groundDs a
