{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Two-polarity parallel rewrite relations on erased terms (Eisenberg's
thesis, section 5.10.2) and their confluence:

  * 'ParNom' is nominal parallel reduction: expression steps (beta, match,
    unroll) and congruence on every constructor, with no newtype unfolding
    and no phantom dropping. Every outer type former and constructor keeps
    its head under 'ParNom'.
  * 'ParRep' is representational parallel reduction: it unfolds newtypes
    ('PRNew'), treats type constructor arguments according to their
    inferred roles ('ParRole': nominal, representational, or phantom),
    lifts 'ParNom' on expression heads ('PRHead'), and enforces 'ParNom'
    inside the 'UNom' barrier ('PRNom').

See Note [Two-polarity parallel reduction].
-}
module DHCore.Dep.Par (
    -- * List and spine helpers
    appendUs (..),
    appendUsNil (..),
    appendUsAssoc (..),
    applyTyUAppend (..),
    uConSpineConApp (..),
    uConSpineSound (..),
    uConSpineVal (..),
    sameLenU (..),
    sameLenURev (..),
    sameLenUShift (..),
    prefixLenU (..),
    sameLenToPrefix (..),
    conPartsRoleArgs (..),

    -- * Nominal parallel reduction
    ParNom (..),
    ParsNom (..),
    parNomTarget (..),
    shiftOrdered (..),
    shiftSelected (..),
    substSelected (..),
    substOrdered (..),
    parNomTargets (..),
    parNomSubst (..),
    parNomRefl (..),
    parNomRefls (..),
    ParNomStar,
    All2 (..),
    StarArgsNom,
    JoinNom,
    JoinArgsNom,
    starNomTarget (..),
    confluenceNom (..),
    joinNomRefl (..),
    joinNomSym (..),
    joinNomTrans (..),
    joinNomStep (..),
    joinNomStar (..),
    joinNomCloseCoU (..),
    openNomLeft (..),
    joinNomNode (..),
    joinNomCon (..),
    joinNomFamily (..),
    joinNomLam (..),
    joinNomPack (..),
    joinNomOpen (..),
    joinNomProjection (..),
    joinNomApp (..),
    litJoinNom (..),
    visibilityJoinNomEq (..),
    visibilityJoinRep (..),
    joinNomIntAdd (..),
    joinNomPrimOp1 (..),
    joinNomPrimOp2 (..),
    joinNomUSum (..),
    joinNomCaseUSum (..),
    joinNomCaseLit (..),
    joinNomCase (..),
    joinNomCaseR (..),
    joinNomFix (..),
    joinNomTyApp (..),
    joinNomApplyTy (..),
    unitBody (..),
    joinNomConApp (..),
    joinNomBind (..),
    joinNomNom (..),
    joinNomShift (..),
    joinArgsNomShift (..),
    joinNomSubst (..),
    joinNomSubst2 (..),
    joinNomSubstParamsU (..),
    joinNomApply (..),
    joinNomNth (..),
    joinArgsNomRefl (..),
    joinArgsNomRevAppend (..),
    joinArgsNomRev (..),
    NodeJoinNom (..),
    nodeJoinNom (..),
    FromConNom (..),
    fromConNom (..),
    starArgsNomTarget (..),
    starArgsNomToPars (..),
    parsNomStarCon (..),
    ConJoinNom (..),
    conJoinNom (..),
    TyAppJoinNom (..),
    tyAppJoinNom (..),
    ConAppJoinNom (..),
    conAppJoinNom (..),
    bindJoinNom (..),
    nomJoinNom (..),
    nodeNotConNom (..),
    tyAppNotNodeNom (..),
    tyAppNotConNom (..),
    conAppNotNodeSuccNom (..),
    conAppNotConNom (..),
    conAppNotVarAppNom (..),
    stepParNom (..),

    -- * Representational parallel reduction
    uPhant (..),
    ExprHead (..),
    ParRole (..),
    ParRoleArgs (..),
    ParRep (..),
    ParsRep (..),
    parRepTarget (..),
    parRepRefl (..),
    parRoleRefl (..),
    parRoleArgsRefl (..),
    parNomToRep (..),
    ParRepStar,
    StarArgsRep,
    StarRole (..),
    StarRoleArgs (..),
    JoinRep,
    JoinArgsRep,
    JoinRole (..),
    JoinRoleArgs (..),
    confluenceRep (..),
    joinRepRefl (..),
    joinRepSym (..),
    joinRepTrans (..),
    joinRepStep (..),
    joinNomToRep (..),
    joinRepNodeSucc (..),
    joinRepCon (..),
    joinRepTyApp (..),
    joinRepBind (..),
    joinRepNom (..),
    joinRepShift (..),
    joinRepSubst (..),
    joinRoleArgsShift (..),
    joinRoleArgsRevAppend (..),
    joinRoleArgsRev (..),
    joinRoleGe (..),
    joinRoleRefl (..),
    NodeJoinRepSucc (..),
    nodeJoinRepSucc (..),
    NodeJoinRepData (..),
    nodeJoinRepData (..),
    nodeJoinRepDataSucc (..),
    nodeJoinRepDataNotVarApp (..),
    bindJoinRep (..),
    nomJoinFromRep (..),
) where

import DHCore.Arith (LE (..), leRefl, leSuccR, leTrans, thickLtE)
import DHCore.Dep.Context (RolesNewAt (..), rolesNewAt)
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushNextEq (..), kpushParams (..), kpushXs (..), lookupNthMay, nthMay (..), planMatchesArgs (..), pushCloseCoEs (..), pushCloseCoKos (..), pushCloseCoXs (..), pushEsOrdR (..), pushKosOrdR (..), pushSizeSubEs (..), pushSizeSubFieldExpr (..), pushSizeSubKos (..), pushXsOrdR (..))
import DHCore.Dep.Erase
import DHCore.Dep.Family.Development
import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Match (MatchGadtSlotsU (..), MatchU (..), MatchesU (..), MissGadtSlotsU (..), MissU (..), MissesU (..))
import DHCore.Dep.Family.Pattern (FamilyPat (..), GadtSlotPat (..))
import DHCore.Dep.Family.Redex (developAtLaw (..))
import DHCore.Dep.Family.Select
import DHCore.Dep.Fresh (freshFlagTy (..))
import DHCore.Dep.Prim (PrimLit (..))
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.Prim.Ops (PrimOp1, PrimOp2, evalPrimOp1Lit (..), evalPrimOp2Lit (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Roles (rolesOfLookup)
import DHCore.Dep.Sig (AlgDecl (..), Con (..), Decl (..), Is (..), Is2 (..), Lookup (..), LookupAlg (..), Role (..), RoleTable, Sig, Slot (..), familyRules (..), lookupUnique, lookupVal, revAppendRoles (..), revRoles (..), rolesOf (..), slotOrder (..))
import DHCore.Dep.Step (PrimFieldReduction (..), Step (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax (Arg (..), CloseCoSlot (..), CloseCoTarget (..), Co (..), Expr (..), KCo (..), KTyClass (..), Kind (..), MatchFlag (Unmatchable), RArg (..), RCo (..), SizeOrdEv (..), SizeSubEv (..), SlotTag (..), TermMode (..), Ty (..), VarianceDir (..), adjustPackWitness (..), appendTys (..), applyTyArgs (..), castUTupleElems (..), coerRepl (..), cohEvidence (..), isLiftedTypeHead (..), lenTys (..), reflect (..), repRepl (..), revTys (..), substE (..), substParams (..), tConApp (..), termRepl (..), tyArgs (..), typeRepl (..), unitBody (..), unreflect (..))
import DHCore.Dep.Typing (RoleArgs (..), RoleExpr (..), RoleExprs (..), RoleGe (..), RoleKind (..), RoleTy (..), RoleTys (..), RolesSig)
import DHCore.Dep.Untyped
import DHCore.Type (thick (..))
import Data.Bool (Bool (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..), all2Refl)
import Data.Maybe (Maybe (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), joinTransR, starSingle, starTrans, triangleToConfluentR)
import Data.Relation.Rewriting.Dependent qualified as Rew
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import GHC.List (List)

{- Note [Two-polarity parallel reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Nominal coercions ('CoHas') relate types of any kind (including 'KType')
without unfolding newtypes or erasing phantom arguments, while
representational coercions ('RCoHas') unfold newtypes and relate phantom
arguments arbitrarily. Furthermore, 'CCoArrL', 'CCoArrR', and 'CFieldR'
extract nominal coercions from representational coercions on 'TCoArr' and
algebraic datatypes.

Two parallel rewrite relations on the same erased syntax 'U' handle both
polarities cleanly:

  1. 'ParNom' reduces only expression redexes (beta, match, unroll) and
     propagates structurally through every constructor, including 'UNode'
     at tag 0 and 'UNom'. It satisfies Takahashi's triangle property
     ('triangleNom') with complete development 'devNom', giving fuel-free
     confluence ('confluenceNom'). Every 'UNode' (even tag 0, including
     newtypes) and every 'UCon' keeps its head under 'ParNom'.

  2. 'ParRep sig rt' reduces at representational polarity relative to a
     signature @sig@ and a sound role table @rt@ ('RolesSig sig rt'):
     * tag-0 'UNode' either stays a constructor with role-checked argument
       steps ('PRCon', using 'ParRole': 'ParNom' at 'RNom', 'ParRep' at
       'RRep', arbitrary target at 'RPhant') or unfolds a newtype
       declaration ('PRNew');
     * non-zero tag 'UNode' and 'UBind' step their subterms with 'ParRep';
     * 'UNom' is a barrier that steps its payload strictly with 'ParNom'
       ('PRNom'), so 'nomJoinFromRep' extracts 'JoinNom' out of
       @JoinRep (UNom a) (UNom b)@;
     * expression heads ('ULam', 'UApp', 'UCon', 'UCase', 'UCaseR', 'UFix')
       step strictly with 'ParNom' ('PRHead'), so expression beta-reduction
       never substitutes a 'ParRep' step under 'UNom'.

The complete development 'devRep' unfolds one layer of every newtype in
parallel and sends every phantom argument to 'uPhant'. Its triangle proof
('triangleRep') uses 'RolesSig sig rt': when 'PRNew' unfolds a newtype
@MkNewDecl ks rep@, 'rolesNewAt' gives @RoleTy rt rs rep RRep@, which
guarantees that no 'RPhant' parameter occurs at a non-phantom position and
no 'RRep'/'RPhant' parameter occurs inside 'UNom' (the sides of 'TCoArr'),
so 'parRoleSubstParams' lifts 'ParRoleArgs' through 'substParamsU' cleanly.
-}

--------------------------------------------------------------------------------
-- Part 0: List and curried-spine helpers on erased terms
--------------------------------------------------------------------------------

-- | Append two lists of erased terms.
appendUs :: List U -> List U -> List U
appendUs [] ys = ys
appendUs (x : xs) ys = x : appendUs xs ys

-- | Right identity of 'appendUs'.
appendUsNil :: foreach (xs :: List U) -> appendUs xs [] :~: xs
appendUsNil [] = Refl
appendUsNil (_ : xs) = case appendUsNil xs of
    Refl -> Refl

-- | Associativity of 'appendUs'.
appendUsAssoc :: foreach (xs :: List U) (ys :: List U) (zs :: List U) -> appendUs (appendUs xs ys) zs :~: appendUs xs (appendUs ys zs)
appendUsAssoc [] _ _ = Refl
appendUsAssoc (_ : xs) ys zs = case appendUsAssoc xs ys zs of
    Refl -> Refl

-- | Curried type application distributes over 'appendUs'.
applyTyUAppend :: foreach (f :: U) (xs :: List U) (ys :: List U) -> applyTyU f (appendUs xs ys) :~: applyTyU (applyTyU f xs) ys
applyTyUAppend _ [] _ = Refl
applyTyUAppend f (x : xs) ys = applyTyUAppend (UTyApp f x) xs ys

-- | 'uConSpineAcc' peels off an outer 'applyTyU'.
uConSpineAccApply ::
    foreach (f :: U) (xs :: List U) (acc :: List U) ->
    uConSpineAcc (applyTyU f xs) acc :~: uConSpineAcc f (appendUs xs acc)
uConSpineAccApply _ [] _ = Refl
uConSpineAccApply f (x : xs) acc = uConSpineAccApply (UTyApp f x) xs acc

-- | Decomposing 'uConApp' recovers its head and arguments.
uConSpineConApp :: foreach (d :: Nat) (as :: List U) -> uConSpine (uConApp d as) :~: IsUConSpine d as
uConSpineConApp d as = case uConSpineAccApply (UNode Zero d []) as [] of
    Refl -> case appendUsNil as of
        Refl -> Refl

-- | Soundness of 'uConSpineAcc'.
uConSpineAccSound ::
    foreach (u :: U) (acc :: List U) ->
    uConSpineAcc u acc :~: IsUConSpine d as ->
    applyTyU u acc :~: uConApp d as
uConSpineAccSound (UNode Zero _ []) _ Refl = Refl
uConSpineAccSound (UTyApp f a) acc eq = uConSpineAccSound f (a : acc) eq
uConSpineAccSound (UNode Zero _ (_ : _)) _ eq = case eq of {}
uConSpineAccSound (UNode (Succ _) _ _) _ eq = case eq of {}
uConSpineAccSound (UVisibility _) _ eq = case eq of {}
uConSpineAccSound (ULit _) _ eq = case eq of {}
uConSpineAccSound (UVar _) _ eq = case eq of {}
uConSpineAccSound (ULam _) _ eq = case eq of {}
uConSpineAccSound (UIntAdd _ _ _) _ eq = case eq of {}
uConSpineAccSound (UPrimOp1 _ _ _) _ eq = case eq of {}
uConSpineAccSound (UPrimOp2 _ _ _ _) _ eq = case eq of {}
uConSpineAccSound (UUSum _ _) _ eq = case eq of {}
uConSpineAccSound (UCaseUSum _ _) _ eq = case eq of {}
uConSpineAccSound (UApp _ _) _ eq = case eq of {}
uConSpineAccSound (UPack _ _) _ eq = case eq of {}
uConSpineAccSound (UOpen _ _) _ eq = case eq of {}
uConSpineAccSound (UCon _ _ _) _ eq = case eq of {}
uConSpineAccSound (UBind _) _ eq = case eq of {}
uConSpineAccSound (UNom _) _ eq = case eq of {}
uConSpineAccSound (UCase _ _) _ eq = case eq of {}
uConSpineAccSound (UCaseLit _ _ _ _) _ eq = case eq of {}
uConSpineAccSound (UCaseR _ _) _ eq = case eq of {}
uConSpineAccSound (UFam _ _) _ eq = case eq of {}
uConSpineAccSound (UFix _) _ eq = case eq of {}

-- | Soundness of 'uConSpine'.
uConSpineSound :: foreach (u :: U) -> uConSpine u :~: IsUConSpine d as -> u :~: uConApp d as
uConSpineSound u = uConSpineAccSound u []

-- | Recover retained head and arguments from 'uConSpine'.
uConSpineValAt :: foreach (s :: UConSpine) -> s :~: IsUConSpine d as -> Is2 d as
uConSpineValAt (IsUConSpine d as) Refl = Is2 d as
uConSpineValAt NoUConSpine eq = case eq of {}

-- | Recover retained head and arguments from @uConSpine u :~: IsUConSpine d as@.
uConSpineVal :: foreach (u :: U) -> uConSpine u :~: IsUConSpine d as -> Is2 d as
uConSpineVal u = uConSpineValAt (uConSpine u)

-- | Shifting preserves 'uConSpine'.
shiftUConSpine ::
    foreach (c :: Nat) (u :: U) ->
    uConSpine u :~: IsUConSpine d as ->
    uConSpine (shiftU c u) :~: IsUConSpine d (shiftUs c as)
shiftUConSpine c u eq = case uConSpineVal u eq of
    Is2 d as -> case uConSpineSound u eq of
        Refl -> case shiftApplyTyU c (UNode Zero d []) as of
            Refl -> uConSpineConApp d (shiftUs c as)

-- | Substitution preserves 'uConSpine'.
substUConSpine ::
    foreach (c :: Nat) (s :: U) (u :: U) ->
    uConSpine u :~: IsUConSpine d as ->
    uConSpine (substU c s u) :~: IsUConSpine d (substUs c s as)
substUConSpine c s u eq = case uConSpineVal u eq of
    Is2 d as -> case uConSpineSound u eq of
        Refl -> case substApplyTyU c s (UNode Zero d []) as of
            Refl -> uConSpineConApp d (substUs c s as)

-- | Result of peeling one accumulator suffix from 'uConSpineAcc'.
data UConSpineAccSplit (f :: U) (acc :: List U) (d :: Nat) (as :: List U) where
    UConSpineAccSplit ::
        Is as0 ->
        uConSpine f :~: IsUConSpine d as0 ->
        as :~: appendUs as0 acc ->
        UConSpineAccSplit f acc d as

-- | Split @uConSpineAcc f acc :~: IsUConSpine d as@ into @uConSpine f@ and @acc@.
uConSpineAccSplit ::
    foreach (f :: U) (acc :: List U) ->
    uConSpineAcc f acc :~: IsUConSpine d as ->
    UConSpineAccSplit f acc d as
uConSpineAccSplit (UNode Zero _ []) _ Refl = UConSpineAccSplit (Is []) Refl Refl
uConSpineAccSplit (UTyApp g x) acc eq = case uConSpineAccSplit g (x : acc) eq of
    UConSpineAccSplit (Is gs) eqG Refl -> case uConSpineVal g eqG of
        Is2 d _ -> case uConSpineSound g eqG of
            Refl -> case applyTyUAppend (UNode Zero d []) gs [x] of
                Refl -> case uConSpineConApp d (appendUs gs [x]) of
                    Refl -> case appendUsAssoc gs [x] acc of
                        Refl -> UConSpineAccSplit (Is (appendUs gs [x])) Refl Refl
uConSpineAccSplit (UNode Zero _ (_ : _)) _ eq = case eq of {}
uConSpineAccSplit (UNode (Succ _) _ _) _ eq = case eq of {}
uConSpineAccSplit (UVisibility _) _ eq = case eq of {}
uConSpineAccSplit (ULit _) _ eq = case eq of {}
uConSpineAccSplit (UVar _) _ eq = case eq of {}
uConSpineAccSplit (ULam _) _ eq = case eq of {}
uConSpineAccSplit (UIntAdd _ _ _) _ eq = case eq of {}
uConSpineAccSplit (UPrimOp1 _ _ _) _ eq = case eq of {}
uConSpineAccSplit (UPrimOp2 _ _ _ _) _ eq = case eq of {}
uConSpineAccSplit (UUSum _ _) _ eq = case eq of {}
uConSpineAccSplit (UCaseUSum _ _) _ eq = case eq of {}
uConSpineAccSplit (UApp _ _) _ eq = case eq of {}
uConSpineAccSplit (UPack _ _) _ eq = case eq of {}
uConSpineAccSplit (UOpen _ _) _ eq = case eq of {}
uConSpineAccSplit (UCon _ _ _) _ eq = case eq of {}
uConSpineAccSplit (UBind _) _ eq = case eq of {}
uConSpineAccSplit (UNom _) _ eq = case eq of {}
uConSpineAccSplit (UCase _ _) _ eq = case eq of {}
uConSpineAccSplit (UCaseLit _ _ _ _) _ eq = case eq of {}
uConSpineAccSplit (UCaseR _ _) _ eq = case eq of {}
uConSpineAccSplit (UFam _ _) _ eq = case eq of {}
uConSpineAccSplit (UFix _) _ eq = case eq of {}

-- | Append an element onto a 'uConSpine'.
uConSpineSnoc ::
    foreach (f :: U) (a :: U) ->
    uConSpine f :~: IsUConSpine d as ->
    uConSpine (UTyApp f a) :~: IsUConSpine d (appendUs as [a])
uConSpineSnoc f a eq = case uConSpineVal f eq of
    Is2 d as -> case uConSpineSound f eq of
        Refl -> case applyTyUAppend (UNode Zero d []) as [a] of
            Refl -> uConSpineConApp d (appendUs as [a])

--------------------------------------------------------------------------------
-- Part 1: Nominal parallel reduction (ParNom)
--------------------------------------------------------------------------------

-- | Nominal parallel reduction. See Note [Two-polarity parallel reduction].
type ParNom :: Sig -> U -> U -> Type
data ParNom (sig :: Sig) a b where
    PNVisibility :: ParNom sig (UVisibility l) (UVisibility l)
    PNLit :: ParNom sig (ULit l) (ULit l)
    PNVar :: ParNom sig (UVar x) (UVar x)
    PNLam :: ParNom sig b b' -> ParNom sig (ULam b) (ULam b')
    PNApp :: ParNom sig f f' -> ParNom sig a a' -> ParNom sig (UApp f a) (UApp f' a')
    PNPack :: ParNom sig f f' -> ParNom sig a a' -> ParNom sig (UPack f a) (UPack f' a')
    PNOpen :: ParNom sig f f' -> ParNom sig a a' -> ParNom sig (UOpen f a) (UOpen f' a')
    PNUnpack :: ParNom sig w w2 -> ParNom sig x x2 -> ParNom sig b b2 -> ParNom sig (UOpen (UPack w x) b) (openU w2 x2 b2)
    PNCon :: ParsNom sig as as' -> ParNom sig (UCon d i as) (UCon d i as')
    PNNode :: ParsNom sig as as' -> ParNom sig (UNode t d as) (UNode t d as')
    PNTyApp :: ParNom sig f f' -> ParNom sig a a' -> ParNom sig (UTyApp f a) (UTyApp f' a')
    PNBind :: ParNom sig b b' -> ParNom sig (UBind b) (UBind b')
    PNNom :: ParNom sig u u' -> ParNom sig (UNom u) (UNom u')
    PNCase :: ParNom sig s s' -> ParsNom sig alts alts' -> ParNom sig (UCase s alts) (UCase s' alts')
    PNIntAdd :: ParNom sig a a' -> ParNom sig b b' -> ParNom sig (UIntAdd w a b) (UIntAdd w a' b')
    PNIntAddValues :: ParNom sig (UIntAdd w (ULit (LInt a)) (ULit (LInt b))) (ULit (LInt (addMachineInt w a b)))
    PNPrimOp1 :: ParNom sig a a' -> ParNom sig (UPrimOp1 w op a) (UPrimOp1 w op a')
    PNPrimOp1Val :: evalPrimOp1Lit w op l :~: Just res -> ParNom sig (UPrimOp1 w op (ULit l)) (ULit res)
    PNPrimOp2 :: ParNom sig a a' -> ParNom sig b b' -> ParNom sig (UPrimOp2 w op a b) (UPrimOp2 w op a' b')
    PNPrimOp2Val :: evalPrimOp2Lit w op l1 l2 :~: Just res -> ParNom sig (UPrimOp2 w op (ULit l1) (ULit l2)) (ULit res)
    PNUSum :: ParNom sig a a' -> ParNom sig (UUSum tag a) (UUSum tag a')
    PNCaseUSum :: ParNom sig s s' -> ParsNom sig alts alts' -> ParNom sig (UCaseUSum s alts) (UCaseUSum s' alts')
    PNMatchUSum :: ParNom sig a a' -> ParsNom sig alts alts' -> ParNom sig (UCaseUSum (UUSum tag a) alts) (UApp (nthU alts' tag) a')
    PNCaseLit ::
        ParNom sig s s' ->
        ParsNom sig arms arms' ->
        ParNom sig def def' ->
        ParNom sig (UCaseLit s keys arms def) (UCaseLit s' keys arms' def')
    PNMatchLit ::
        ParsNom sig arms arms' ->
        ParNom sig def def' ->
        ParNom sig (UCaseLit (ULit l) keys arms def) (substU Zero (ULit l) (branchAt (findLit l keys) arms' def'))
    PNCaseR :: ParNom sig s s' -> ParsNom sig alts alts' -> ParNom sig (UCaseR s alts) (UCaseR s' alts')
    PNFamily :: ParsNom sig as bs -> ParNom sig (UFam f as) (UFam f bs)
    PNFamilyBeta ::
        Is (familyRules sig f) ->
        Is rhs ->
        Is env2 ->
        OrderedMatch (familyRules sig f) args rhs env ->
        ParsNom sig args args2 ->
        OrderedMatch (familyRules sig f) args2 rhs env2 ->
        ParNom sig (UFam f args) (substParamsU env2 (eraseTy rhs))
    PNFix :: ParNom sig b b' -> ParNom sig (UFix b) (UFix b')
    PNBeta :: ParNom sig b b' -> ParNom sig a a' -> ParNom sig (UApp (ULam b) a) (substU Zero a' b')
    PNMatch :: ParsNom sig as as' -> ParsNom sig alts alts' -> ParNom sig (UCase (UCon d i as) alts) (applyU (nthU alts' i) as')
    PNMatchR ::
        ParsNom sig as as' ->
        ParsNom sig alts alts' ->
        ParNom
            sig
            (UCaseR (UCon d i as) alts)
            ( UApp
                (applyU (nthU alts' i) as')
                (nthU [] Zero)
            )
    PNUnroll :: ParNom sig b b' -> ParNom sig (UFix b) (substU Zero (UFix b') b')

-- | Shifting the selected body gives the selection of the shifted bodies.
shiftBranchAt ::
    foreach (c :: Nat) (i :: Maybe Nat) (as :: List U) (def :: U) ->
    shiftU c (branchAt i as def) :~: branchAt i (shiftUs c as) (shiftU c def)
shiftBranchAt _ Nothing _ _ = Refl
shiftBranchAt _ (Just _) [] _ = Refl
shiftBranchAt _ (Just Zero) (_ : _) _ = Refl
shiftBranchAt c (Just (Succ i)) (_ : as) def = shiftBranchAt c (Just i) as def

-- | Substitution commutes with literal selection.
substBranchAt ::
    foreach (c :: Nat) (s :: U) (i :: Maybe Nat) (as :: List U) (def :: U) ->
    substU c s (branchAt i as def) :~: branchAt i (substUs c s as) (substU c s def)
substBranchAt _ _ Nothing _ _ = Refl
substBranchAt _ _ (Just _) [] _ = Refl
substBranchAt _ _ (Just Zero) (_ : _) _ = Refl
substBranchAt c s (Just (Succ i)) (_ : as) def = substBranchAt c s (Just i) as def

-- | The selected bodies take a parallel step even when selection uses the default.
parNomBranchAt ::
    foreach (i :: Maybe Nat) (as :: List U) ->
    ParsNom sig as bs -> ParNom sig x y -> ParNom sig (branchAt i as x) (branchAt i bs y)
parNomBranchAt Nothing _ _ p = p
parNomBranchAt (Just _) [] PNNil p = p
parNomBranchAt (Just Zero) (_ : _) (PNCons q _) _ = q
parNomBranchAt (Just (Succ i)) (_ : as) (PNCons _ qs) p = parNomBranchAt (Just i) as qs p

-- | A nominal function step keeps visibility and reduces matchability, multiplicity, and representation heads nominally.
parNomFun ::
    foreach (tm :: TermMode) ->
    ParNom sig m1 m2 ->
    ParNom sig pi1 pi2 ->
    ParNom sig h1 h1' ->
    ParNom sig h2 h2' ->
    ParNom sig a1 a2 ->
    ParNom sig b1 b2 ->
    ParNom sig (funNode tm vis m1 pi1 h1 h2 a1 b1) (funNode tm vis m2 pi2 h1' h2' a2 b2)
parNomFun _ pm ppi ph1 ph2 pa pb =
    PNNode (PNCons PNVisibility (PNCons (PNNom pm) (PNCons (PNNom ppi) (PNCons (PNNom ph1) (PNCons (PNNom ph2) (PNCons pa (PNCons (PNBind pb) PNNil)))))))

-- | A representational function step can change the visibility class and reduces matchability, multiplicity, and representation heads nominally.
parRepFun ::
    foreach (tm :: TermMode) (vis2 :: VisibilityClass) ->
    ParNom sig m1 m2 ->
    ParNom sig pi1 pi2 ->
    ParNom sig h1 h1' ->
    ParNom sig h2 h2' ->
    ParRep sig rt a1 a2 ->
    ParRep sig rt b1 b2 ->
    ParRep sig rt (funNode tm vis1 m1 pi1 h1 h2 a1 b1) (funNode tm vis2 m2 pi2 h1' h2' a2 b2)
parRepFun _ vis2 pm ppi ph1 ph2 pa pb =
    PRNodeSucc (PRCons (PRVisibility (Is vis2)) (PRCons (PRNom pm) (PRCons (PRNom ppi) (PRCons (PRNom ph1) (PRCons (PRNom ph2) (PRCons pa (PRCons (PRBind pb) PRNil)))))))

-- | Nominal reduction preserves the visibility class at every step.
visibilityNomStar :: ParNomStar sig (UVisibility a) u -> UVisibility a :~: u
visibilityNomStar StarRefl = Refl
visibilityNomStar (StarStep PNVisibility rest) = visibilityNomStar rest

-- | Nominally joinable visibility classes are identical.
visibilityJoinNomEq :: JoinNom sig (UVisibility a) (UVisibility b) -> a :~: b
visibilityJoinNomEq (Rew.MkJoin x y) = case visibilityNomStar x of
    Refl -> case visibilityNomStar y of Refl -> Refl

-- | Either visibility class reduces to the visible marker at representational role.
visibilityJoinRep :: JoinRep sig rt (UVisibility a) (UVisibility b)
visibilityJoinRep = Rew.MkJoin (StarStep (PRVisibility (Is VisibleClass)) StarRefl) (StarStep (PRVisibility (Is VisibleClass)) StarRefl)

-- | Reflexive 'ParNom' step on the closed dummy term 'uBullet'.
parNomReflBullet :: ParNom sig (nthU [] Zero) (nthU [] Zero)
parNomReflBullet = parNomRefl (nthU [] Zero)

-- | 'ParNom' on each term of a list.
type ParsNom :: Sig -> List U -> List U -> Type
data ParsNom (sig :: Sig) as bs where
    PNNil :: ParsNom sig [] []
    PNCons :: ParNom sig a b -> ParsNom sig as bs -> ParsNom sig (a : as) (b : bs)

-- | A parallel step of a curried nominal application.
type AppliedNom :: Sig -> U -> List U -> U -> Type
data AppliedNom sig f args target where
    AppliedNom :: forall sig f args. foreach (f' :: U) (args' :: List U) -> ParNom sig f f' -> ParsNom sig args args' -> AppliedNom sig f args (applyTyU f' args')

-- | Recover the head and argument steps at a curried application.
appliedNom :: foreach (f :: U) (args :: List U) -> ParNom sig (applyTyU f args) target -> AppliedNom sig f args target
appliedNom f [] p = case parNomTarget f p of
    Is f' -> AppliedNom f' [] p PNNil
appliedNom f (a : args) p = case appliedNom (UTyApp f a) args p of
    AppliedNom fa bs step rest -> case step of
        PNTyApp pf pa -> case fa of
            UTyApp f' b -> AppliedNom f' (b : bs) pf (PNCons pa rest)

-- | A nominal data head persists and its arguments step nominally.
type NominalSpine :: Sig -> Nat -> List U -> U -> Type
data NominalSpine sig d args target where
    NominalSpine :: forall sig d args target. foreach (args' :: List U) -> uConSpine target :~: IsUConSpine d args' -> ParsNom sig args args' -> NominalSpine sig d args target

nominalSpine :: foreach (u :: U) -> uConSpine u :~: IsUConSpine d args -> ParNom sig u b -> NominalSpine sig d args b
nominalSpine u eq step = case uConSpineVal u eq of
    Is2 d args -> case uConSpineSound u eq of
        Refl -> case appliedNom (UNode Zero d []) args step of
            AppliedNom _ bs (PNNode PNNil) rest -> NominalSpine bs (uConSpineConApp d bs) rest

-- | A selected clause still matches after the arguments and suffix step.
type MatchedStep :: Sig -> List U -> (List U -> Type) -> Type
data MatchedStep sig env proof where
    MatchedStep :: forall sig env proof. foreach (next :: List U) -> proof next -> ParsNom sig env next -> MatchedStep sig env proof

stepFamilyMatch ::
    foreach (p :: FamilyPat) (u :: U) (suffix :: List U) ->
    MatchU p u suf env -> ParNom sig u v -> ParsNom sig suf suffix -> MatchedStep sig env (MatchU p v suffix)
stepFamilyMatch Capture u suffix MatchCapture uv tailStep = case parNomTarget u uv of
    Is v -> MatchedStep (v : suffix) MatchCapture (PNCons uv tailStep)
stepFamilyMatch (Repeat _) _ suffix MatchRepeat _ tailStep =
    MatchedStep suffix MatchRepeat tailStep
stepFamilyMatch (Constructor _ ps) u suffix (MatchCon (Is args) eq matches) uv tailStep = case nominalSpine u eq uv of
    NominalSpine bs target psStep -> case stepFamilyMatches ps args suffix matches psStep tailStep of
        MatchedStep env match step -> MatchedStep env (MatchCon (Is bs) target match) step
stepFamilyMatch (Promoted _ _ _ ps) (UCon (Succ _) _ args) suffix (MatchPromoted matches) (PNCon psStep) tailStep =
    case stepFamilyMatches ps args suffix matches psStep tailStep of
        MatchedStep env match step -> MatchedStep env (MatchPromoted match) step
stepFamilyMatch (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) suffix (MatchPromotedGadt matches) (PNCon psStep) tailStep =
    case stepGadtSlotsMatch ss args suffix matches psStep tailStep of
        MatchedStep env match step -> MatchedStep env (MatchPromotedGadt match) step

stepGadtSlotsMatch ::
    foreach (ss :: List GadtSlotPat) (us :: List U) (suffix :: List U) ->
    MatchGadtSlotsU ss us suf env ->
    ParsNom sig us vs ->
    ParsNom sig suf suffix ->
    MatchedStep sig env (MatchGadtSlotsU ss vs suffix)
stepGadtSlotsMatch [] [] suffix MatchGadtNil PNNil tailStep = MatchedStep suffix MatchGadtNil tailStep
stepGadtSlotsMatch (GSlotEx _ p : ss) (u : us) suffix (MatchGadtEx _ headMatch tailMatch) (PNCons uv rest) tailStep =
    case stepFamilyMatch p u suffix headMatch uv tailStep of
        MatchedStep mid nextHead midStep -> case stepGadtSlotsMatch ss us mid tailMatch rest midStep of
            MatchedStep env nextTail envStep -> MatchedStep env (MatchGadtEx (Is mid) nextHead nextTail) envStep
stepGadtSlotsMatch (GSlotEq _ : ss) (_ : us) suffix (MatchGadtEq tailMatch) (PNCons _ rest) tailStep =
    case stepGadtSlotsMatch ss us suffix tailMatch rest tailStep of
        MatchedStep env nextTail envStep -> MatchedStep env (MatchGadtEq nextTail) envStep
stepGadtSlotsMatch (GSlotField p : ss) (u : us) suffix (MatchGadtField _ headMatch tailMatch) (PNCons uv rest) tailStep =
    case stepFamilyMatch p u suffix headMatch uv tailStep of
        MatchedStep mid nextHead midStep -> case stepGadtSlotsMatch ss us mid tailMatch rest midStep of
            MatchedStep env nextTail envStep -> MatchedStep env (MatchGadtField (Is mid) nextHead nextTail) envStep

stepFamilyMatches ::
    foreach (ps :: List FamilyPat) (us :: List U) (suffix :: List U) ->
    MatchesU ps us suf env -> ParsNom sig us vs -> ParsNom sig suf suffix -> MatchedStep sig env (MatchesU ps vs suffix)
stepFamilyMatches [] [] suffix MatchNil PNNil tailStep = MatchedStep suffix MatchNil tailStep
stepFamilyMatches (p : ps) (u : us) suffix (MatchCons _ headMatch tailMatch) (PNCons uv rest) tailStep =
    case stepFamilyMatch p u suffix headMatch uv tailStep of
        MatchedStep mid nextHead midStep -> case stepFamilyMatches ps us mid tailMatch rest midStep of
            MatchedStep env nextTail envStep -> MatchedStep env (MatchCons (Is mid) nextHead nextTail) envStep

-- | A verified constructor mismatch persists under nominal reduction.
stepFamilyMiss :: foreach (p :: FamilyPat) (u :: U) -> MissU p u -> ParNom sig u v -> MissU p v
stepFamilyMiss (Constructor _ _) u (MissHead _ eq neq) uv = case nominalSpine u eq uv of
    NominalSpine args next _ -> MissHead (Is args) next neq
stepFamilyMiss (Constructor _ ps) u (MissBelow (Is args) eq miss) uv = case nominalSpine u eq uv of
    NominalSpine nextArgs next rest -> MissBelow (Is nextArgs) next (stepFamilyMisses ps args miss rest)
stepFamilyMiss (Promoted _ _ _ _) _ (MissPromotedDecl neq) (PNCon _) = MissPromotedDecl neq
stepFamilyMiss (Promoted _ _ _ _) _ (MissPromotedTag neq) (PNCon _) = MissPromotedTag neq
stepFamilyMiss (Promoted _ _ _ ps) (UCon (Succ _) _ args) (MissPromotedBelow miss) (PNCon psStep) =
    MissPromotedBelow (stepFamilyMisses ps args miss psStep)
stepFamilyMiss (PromotedGadt _ _ _ _) _ (MissPromotedGadtDecl neq) (PNCon _) = MissPromotedGadtDecl neq
stepFamilyMiss (PromotedGadt _ _ _ _) _ (MissPromotedGadtTag neq) (PNCon _) = MissPromotedGadtTag neq
stepFamilyMiss (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) (MissPromotedGadtBelow miss) (PNCon psStep) =
    MissPromotedGadtBelow (stepGadtSlotsMiss ss args miss psStep)

stepGadtSlotsMiss :: foreach (ss :: List GadtSlotPat) (us :: List U) -> MissGadtSlotsU ss us -> ParsNom sig us vs -> MissGadtSlotsU ss vs
stepGadtSlotsMiss (GSlotEx _ p : _) (u : _) (MissGadtExHere miss) (PNCons step _) = MissGadtExHere (stepFamilyMiss p u miss step)
stepGadtSlotsMiss (GSlotField p : _) (u : _) (MissGadtFieldHere miss) (PNCons step _) = MissGadtFieldHere (stepFamilyMiss p u miss step)
stepGadtSlotsMiss (_ : ss) (_ : us) (MissGadtThere miss) (PNCons _ rest) = MissGadtThere (stepGadtSlotsMiss ss us miss rest)

stepFamilyMisses :: foreach (ps :: List FamilyPat) (us :: List U) -> MissesU ps us -> ParsNom sig us vs -> MissesU ps vs
stepFamilyMisses (p : _) (u : _) (MissHere miss) (PNCons step _) = MissHere (stepFamilyMiss p u miss step)
stepFamilyMisses (_ : ps) (_ : us) (MissThere miss) (PNCons _ rest) = MissThere (stepFamilyMisses ps us miss rest)

-- | Shifting all arguments and captures preserves a match.
shiftFamilyMatch :: foreach (c :: Nat) (p :: FamilyPat) (u :: U) -> MatchU p u suf env -> MatchU p (shiftU c u) (shiftUs c suf) (shiftUs c env)
shiftFamilyMatch c Capture _ MatchCapture = MatchCapture
shiftFamilyMatch _ (Repeat _) _ MatchRepeat = MatchRepeat
shiftFamilyMatch c (Constructor _ ps) u (MatchCon (Is as) eq mp) =
    MatchCon (Is (shiftUs c as)) (shiftUConSpine c u eq) (shiftFamilyMatches c ps as mp)
shiftFamilyMatch c (Promoted _ _ _ ps) (UCon (Succ _) _ args) (MatchPromoted matches) =
    MatchPromoted (shiftFamilyMatches c ps args matches)
shiftFamilyMatch c (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) (MatchPromotedGadt matches) =
    MatchPromotedGadt (shiftGadtSlotsMatch c ss args matches)

shiftGadtSlotsMatch ::
    foreach (c :: Nat) (ss :: List GadtSlotPat) (us :: List U) ->
    MatchGadtSlotsU ss us suf env ->
    MatchGadtSlotsU ss (shiftUs c us) (shiftUs c suf) (shiftUs c env)
shiftGadtSlotsMatch _ [] [] MatchGadtNil = MatchGadtNil
shiftGadtSlotsMatch c (GSlotEx _ p : ss) (u : us) (MatchGadtEx (Is mid) m ms) =
    MatchGadtEx (Is (shiftUs c mid)) (shiftFamilyMatch c p u m) (shiftGadtSlotsMatch c ss us ms)
shiftGadtSlotsMatch c (GSlotEq _ : ss) (_ : us) (MatchGadtEq ms) =
    MatchGadtEq (shiftGadtSlotsMatch c ss us ms)
shiftGadtSlotsMatch c (GSlotField p : ss) (u : us) (MatchGadtField (Is mid) m ms) =
    MatchGadtField (Is (shiftUs c mid)) (shiftFamilyMatch c p u m) (shiftGadtSlotsMatch c ss us ms)

shiftFamilyMatches :: foreach (c :: Nat) (ps :: List FamilyPat) (us :: List U) -> MatchesU ps us suf env -> MatchesU ps (shiftUs c us) (shiftUs c suf) (shiftUs c env)
shiftFamilyMatches c [] [] MatchNil = MatchNil
shiftFamilyMatches c (p : ps) (u : us) (MatchCons (Is mid) m ms) =
    MatchCons (Is (shiftUs c mid)) (shiftFamilyMatch c p u m) (shiftFamilyMatches c ps us ms)

shiftFamilyMiss :: foreach (c :: Nat) (p :: FamilyPat) (u :: U) -> MissU p u -> MissU p (shiftU c u)
shiftFamilyMiss c (Constructor _ _) u (MissHead (Is as) eq neq) =
    MissHead (Is (shiftUs c as)) (shiftUConSpine c u eq) neq
shiftFamilyMiss c (Constructor _ ps) u (MissBelow (Is as) eq miss) =
    MissBelow (Is (shiftUs c as)) (shiftUConSpine c u eq) (shiftFamilyMisses c ps as miss)
shiftFamilyMiss _ (Promoted _ _ _ _) _ (MissPromotedDecl neq) = MissPromotedDecl neq
shiftFamilyMiss _ (Promoted _ _ _ _) _ (MissPromotedTag neq) = MissPromotedTag neq
shiftFamilyMiss c (Promoted _ _ _ ps) (UCon (Succ _) _ args) (MissPromotedBelow miss) =
    MissPromotedBelow (shiftFamilyMisses c ps args miss)
shiftFamilyMiss _ (PromotedGadt _ _ _ _) _ (MissPromotedGadtDecl neq) = MissPromotedGadtDecl neq
shiftFamilyMiss _ (PromotedGadt _ _ _ _) _ (MissPromotedGadtTag neq) = MissPromotedGadtTag neq
shiftFamilyMiss c (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) (MissPromotedGadtBelow miss) =
    MissPromotedGadtBelow (shiftGadtSlotsMiss c ss args miss)

shiftGadtSlotsMiss :: foreach (c :: Nat) (ss :: List GadtSlotPat) (us :: List U) -> MissGadtSlotsU ss us -> MissGadtSlotsU ss (shiftUs c us)
shiftGadtSlotsMiss c (GSlotEx _ p : _) (u : _) (MissGadtExHere m) = MissGadtExHere (shiftFamilyMiss c p u m)
shiftGadtSlotsMiss c (GSlotField p : _) (u : _) (MissGadtFieldHere m) = MissGadtFieldHere (shiftFamilyMiss c p u m)
shiftGadtSlotsMiss c (_ : ss) (_ : us) (MissGadtThere m) = MissGadtThere (shiftGadtSlotsMiss c ss us m)

shiftFamilyMisses :: foreach (c :: Nat) (ps :: List FamilyPat) (us :: List U) -> MissesU ps us -> MissesU ps (shiftUs c us)
shiftFamilyMisses c (p : _) (u : _) (MissHere m) = MissHere (shiftFamilyMiss c p u m)
shiftFamilyMisses c (_ : ps) (_ : us) (MissThere m) = MissThere (shiftFamilyMisses c ps us m)

-- | Substituting all arguments and captures preserves a match.
substFamilyMatch :: foreach (c :: Nat) (s :: U) (p :: FamilyPat) (u :: U) -> MatchU p u suf env -> MatchU p (substU c s u) (substUs c s suf) (substUs c s env)
substFamilyMatch c s Capture _ MatchCapture = MatchCapture
substFamilyMatch _ _ (Repeat _) _ MatchRepeat = MatchRepeat
substFamilyMatch c s (Constructor _ ps) u (MatchCon (Is as) eq mp) =
    MatchCon (Is (substUs c s as)) (substUConSpine c s u eq) (substFamilyMatches c s ps as mp)
substFamilyMatch c s (Promoted _ _ _ ps) (UCon (Succ _) _ args) (MatchPromoted matches) =
    MatchPromoted (substFamilyMatches c s ps args matches)
substFamilyMatch c s (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) (MatchPromotedGadt matches) =
    MatchPromotedGadt (substGadtSlotsMatch c s ss args matches)

substGadtSlotsMatch ::
    foreach (c :: Nat) (s :: U) (ss :: List GadtSlotPat) (us :: List U) ->
    MatchGadtSlotsU ss us suf env ->
    MatchGadtSlotsU ss (substUs c s us) (substUs c s suf) (substUs c s env)
substGadtSlotsMatch _ _ [] [] MatchGadtNil = MatchGadtNil
substGadtSlotsMatch c s (GSlotEx _ p : ss) (u : us) (MatchGadtEx (Is mid) m ms) =
    MatchGadtEx (Is (substUs c s mid)) (substFamilyMatch c s p u m) (substGadtSlotsMatch c s ss us ms)
substGadtSlotsMatch c s (GSlotEq _ : ss) (_ : us) (MatchGadtEq ms) =
    MatchGadtEq (substGadtSlotsMatch c s ss us ms)
substGadtSlotsMatch c s (GSlotField p : ss) (u : us) (MatchGadtField (Is mid) m ms) =
    MatchGadtField (Is (substUs c s mid)) (substFamilyMatch c s p u m) (substGadtSlotsMatch c s ss us ms)

substFamilyMatches :: foreach (c :: Nat) (s :: U) (ps :: List FamilyPat) (us :: List U) -> MatchesU ps us suf env -> MatchesU ps (substUs c s us) (substUs c s suf) (substUs c s env)
substFamilyMatches c s [] [] MatchNil = MatchNil
substFamilyMatches c s (p : ps) (u : us) (MatchCons (Is mid) m ms) =
    MatchCons (Is (substUs c s mid)) (substFamilyMatch c s p u m) (substFamilyMatches c s ps us ms)

substFamilyMiss :: foreach (c :: Nat) (s :: U) (p :: FamilyPat) (u :: U) -> MissU p u -> MissU p (substU c s u)
substFamilyMiss c s (Constructor _ _) u (MissHead (Is as) eq neq) =
    MissHead (Is (substUs c s as)) (substUConSpine c s u eq) neq
substFamilyMiss c s (Constructor _ ps) u (MissBelow (Is as) eq miss) =
    MissBelow (Is (substUs c s as)) (substUConSpine c s u eq) (substFamilyMisses c s ps as miss)
substFamilyMiss _ _ (Promoted _ _ _ _) _ (MissPromotedDecl neq) = MissPromotedDecl neq
substFamilyMiss _ _ (Promoted _ _ _ _) _ (MissPromotedTag neq) = MissPromotedTag neq
substFamilyMiss c s (Promoted _ _ _ ps) (UCon (Succ _) _ args) (MissPromotedBelow miss) =
    MissPromotedBelow (substFamilyMisses c s ps args miss)
substFamilyMiss _ _ (PromotedGadt _ _ _ _) _ (MissPromotedGadtDecl neq) = MissPromotedGadtDecl neq
substFamilyMiss _ _ (PromotedGadt _ _ _ _) _ (MissPromotedGadtTag neq) = MissPromotedGadtTag neq
substFamilyMiss c s (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) (MissPromotedGadtBelow miss) =
    MissPromotedGadtBelow (substGadtSlotsMiss c s ss args miss)

substGadtSlotsMiss :: foreach (c :: Nat) (s :: U) (ss :: List GadtSlotPat) (us :: List U) -> MissGadtSlotsU ss us -> MissGadtSlotsU ss (substUs c s us)
substGadtSlotsMiss c s (GSlotEx _ p : _) (u : _) (MissGadtExHere m) = MissGadtExHere (substFamilyMiss c s p u m)
substGadtSlotsMiss c s (GSlotField p : _) (u : _) (MissGadtFieldHere m) = MissGadtFieldHere (substFamilyMiss c s p u m)
substGadtSlotsMiss c s (_ : ss) (_ : us) (MissGadtThere m) = MissGadtThere (substGadtSlotsMiss c s ss us m)

substFamilyMisses :: foreach (c :: Nat) (s :: U) (ps :: List FamilyPat) (us :: List U) -> MissesU ps us -> MissesU ps (substUs c s us)
substFamilyMisses c s (p : _) (u : _) (MissHere m) = MissHere (substFamilyMiss c s p u m)
substFamilyMisses c s (_ : ps) (_ : us) (MissThere m) = MissThere (substFamilyMisses c s ps us m)

-- | Transport priority evidence and the selected capture environment along the arguments.
stepOrdered :: foreach (rules :: List FamilyRule) (us :: List U) -> OrderedMatch rules us rhs env -> ParsNom sig us vs -> MatchedStep sig env (OrderedMatch rules vs rhs)
stepOrdered (MkFamilyRule _ ps _ : _) us (MatchHere m) steps = case stepFamilyMatches ps us [] m steps PNNil of
    MatchedStep env chosen caps -> MatchedStep env (MatchHere chosen) caps
stepOrdered (MkFamilyRule _ ps _ : rs) us (SkipMiss miss chosen) steps = case stepOrdered rs us chosen steps of
    MatchedStep env kept caps -> MatchedStep env (SkipMiss (stepFamilyMisses ps us miss steps) kept) caps

-- | Keep the requested branch index across a context extension.
shiftSelected :: foreach (c :: Nat) (rules :: List FamilyRule) (us :: List U) -> SelectedAt rules i us rhs env -> SelectedAt rules i (shiftUs c us) rhs (shiftUs c env)
shiftSelected c (MkFamilyRule _ ps _ : _) us (AtFirst m) = AtFirst (shiftFamilyMatches c ps us m)
shiftSelected c (MkFamilyRule _ ps _ : rs) us (AtLater m rest) = AtLater (shiftFamilyMisses c ps us m) (shiftSelected c rs us rest)

-- | A substitution preserves evidence for exactly the requested branch.
substSelected :: foreach (c :: Nat) (v :: U) (rules :: List FamilyRule) (us :: List U) -> SelectedAt rules i us rhs env -> SelectedAt rules i (substUs c v us) rhs (substUs c v env)
substSelected c v (MkFamilyRule _ ps _ : _) us (AtFirst m) = AtFirst (substFamilyMatches c v ps us m)
substSelected c v (MkFamilyRule _ ps _ : rs) us (AtLater m rest) = AtLater (substFamilyMisses c v ps us m) (substSelected c v rs us rest)

-- | Scope extension preserves a selected equation.
shiftOrdered :: foreach (c :: Nat) (rules :: List FamilyRule) (us :: List U) -> OrderedMatch rules us rhs env -> OrderedMatch rules (shiftUs c us) rhs (shiftUs c env)
shiftOrdered c (MkFamilyRule _ ps _ : _) us (MatchHere m) = MatchHere (shiftFamilyMatches c ps us m)
shiftOrdered c (MkFamilyRule _ ps _ : rs) us (SkipMiss m chosen) = SkipMiss (shiftFamilyMisses c ps us m) (shiftOrdered c rs us chosen)

-- | A substitution cannot invalidate the exclusion of an earlier equation.
substOrdered :: foreach (c :: Nat) (s :: U) (rules :: List FamilyRule) (us :: List U) -> OrderedMatch rules us rhs env -> OrderedMatch rules (substUs c s us) rhs (substUs c s env)
substOrdered c s (MkFamilyRule _ ps _ : _) us (MatchHere m) = MatchHere (substFamilyMatches c s ps us m)
substOrdered c s (MkFamilyRule _ ps _ : rs) us (SkipMiss m chosen) = SkipMiss (substFamilyMisses c s ps us m) (substOrdered c s rs us chosen)

-- | Inspect a primitive-operation evaluation result with its equality witness.
data MaybePrimView (m :: Maybe PrimLit) where
    MPVNothing :: m :~: Nothing -> MaybePrimView m
    MPVJust :: foreach (x :: PrimLit) -> m :~: Just x -> MaybePrimView m

maybePrimView :: foreach (m :: Maybe PrimLit) -> MaybePrimView m
maybePrimView Nothing = MPVNothing Refl
maybePrimView (Just x) = MPVJust x Refl

-- | The target of a nominal parallel reduction.
parNomTarget :: foreach (a :: U) -> ParNom sig a b -> Is b
parNomTarget a p = case p of
    PNVisibility -> case a of
        UVisibility l -> Is (UVisibility l)
    PNLit -> case a of
        ULit l -> Is (ULit l)
    PNVar -> case a of
        UVar x -> Is (UVar x)
    PNLam pb -> case a of
        ULam b -> case parNomTarget b pb of
            Is b' -> Is (ULam b')
    PNApp pf pa -> case a of
        UApp f x -> case parNomTarget f pf of
            Is f' -> case parNomTarget x pa of
                Is x' -> Is (UApp f' x')
    PNPack pf pa -> case a of
        UPack f x -> case parNomTarget f pf of
            Is f' -> case parNomTarget x pa of
                Is x' -> Is (UPack f' x')
    PNOpen pf pa -> case a of
        UOpen f x -> case parNomTarget f pf of
            Is f' -> case parNomTarget x pa of
                Is x' -> Is (UOpen f' x')
    PNUnpack pw px pb -> case a of
        UOpen (UPack w x) b -> case parNomTarget w pw of
            Is w2 -> case parNomTarget x px of
                Is x2 -> case parNomTarget b pb of
                    Is b2 -> Is (openU w2 x2 b2)
    PNCon ps -> case a of
        UCon d i as -> case parNomTargets as ps of
            Is bs -> Is (UCon d i bs)
    PNNode ps -> case a of
        UNode t d as -> case parNomTargets as ps of
            Is bs -> Is (UNode t d bs)
    PNTyApp pf pa -> case a of
        UTyApp f x -> case parNomTarget f pf of
            Is f' -> case parNomTarget x pa of
                Is x' -> Is (UTyApp f' x')
    PNBind pb -> case a of
        UBind b -> case parNomTarget b pb of
            Is b' -> Is (UBind b')
    PNNom pu -> case a of
        UNom u -> case parNomTarget u pu of
            Is u' -> Is (UNom u')
    PNCase ps palts -> case a of
        UCase s alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets alts palts of
                Is alts' -> Is (UCase s' alts')
    PNIntAdd pa pb -> case a of
        UIntAdd w l r -> case parNomTarget l pa of
            Is l' -> case parNomTarget r pb of Is r' -> Is (UIntAdd w l' r')
    PNIntAddValues -> case a of
        UIntAdd w (ULit (LInt l)) (ULit (LInt r)) -> Is (ULit (LInt (addMachineInt w l r)))
    PNPrimOp1 pa -> case a of
        UPrimOp1 w op x -> case parNomTarget x pa of
            Is x' -> Is (UPrimOp1 w op x')
    PNPrimOp1Val eq -> case a of
        UPrimOp1 w op (ULit l) -> case maybePrimView (evalPrimOp1Lit w op l) of
            MPVJust res Refl -> case eq of Refl -> Is (ULit res)
            MPVNothing Refl -> case eq of {}
    PNPrimOp2 pa pb -> case a of
        UPrimOp2 w op l r -> case parNomTarget l pa of
            Is l' -> case parNomTarget r pb of
                Is r' -> Is (UPrimOp2 w op l' r')
    PNPrimOp2Val eq -> case a of
        UPrimOp2 w op (ULit l1) (ULit l2) -> case maybePrimView (evalPrimOp2Lit w op l1 l2) of
            MPVJust res Refl -> case eq of Refl -> Is (ULit res)
            MPVNothing Refl -> case eq of {}
    PNUSum pa -> case a of
        UUSum tag x -> case parNomTarget x pa of
            Is x' -> Is (UUSum tag x')
    PNCaseUSum ps palts -> case a of
        UCaseUSum s alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets alts palts of
                Is alts' -> Is (UCaseUSum s' alts')
    PNMatchUSum pa palts -> case a of
        UCaseUSum (UUSum tag x) alts -> case parNomTarget x pa of
            Is x' -> case parNomTargets alts palts of
                Is alts' -> Is (UApp (nthU alts' tag) x')
    PNCaseLit ps pa pd -> case a of
        UCaseLit s keys as def -> case parNomTarget s ps of
            Is t -> case parNomTargets as pa of
                Is bs -> case parNomTarget def pd of
                    Is def' -> Is (UCaseLit t keys bs def')
    PNMatchLit pa pd -> case a of
        UCaseLit (ULit l) keys as def -> case parNomTargets as pa of
            Is bs -> case parNomTarget def pd of
                Is def' -> Is (substU Zero (ULit l) (branchAt (findLit l keys) bs def'))
    PNCaseR ps palts -> case a of
        UCaseR s alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets alts palts of
                Is alts' -> Is (UCaseR s' alts')
    PNFamily ps -> case a of
        UFam f as -> case parNomTargets as ps of Is bs -> Is (UFam f bs)
    PNFamilyBeta _ (Is rhs) (Is env2) _ _ _ -> Is (substParamsU env2 (eraseTy rhs))
    PNFix pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> Is (UFix b')
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget b pb of
            Is b' -> case parNomTarget x pa of
                Is x' -> Is (substU Zero x' b')
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> Is (applyU (nthU alts' i) as')
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' ->
                    Is
                        ( UApp
                            (applyU (nthU alts' i) as')
                            (nthU [] Zero)
                        )
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> Is (substU Zero (UFix b') b')

-- | 'parNomTarget' on a list.
parNomTargets :: foreach (as :: List U) -> ParsNom sig as bs -> Is bs
parNomTargets [] PNNil = Is []
parNomTargets (a : as) (PNCons p ps) = case parNomTarget a p of
    Is b -> case parNomTargets as ps of
        Is bs -> Is (b : bs)

-- | Every term reduces to itself under 'ParNom'.
parNomRefl :: foreach (a :: U) -> ParNom sig a a
parNomRefl (UVisibility _) = PNVisibility
parNomRefl (ULit _) = PNLit
parNomRefl (UVar _) = PNVar
parNomRefl (ULam b) = PNLam (parNomRefl b)
parNomRefl (UApp f a) = PNApp (parNomRefl f) (parNomRefl a)
parNomRefl (UPack f a) = PNPack (parNomRefl f) (parNomRefl a)
parNomRefl (UOpen f a) = PNOpen (parNomRefl f) (parNomRefl a)
parNomRefl (UCon _ _ as) = PNCon (parNomRefls as)
parNomRefl (UNode _ _ as) = PNNode (parNomRefls as)
parNomRefl (UTyApp f a) = PNTyApp (parNomRefl f) (parNomRefl a)
parNomRefl (UBind b) = PNBind (parNomRefl b)
parNomRefl (UNom u) = PNNom (parNomRefl u)
parNomRefl (UCase s alts) = PNCase (parNomRefl s) (parNomRefls alts)
parNomRefl (UIntAdd _ a b) = PNIntAdd (parNomRefl a) (parNomRefl b)
parNomRefl (UPrimOp1 _ _ a) = PNPrimOp1 (parNomRefl a)
parNomRefl (UPrimOp2 _ _ a b) = PNPrimOp2 (parNomRefl a) (parNomRefl b)
parNomRefl (UUSum _ a) = PNUSum (parNomRefl a)
parNomRefl (UCaseUSum s alts) = PNCaseUSum (parNomRefl s) (parNomRefls alts)
parNomRefl (UCaseLit s _ as def) = PNCaseLit (parNomRefl s) (parNomRefls as) (parNomRefl def)
parNomRefl (UCaseR s alts) = PNCaseR (parNomRefl s) (parNomRefls alts)
parNomRefl (UFam _ as) = PNFamily (parNomRefls as)
parNomRefl (UFix b) = PNFix (parNomRefl b)

-- | 'parNomRefl' on a list.
parNomRefls :: foreach (as :: List U) -> ParsNom sig as as
parNomRefls [] = PNNil
parNomRefls (a : as) = PNCons (parNomRefl a) (parNomRefls as)

-- | Nominal reductions of a function and its arguments.
parNomApply :: ParNom sig f f' -> ParsNom sig as as' -> ParNom sig (applyU f as) (applyU f' as')
parNomApply pf PNNil = pf
parNomApply pf (PNCons p ps) = parNomApply (PNApp pf p) ps

-- | Nominal reductions of a type constructor head and its curried arguments.
parNomApplyTy :: ParNom sig f f' -> ParsNom sig as as' -> ParNom sig (applyTyU f as) (applyTyU f' as')
parNomApplyTy pf PNNil = pf
parNomApplyTy pf (PNCons p ps) = parNomApplyTy (PNTyApp pf p) ps

-- | Nominal reduction at a position of a list.
parNomNth :: ParsNom sig alts alts' -> foreach (i :: Nat) -> ParNom sig (nthU alts i) (nthU alts' i)
parNomNth PNNil _ = parNomReflBullet
parNomNth (PNCons p _) Zero = p
parNomNth (PNCons _ ps) (Succ i) = parNomNth ps i

-- | Shifting preserves 'ParNom'.
parNomShift :: foreach (c :: Nat) (a :: U) -> ParNom sig a b -> ParNom sig (shiftU c a) (shiftU c b)
parNomShift c a p = case p of
    PNVisibility -> case a of
        UVisibility _ -> PNVisibility
    PNLit -> case a of
        ULit _ -> PNLit
    PNVar -> case a of
        UVar _ -> PNVar
    PNLam pb -> case a of
        ULam b -> PNLam (parNomShift (Succ c) b pb)
    PNApp pf pa -> case a of
        UApp f x -> PNApp (parNomShift c f pf) (parNomShift c x pa)
    PNPack pf pa -> case a of
        UPack f x -> PNPack (parNomShift c f pf) (parNomShift c x pa)
    PNOpen pp pb -> case a of
        UOpen pkg b -> PNOpen (parNomShift c pkg pp) (parNomShift (Succ (Succ c)) b pb)
    PNUnpack pw px pb -> case a of
        UOpen (UPack w x) b -> case parNomTarget w pw of
            Is w2 -> case parNomTarget x px of
                Is x2 -> case parNomTarget b pb of
                    Is b2 -> case shiftOpenU c w2 x2 b2 of
                        Refl -> PNUnpack (parNomShift c w pw) (parNomShift c x px) (parNomShift (Succ (Succ c)) b pb)
    PNCon ps -> case a of
        UCon _ _ as -> PNCon (parNomShifts c as ps)
    PNNode ps -> case a of
        UNode _ _ as -> PNNode (parNomShifts c as ps)
    PNTyApp pf pa -> case a of
        UTyApp f x -> PNTyApp (parNomShift c f pf) (parNomShift c x pa)
    PNBind pb -> case a of
        UBind b -> PNBind (parNomShift (Succ c) b pb)
    PNNom pu -> case a of
        UNom u -> PNNom (parNomShift c u pu)
    PNCase ps palts -> case a of
        UCase s alts -> PNCase (parNomShift c s ps) (parNomShifts c alts palts)
    PNIntAdd pa pb -> case a of
        UIntAdd _ l r -> PNIntAdd (parNomShift c l pa) (parNomShift c r pb)
    PNIntAddValues -> case a of UIntAdd _ (ULit (LInt _)) (ULit (LInt _)) -> PNIntAddValues
    PNPrimOp1 pa -> case a of
        UPrimOp1 _ _ x -> PNPrimOp1 (parNomShift c x pa)
    PNPrimOp1Val eq -> case a of
        UPrimOp1 _ _ (ULit _) -> PNPrimOp1Val eq
    PNPrimOp2 pa pb -> case a of
        UPrimOp2 _ _ l r -> PNPrimOp2 (parNomShift c l pa) (parNomShift c r pb)
    PNPrimOp2Val eq -> case a of
        UPrimOp2 _ _ (ULit _) (ULit _) -> PNPrimOp2Val eq
    PNUSum pa -> case a of
        UUSum _ x -> PNUSum (parNomShift c x pa)
    PNCaseUSum ps palts -> case a of
        UCaseUSum s alts -> PNCaseUSum (parNomShift c s ps) (parNomShifts c alts palts)
    PNMatchUSum pa palts -> case a of
        UCaseUSum (UUSum tag x) alts -> case parNomTargets alts palts of
            Is alts' -> case shiftNthU c alts' tag of
                Refl -> PNMatchUSum (parNomShift c x pa) (parNomShifts c alts palts)
    PNCaseLit ps pa pd -> case a of
        UCaseLit s _ as def -> PNCaseLit (parNomShift c s ps) (parNomShifts (Succ c) as pa) (parNomShift (Succ c) def pd)
    PNMatchLit pa pd -> case a of
        UCaseLit (ULit l) keys as def -> case parNomTargets as pa of
            Is bs -> case parNomTarget def pd of
                Is def' -> case shiftInstU Zero c LEZero (ULit l) (branchAt (findLit l keys) bs def') of
                    Refl -> case shiftBranchAt (Succ c) (findLit l keys) bs def' of
                        Refl -> PNMatchLit (parNomShifts (Succ c) as pa) (parNomShift (Succ c) def pd)
    PNCaseR ps palts -> case a of
        UCaseR s alts -> PNCaseR (parNomShift c s ps) (parNomShifts c alts palts)
    PNFamily ps -> case a of
        UFam _ as -> PNFamily (parNomShifts c as ps)
    PNFamilyBeta (Is rules) (Is rhs) (Is env2) chosen steps chosen2 -> case a of
        UFam _ args -> case parNomTargets args steps of
            Is args2 -> case shiftParamsU c env2 (eraseTy rhs) of
                Refl -> PNFamilyBeta (Is rules) (Is rhs) (Is (shiftUs c env2)) (shiftOrdered c rules args chosen) (parNomShifts c args steps) (shiftOrdered c rules args2 chosen2)
    PNFix pb -> case a of
        UFix b -> PNFix (parNomShift (Succ c) b pb)
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget b pb of
            Is b' -> case parNomTarget x pa of
                Is x' -> case shiftInstU Zero c LEZero x' b' of
                    Refl -> PNBeta (parNomShift (Succ c) b pb) (parNomShift c x pa)
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatch (parNomShifts c as pas) (parNomShifts c alts palts)
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatchR (parNomShifts c as pas) (parNomShifts c alts palts)
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> case shiftInstU Zero c LEZero (UFix b') b' of
                Refl -> PNUnroll (parNomShift (Succ c) b pb)

-- | 'parNomShift' on a list.
parNomShifts :: foreach (c :: Nat) (as :: List U) -> ParsNom sig as bs -> ParsNom sig (shiftUs c as) (shiftUs c bs)
parNomShifts _ [] PNNil = PNNil
parNomShifts c (a : as) (PNCons p ps) = PNCons (parNomShift c a p) (parNomShifts c as ps)

-- | Parallel substitution for 'ParNom'.
parNomSubst :: foreach (c :: Nat) (s :: U) -> ParNom sig s s' -> foreach (a :: U) -> ParNom sig a a' -> ParNom sig (substU c s a) (substU c s' a')
parNomSubst c s ps a p = case p of
    PNVisibility -> case a of
        UVisibility _ -> PNVisibility
    PNLit -> case a of
        ULit _ -> PNLit
    PNVar -> case a of
        UVar x -> parNomVar s ps (thick c x)
    PNLam pb -> case a of
        ULam b -> PNLam (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PNApp pf pa -> case a of
        UApp f x -> PNApp (parNomSubst c s ps f pf) (parNomSubst c s ps x pa)
    PNPack pf pa -> case a of
        UPack f x -> PNPack (parNomSubst c s ps f pf) (parNomSubst c s ps x pa)
    PNOpen pp pb -> case a of
        UOpen pkg b -> PNOpen (parNomSubst c s ps pkg pp) (parNomSubstUnderTwo c s ps b pb)
    PNUnpack pw px pb -> case a of
        UOpen (UPack w x) b -> case parNomTarget s ps of
            Is s2 -> case parNomTarget w pw of
                Is w2 -> case parNomTarget x px of
                    Is x2 -> case parNomTarget b pb of
                        Is b2 -> case substOpenU c s2 w2 x2 b2 of
                            Refl -> PNUnpack (parNomSubst c s ps w pw) (parNomSubst c s ps x px) (parNomSubstUnderTwo c s ps b pb)
    PNCon pas -> case a of
        UCon _ _ as -> PNCon (parNomSubsts c s ps as pas)
    PNNode pas -> case a of
        UNode _ _ as -> PNNode (parNomSubsts c s ps as pas)
    PNTyApp pf pa -> case a of
        UTyApp f x -> PNTyApp (parNomSubst c s ps f pf) (parNomSubst c s ps x pa)
    PNBind pb -> case a of
        UBind b -> PNBind (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PNNom pu -> case a of
        UNom u -> PNNom (parNomSubst c s ps u pu)
    PNCase p0 palts -> case a of
        UCase s0 alts -> PNCase (parNomSubst c s ps s0 p0) (parNomSubsts c s ps alts palts)
    PNIntAdd pl pr -> case a of
        UIntAdd _ l r -> PNIntAdd (parNomSubst c s ps l pl) (parNomSubst c s ps r pr)
    PNIntAddValues -> case a of UIntAdd _ (ULit (LInt _)) (ULit (LInt _)) -> PNIntAddValues
    PNPrimOp1 pa -> case a of
        UPrimOp1 _ _ x -> PNPrimOp1 (parNomSubst c s ps x pa)
    PNPrimOp1Val eq -> case a of
        UPrimOp1 _ _ (ULit _) -> PNPrimOp1Val eq
    PNPrimOp2 pl pr -> case a of
        UPrimOp2 _ _ l r -> PNPrimOp2 (parNomSubst c s ps l pl) (parNomSubst c s ps r pr)
    PNPrimOp2Val eq -> case a of
        UPrimOp2 _ _ (ULit _) (ULit _) -> PNPrimOp2Val eq
    PNUSum pa -> case a of
        UUSum _ x -> PNUSum (parNomSubst c s ps x pa)
    PNCaseUSum p0 palts -> case a of
        UCaseUSum s0 alts -> PNCaseUSum (parNomSubst c s ps s0 p0) (parNomSubsts c s ps alts palts)
    PNMatchUSum pa palts -> case a of
        UCaseUSum (UUSum tag x) alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets alts palts of
                Is alts' -> case substNthU c s' alts' tag of
                    Refl -> PNMatchUSum (parNomSubst c s ps x pa) (parNomSubsts c s ps alts palts)
    PNCaseLit p0 pa pd -> case a of
        UCaseLit e _ as def ->
            let ps' = parNomShift Zero s ps
             in PNCaseLit (parNomSubst c s ps e p0) (parNomSubsts (Succ c) (shiftU Zero s) ps' as pa) (parNomSubst (Succ c) (shiftU Zero s) ps' def pd)
    PNMatchLit pa pd -> case a of
        UCaseLit (ULit l) keys as def -> case parNomTarget s ps of
            Is s' -> case parNomTargets as pa of
                Is bs -> case parNomTarget def pd of
                    Is def' -> case substSubstU Zero c LEZero s' (ULit l) (branchAt (findLit l keys) bs def') of
                        Refl -> case substBranchAt (Succ c) (shiftU Zero s') (findLit l keys) bs def' of
                            Refl ->
                                let ps' = parNomShift Zero s ps
                                 in PNMatchLit (parNomSubsts (Succ c) (shiftU Zero s) ps' as pa) (parNomSubst (Succ c) (shiftU Zero s) ps' def pd)
    PNCaseR p0 palts -> case a of
        UCaseR s0 alts -> PNCaseR (parNomSubst c s ps s0 p0) (parNomSubsts c s ps alts palts)
    PNFamily steps -> case a of
        UFam _ as -> PNFamily (parNomSubsts c s ps as steps)
    PNFamilyBeta (Is rules) (Is rhs) (Is env2) chosen steps chosen2 -> case a of
        UFam _ args -> case parNomTarget s ps of
            Is s2 -> case parNomTargets args steps of
                Is args2 -> case substSubstParamsU c s2 env2 (eraseTy rhs) of
                    Refl -> PNFamilyBeta (Is rules) (Is rhs) (Is (substUs c s2 env2)) (substOrdered c s rules args chosen) (parNomSubsts c s ps args steps) (substOrdered c s2 rules args2 chosen2)
    PNFix pb -> case a of
        UFix b -> PNFix (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget s ps of
            Is s' -> case parNomTarget b pb of
                Is b' -> case parNomTarget x pa of
                    Is x' -> case substSubstU Zero c LEZero s' x' b' of
                        Refl -> PNBeta (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb) (parNomSubst c s ps x pa)
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets as pas of
                Is as' -> case parNomTargets alts palts of
                    Is alts' -> case substApplyU c s' (nthU alts' i) as' of
                        Refl -> case substNthU c s' alts' i of
                            Refl -> PNMatch (parNomSubsts c s ps as pas) (parNomSubsts c s ps alts palts)
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTarget s ps of
            Is s' -> case parNomTargets as pas of
                Is as' -> case parNomTargets alts palts of
                    Is alts' -> case substApplyU c s' (nthU alts' i) as' of
                        Refl -> case substNthU c s' alts' i of
                            Refl -> PNMatchR (parNomSubsts c s ps as pas) (parNomSubsts c s ps alts palts)
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget s ps of
            Is s' -> case parNomTarget b pb of
                Is b' -> case substSubstU Zero c LEZero s' (UFix b') b' of
                    Refl -> PNUnroll (parNomSubst (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)

-- | The variable case of 'parNomSubst'.
parNomVar :: foreach (s :: U) -> ParNom sig s s' -> foreach (m :: Maybe Nat) -> ParNom sig (substVarU s m) (substVarU s' m)
parNomVar _ ps Nothing = ps
parNomVar _ _ (Just _) = PNVar

-- | 'parNomSubst' on a list.
parNomSubsts :: foreach (c :: Nat) (s :: U) -> ParNom sig s s' -> foreach (as :: List U) -> ParsNom sig as as' -> ParsNom sig (substUs c s as) (substUs c s' as')
parNomSubsts _ _ _ [] PNNil = PNNil
parNomSubsts c s ps (a : as) (PNCons p pas) = PNCons (parNomSubst c s ps a p) (parNomSubsts c s ps as pas)

-- | Substitute a parallel reduct under the witness and payload binders.
parNomSubstUnderTwo ::
    foreach (c :: Nat) (s :: U) ->
    ParNom sig s t ->
    foreach (b :: U) ->
    ParNom sig b b2 ->
    ParNom sig (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero t)) b2)
parNomSubstUnderTwo c s ps b pb =
    parNomSubst (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) (parNomShift Zero (shiftU Zero s) (parNomShift Zero s ps)) b pb

-- | Nominal parallel reductions of parameter arguments lift through 'substParamsU'.
parNomSubstParamsU ::
    foreach (as :: List U) ->
    ParsNom sig as bs ->
    foreach (u :: U) ->
    ParNom sig (substParamsU as u) (substParamsU bs u)
parNomSubstParamsU _ _ (UVisibility _) = PNVisibility
parNomSubstParamsU _ _ (ULit _) = PNLit
parNomSubstParamsU _ pas (UVar x) = parNomNth pas x
parNomSubstParamsU as pas (ULam b) = PNLam (parNomSubstParamsU (UVar Zero : shiftUs Zero as) (PNCons PNVar (parNomShifts Zero as pas)) b)
parNomSubstParamsU as pas (UApp f a) = PNApp (parNomSubstParamsU as pas f) (parNomSubstParamsU as pas a)
parNomSubstParamsU as pas (UPack f a) = PNPack (parNomSubstParamsU as pas f) (parNomSubstParamsU as pas a)
parNomSubstParamsU as pas (UOpen pkg b) =
    let bs = UVar Zero : shiftUs Zero as
        pbs = PNCons PNVar (parNomShifts Zero as pas)
     in PNOpen (parNomSubstParamsU as pas pkg) (parNomSubstParamsU (UVar Zero : shiftUs Zero bs) (PNCons PNVar (parNomShifts Zero bs pbs)) b)
parNomSubstParamsU as pas (UCon _ _ us) = PNCon (parNomSubstParamsUs as pas us)
parNomSubstParamsU as pas (UNode _ _ us) = PNNode (parNomSubstParamsUs as pas us)
parNomSubstParamsU as pas (UTyApp f a) = PNTyApp (parNomSubstParamsU as pas f) (parNomSubstParamsU as pas a)
parNomSubstParamsU as pas (UBind b) = PNBind (parNomSubstParamsU (UVar Zero : shiftUs Zero as) (PNCons PNVar (parNomShifts Zero as pas)) b)
parNomSubstParamsU as pas (UNom u) = PNNom (parNomSubstParamsU as pas u)
parNomSubstParamsU as pas (UCase s alts) = PNCase (parNomSubstParamsU as pas s) (parNomSubstParamsUs as pas alts)
parNomSubstParamsU as pas (UIntAdd _ a b) =
    PNIntAdd (parNomSubstParamsU as pas a) (parNomSubstParamsU as pas b)
parNomSubstParamsU as pas (UPrimOp1 _ _ a) =
    PNPrimOp1 (parNomSubstParamsU as pas a)
parNomSubstParamsU as pas (UPrimOp2 _ _ a b) =
    PNPrimOp2 (parNomSubstParamsU as pas a) (parNomSubstParamsU as pas b)
parNomSubstParamsU as pas (UUSum _ a) =
    PNUSum (parNomSubstParamsU as pas a)
parNomSubstParamsU as pas (UCaseUSum s alts) =
    PNCaseUSum (parNomSubstParamsU as pas s) (parNomSubstParamsUs as pas alts)
parNomSubstParamsU as pas (UCaseLit e _ arms def) =
    let bs = UVar Zero : shiftUs Zero as
        pbs = PNCons PNVar (parNomShifts Zero as pas)
     in PNCaseLit (parNomSubstParamsU as pas e) (parNomSubstParamsUs bs pbs arms) (parNomSubstParamsU bs pbs def)
parNomSubstParamsU as pas (UCaseR s alts) = PNCaseR (parNomSubstParamsU as pas s) (parNomSubstParamsUs as pas alts)
parNomSubstParamsU as pas (UFam _ args) = PNFamily (parNomSubstParamsUs as pas args)
parNomSubstParamsU as pas (UFix b) = PNFix (parNomSubstParamsU (UVar Zero : shiftUs Zero as) (PNCons PNVar (parNomShifts Zero as pas)) b)

-- | 'parNomSubstParamsU' on a list.
parNomSubstParamsUs ::
    foreach (as :: List U) ->
    ParsNom sig as bs ->
    foreach (us :: List U) ->
    ParsNom sig (substParamsUs as us) (substParamsUs bs us)
parNomSubstParamsUs _ _ [] = PNNil
parNomSubstParamsUs as pas (u : us) = PNCons (parNomSubstParamsU as pas u) (parNomSubstParamsUs as pas us)

-- | Triangle property for 'ParNom'.
triangleNom :: foreach (sig :: Sig) -> foreach (a :: U) -> ParNom sig a b -> ParNom sig b (devNom sig a)
triangleNom sig (UVisibility _) PNVisibility = PNVisibility
triangleNom sig (ULit _) PNLit = PNLit
triangleNom sig (UVar _) PNVar = PNVar
triangleNom sig (ULam b) (PNLam p) = PNLam (triangleNom sig b p)
triangleNom sig (UApp f a) p = triangleNomApp sig f a p
triangleNom sig (UPack w x) (PNPack pw px) = PNPack (triangleNom sig w pw) (triangleNom sig x px)
triangleNom sig (UOpen pkg body) p = triangleNomOpen sig pkg body p
triangleNom sig (UCon _ _ as) (PNCon ps) = PNCon (trianglesNom sig as ps)
triangleNom sig (UNode _ _ as) (PNNode ps) = PNNode (trianglesNom sig as ps)
triangleNom sig (UTyApp f a) (PNTyApp pf pa) = PNTyApp (triangleNom sig f pf) (triangleNom sig a pa)
triangleNom sig (UBind b) (PNBind p) = PNBind (triangleNom sig b p)
triangleNom sig (UNom u) (PNNom p) = PNNom (triangleNom sig u p)
triangleNom sig (UCase s alts) p = triangleNomCase sig s alts p
triangleNom sig (UIntAdd _ a b) (PNIntAdd pa pb) = case intSource a of
    SourceOther Refl -> PNIntAdd (triangleNom sig a pa) (triangleNom sig b pb)
    SourceInt -> case intSource b of
        SourceOther Refl -> PNIntAdd (triangleNom sig a pa) (triangleNom sig b pb)
        SourceInt -> case pa of PNLit -> case pb of PNLit -> PNIntAddValues
triangleNom _ (UIntAdd _ (ULit (LInt _)) (ULit (LInt _))) PNIntAddValues = PNLit
triangleNom sig (UPrimOp1 w op a) (PNPrimOp1 pa) = case litSource a of
    SourceNotLit Refl -> PNPrimOp1 (triangleNom sig a pa)
    SourceLit -> case a of
        ULit l -> case pa of
            PNLit -> case maybePrimView (evalPrimOp1Lit w op l) of
                MPVNothing Refl -> PNPrimOp1 PNLit
                MPVJust _ Refl -> PNPrimOp1Val Refl
triangleNom _ (UPrimOp1 _ _ (ULit _)) (PNPrimOp1Val eq) = case eq of
    Refl -> PNLit
triangleNom sig (UPrimOp2 w op a b) (PNPrimOp2 pa pb) = case litSource a of
    SourceNotLit Refl -> PNPrimOp2 (triangleNom sig a pa) (triangleNom sig b pb)
    SourceLit -> case litSource b of
        SourceNotLit Refl -> PNPrimOp2 (triangleNom sig a pa) (triangleNom sig b pb)
        SourceLit -> case a of
            ULit l1 -> case b of
                ULit l2 -> case pa of
                    PNLit -> case pb of
                        PNLit -> case maybePrimView (evalPrimOp2Lit w op l1 l2) of
                            MPVNothing Refl -> PNPrimOp2 PNLit PNLit
                            MPVJust _ Refl -> PNPrimOp2Val Refl
triangleNom _ (UPrimOp2 _ _ (ULit _) (ULit _)) (PNPrimOp2Val eq) = case eq of
    Refl -> PNLit
triangleNom sig (UUSum _ a) (PNUSum pa) = PNUSum (triangleNom sig a pa)
triangleNom sig (UCaseUSum s alts) p = triangleNomCaseUSum sig s alts p
triangleNom sig (UCaseLit e keys arms def) p = triangleNomCaseLit sig e keys arms def p
triangleNom sig (UCaseR s alts) p = triangleNomCaseR sig s alts p
triangleNom sig (UFam f args) (PNFamily steps) = case developAtLaw sig f args (devsNom sig args) of
    Refl -> case selectBranch (familyRules sig f) args of
        Waiting -> PNFamily (trianglesNom sig args steps)
        Chosen (Is rhs) _ chosen -> case stepOrdered (familyRules sig f) args chosen steps of
            MatchedStep _ chosen2 _ -> case parNomTargets args steps of
                Is args2 -> case stepOrdered (familyRules sig f) args2 chosen2 (trianglesNom sig args steps) of
                    MatchedStep env3 chosen3 _ -> case reflectBranch (familyRules sig f) (devsNom sig args) chosen3 of
                        Refl -> PNFamilyBeta (Is (familyRules sig f)) (Is rhs) (Is env3) chosen2 (trianglesNom sig args steps) chosen3
triangleNom sig (UFam f args) (PNFamilyBeta _ (Is rhs) (Is env2) chosen steps chosen2) = case developAtLaw sig f args (devsNom sig args) of
    Refl -> case reflectBranch (familyRules sig f) args chosen of
        Refl -> case parNomTargets args steps of
            Is args2 -> case stepOrdered (familyRules sig f) args2 chosen2 (trianglesNom sig args steps) of
                MatchedStep _ end captures -> case reflectBranch (familyRules sig f) (devsNom sig args) end of
                    Refl -> parNomSubstParamsU env2 captures (eraseTy rhs)
triangleNom sig (UFix b) (PNFix p) = PNUnroll (triangleNom sig b p)
triangleNom sig (UFix b) (PNUnroll p) = case parNomTarget b p of
    Is b' -> parNomSubst Zero (UFix b') (PNFix (triangleNom sig b p)) b' (triangleNom sig b p)

-- | Both opening a visible package and reducing its fields reach the complete development.
triangleNomOpen :: foreach (sig :: Sig) (pkg :: U) (body :: U) -> ParNom sig (UOpen pkg body) target -> ParNom sig target (devNom sig (UOpen pkg body))
triangleNomOpen sig (UPack w x) body (PNOpen (PNPack pw px) pb) = PNUnpack (triangleNom sig w pw) (triangleNom sig x px) (triangleNom sig body pb)
triangleNomOpen sig (UPack w x) body (PNUnpack pw px pb) = case parNomTarget w pw of
    Is w2 -> case parNomTarget x px of
        Is x2 -> case parNomTarget body pb of
            Is b2 ->
                parNomSubst
                    Zero
                    x2
                    (triangleNom sig x px)
                    (substU (Succ Zero) (shiftU Zero w2) b2)
                    (parNomSubst (Succ Zero) (shiftU Zero w2) (parNomShift Zero w2 (triangleNom sig w pw)) b2 (triangleNom sig body pb))
triangleNomOpen sig (ULam b) body (PNOpen pp pb) = PNOpen (triangleNom sig (ULam b) pp) (triangleNom sig body pb)
triangleNomOpen sig (UVisibility l) body (PNOpen pp pb) = PNOpen (triangleNom sig (UVisibility l) pp) (triangleNom sig body pb)
triangleNomOpen sig (ULit l) body (PNOpen pp pb) = PNOpen (triangleNom sig (ULit l) pp) (triangleNom sig body pb)
triangleNomOpen sig (UVar x) body (PNOpen pp pb) = PNOpen (triangleNom sig (UVar x) pp) (triangleNom sig body pb)
triangleNomOpen sig (UOpen g h) body (PNOpen pp pb) = PNOpen (triangleNom sig (UOpen g h) pp) (triangleNom sig body pb)
triangleNomOpen sig (UApp g h) body (PNOpen pp pb) = PNOpen (triangleNom sig (UApp g h) pp) (triangleNom sig body pb)
triangleNomOpen sig (UCon d i as) body (PNOpen pp pb) = PNOpen (triangleNom sig (UCon d i as) pp) (triangleNom sig body pb)
triangleNomOpen sig (UNode t d as) body (PNOpen pp pb) = PNOpen (triangleNom sig (UNode t d as) pp) (triangleNom sig body pb)
triangleNomOpen sig (UTyApp g h) body (PNOpen pp pb) = PNOpen (triangleNom sig (UTyApp g h) pp) (triangleNom sig body pb)
triangleNomOpen sig (UBind b) body (PNOpen pp pb) = PNOpen (triangleNom sig (UBind b) pp) (triangleNom sig body pb)
triangleNomOpen sig (UNom u) body (PNOpen pp pb) = PNOpen (triangleNom sig (UNom u) pp) (triangleNom sig body pb)
triangleNomOpen sig (UCase s alts) body (PNOpen pp pb) = PNOpen (triangleNom sig (UCase s alts) pp) (triangleNom sig body pb)
triangleNomOpen sig (UIntAdd w l r) body (PNOpen pp pb) = PNOpen (triangleNom sig (UIntAdd w l r) pp) (triangleNom sig body pb)
triangleNomOpen sig (UPrimOp1 w op x) body (PNOpen pp pb) = PNOpen (triangleNom sig (UPrimOp1 w op x) pp) (triangleNom sig body pb)
triangleNomOpen sig (UPrimOp2 w op l r) body (PNOpen pp pb) = PNOpen (triangleNom sig (UPrimOp2 w op l r) pp) (triangleNom sig body pb)
triangleNomOpen sig (UUSum tag x) body (PNOpen pp pb) = PNOpen (triangleNom sig (UUSum tag x) pp) (triangleNom sig body pb)
triangleNomOpen sig (UCaseUSum s alts) body (PNOpen pp pb) = PNOpen (triangleNom sig (UCaseUSum s alts) pp) (triangleNom sig body pb)
triangleNomOpen sig (UCaseLit s alts ks df) body (PNOpen pp pb) = PNOpen (triangleNom sig (UCaseLit s alts ks df) pp) (triangleNom sig body pb)
triangleNomOpen sig (UCaseR s alts) body (PNOpen pp pb) = PNOpen (triangleNom sig (UCaseR s alts) pp) (triangleNom sig body pb)
triangleNomOpen sig (UFam f us) body (PNOpen pp pb) = PNOpen (triangleNom sig (UFam f us) pp) (triangleNom sig body pb)
triangleNomOpen sig (UFix b) body (PNOpen pp pb) = PNOpen (triangleNom sig (UFix b) pp) (triangleNom sig body pb)

-- | 'triangleNom' for an application (one equation per head; see repros/DepMatchApp.hs).
triangleNomApp :: foreach (sig :: Sig) -> foreach (f :: U) (a :: U) -> ParNom sig (UApp f a) b -> ParNom sig b (devNom sig (UApp f a))
triangleNomApp sig (ULam b) a (PNApp pf pa) = case pf of
    PNLam pb -> PNBeta (triangleNom sig b pb) (triangleNom sig a pa)
triangleNomApp sig (ULam b) a (PNBeta pb pa) = case parNomTarget a pa of
    Is a' -> case parNomTarget b pb of
        Is b' -> parNomSubst Zero a' (triangleNom sig a pa) b' (triangleNom sig b pb)
triangleNomApp sig (UVisibility l) a (PNApp pf pa) = PNApp (triangleNom sig (UVisibility l) pf) (triangleNom sig a pa)
triangleNomApp sig (ULit l) a (PNApp pf pa) = PNApp (triangleNom sig (ULit l) pf) (triangleNom sig a pa)
triangleNomApp sig (UVar x) a (PNApp pf pa) = PNApp (triangleNom sig (UVar x) pf) (triangleNom sig a pa)
triangleNomApp sig (UApp g h) a (PNApp pf pa) = PNApp (triangleNom sig (UApp g h) pf) (triangleNom sig a pa)
triangleNomApp sig (UPack g h) a (PNApp pf pa) = PNApp (triangleNom sig (UPack g h) pf) (triangleNom sig a pa)
triangleNomApp sig (UOpen g h) a (PNApp pf pa) = PNApp (triangleNom sig (UOpen g h) pf) (triangleNom sig a pa)
triangleNomApp sig (UCon d i as) a (PNApp pf pa) = PNApp (triangleNom sig (UCon d i as) pf) (triangleNom sig a pa)
triangleNomApp sig (UNode t d as) a (PNApp pf pa) = PNApp (triangleNom sig (UNode t d as) pf) (triangleNom sig a pa)
triangleNomApp sig (UTyApp g h) a (PNApp pf pa) = PNApp (triangleNom sig (UTyApp g h) pf) (triangleNom sig a pa)
triangleNomApp sig (UBind b) a (PNApp pf pa) = PNApp (triangleNom sig (UBind b) pf) (triangleNom sig a pa)
triangleNomApp sig (UNom u) a (PNApp pf pa) = PNApp (triangleNom sig (UNom u) pf) (triangleNom sig a pa)
triangleNomApp sig (UCase s alts) a (PNApp pf pa) = PNApp (triangleNom sig (UCase s alts) pf) (triangleNom sig a pa)
triangleNomApp sig (UIntAdd w l r) a (PNApp pf pa) = PNApp (triangleNom sig (UIntAdd w l r) pf) (triangleNom sig a pa)
triangleNomApp sig (UPrimOp1 w op x) a (PNApp pf pa) = PNApp (triangleNom sig (UPrimOp1 w op x) pf) (triangleNom sig a pa)
triangleNomApp sig (UPrimOp2 w op l r) a (PNApp pf pa) = PNApp (triangleNom sig (UPrimOp2 w op l r) pf) (triangleNom sig a pa)
triangleNomApp sig (UUSum tag x) a (PNApp pf pa) = PNApp (triangleNom sig (UUSum tag x) pf) (triangleNom sig a pa)
triangleNomApp sig (UCaseUSum s alts) a (PNApp pf pa) = PNApp (triangleNom sig (UCaseUSum s alts) pf) (triangleNom sig a pa)
triangleNomApp sig (UCaseLit s alts ks df) a (PNApp pf pa) = PNApp (triangleNom sig (UCaseLit s alts ks df) pf) (triangleNom sig a pa)
triangleNomApp sig (UCaseR s alts) a (PNApp pf pa) = PNApp (triangleNom sig (UCaseR s alts) pf) (triangleNom sig a pa)
triangleNomApp sig (UFam f us) a (PNApp pf pa) = PNApp (triangleNom sig (UFam f us) pf) (triangleNom sig a pa)
triangleNomApp sig (UFix b) a (PNApp pf pa) = PNApp (triangleNom sig (UFix b) pf) (triangleNom sig a pa)

-- | 'triangleNom' for a match.
triangleNomCase :: foreach (sig :: Sig) -> foreach (s :: U) (alts :: List U) -> ParNom sig (UCase s alts) b -> ParNom sig b (devNom sig (UCase s alts))
triangleNomCase sig (UCon _ i as) alts (PNCase ps palts) = case ps of
    PNCon pas -> PNMatch (trianglesNom sig as pas) (trianglesNom sig alts palts)
triangleNomCase sig (UCon _ i as) alts (PNMatch pas palts) = parNomApply (parNomNth (trianglesNom sig alts palts) i) (trianglesNom sig as pas)
triangleNomCase sig (UVisibility l) alts (PNCase ps palts) = PNCase (triangleNom sig (UVisibility l) ps) (trianglesNom sig alts palts)
triangleNomCase sig (ULit l) alts (PNCase ps palts) = PNCase (triangleNom sig (ULit l) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UVar x) alts (PNCase ps palts) = PNCase (triangleNom sig (UVar x) ps) (trianglesNom sig alts palts)
triangleNomCase sig (ULam b) alts (PNCase ps palts) = PNCase (triangleNom sig (ULam b) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UApp f a) alts (PNCase ps palts) = PNCase (triangleNom sig (UApp f a) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UPack f a) alts (PNCase ps palts) = PNCase (triangleNom sig (UPack f a) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UOpen f a) alts (PNCase ps palts) = PNCase (triangleNom sig (UOpen f a) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UNode t d as) alts (PNCase ps palts) = PNCase (triangleNom sig (UNode t d as) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UTyApp f a) alts (PNCase ps palts) = PNCase (triangleNom sig (UTyApp f a) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UBind b) alts (PNCase ps palts) = PNCase (triangleNom sig (UBind b) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UNom u) alts (PNCase ps palts) = PNCase (triangleNom sig (UNom u) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UCase s0 alts0) alts (PNCase ps palts) = PNCase (triangleNom sig (UCase s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UIntAdd w l r) alts (PNCase ps palts) = PNCase (triangleNom sig (UIntAdd w l r) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UPrimOp1 w op x) alts (PNCase ps palts) = PNCase (triangleNom sig (UPrimOp1 w op x) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UPrimOp2 w op l r) alts (PNCase ps palts) = PNCase (triangleNom sig (UPrimOp2 w op l r) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UUSum tag x) alts (PNCase ps palts) = PNCase (triangleNom sig (UUSum tag x) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UCaseUSum s0 alts0) alts (PNCase ps palts) = PNCase (triangleNom sig (UCaseUSum s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UCaseLit s0 alts0 ks df) alts (PNCase ps palts) = PNCase (triangleNom sig (UCaseLit s0 alts0 ks df) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UCaseR s0 alts0) alts (PNCase ps palts) = PNCase (triangleNom sig (UCaseR s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UFam f us) alts (PNCase ps palts) = PNCase (triangleNom sig (UFam f us) ps) (trianglesNom sig alts palts)
triangleNomCase sig (UFix b) alts (PNCase ps palts) = PNCase (triangleNom sig (UFix b) ps) (trianglesNom sig alts palts)

-- | Each parallel reduct of a literal case reaches its complete development.
triangleNomCaseLit ::
    foreach (sig :: Sig) ->
    foreach (e :: U) (keys :: List PrimLit) (arms :: List U) (def :: U) ->
    ParNom sig (UCaseLit e keys arms def) b -> ParNom sig b (devNom sig (UCaseLit e keys arms def))
triangleNomCaseLit sig (UVisibility v) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UVisibility v) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (ULit l) _ arms def (PNCaseLit PNLit pa pd) = PNMatchLit (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (ULit l) keys arms def (PNMatchLit pa pd) = case parNomTargets arms pa of
    Is arms' -> case parNomTarget def pd of
        Is def' ->
            parNomSubst
                Zero
                (ULit l)
                PNLit
                (branchAt (findLit l keys) arms' def')
                (parNomBranchAt (findLit l keys) arms' (trianglesNom sig arms pa) (triangleNom sig def pd))
triangleNomCaseLit sig (UVar x) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UVar x) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (ULam b) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (ULam b) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UApp f a) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UApp f a) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UPack f a) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UPack f a) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UOpen f a) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UOpen f a) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UCon d i as) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UCon d i as) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UNode t d as) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UNode t d as) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UTyApp f a) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UTyApp f a) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UBind b) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UBind b) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UNom u) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UNom u) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UCase s as) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UCase s as) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UCaseR s as) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UCaseR s as) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UIntAdd w l r) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UIntAdd w l r) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UPrimOp1 w op x) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UPrimOp1 w op x) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UPrimOp2 w op l r) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UPrimOp2 w op l r) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UUSum tag x) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UUSum tag x) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UCaseUSum s as) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UCaseUSum s as) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UCaseLit s ks as df) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UCaseLit s ks as df) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UFam f us) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UFam f us) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)
triangleNomCaseLit sig (UFix b) _ arms def (PNCaseLit pe pa pd) = PNCaseLit (triangleNom sig (UFix b) pe) (trianglesNom sig arms pa) (triangleNom sig def pd)

-- | 'triangleNom' for a retained match.
triangleNomCaseR :: foreach (sig :: Sig) -> foreach (s :: U) (alts :: List U) -> ParNom sig (UCaseR s alts) b -> ParNom sig b (devNom sig (UCaseR s alts))
triangleNomCaseR sig (UCon _ i as) alts (PNCaseR ps palts) = case ps of
    PNCon pas -> PNMatchR (trianglesNom sig as pas) (trianglesNom sig alts palts)
triangleNomCaseR sig (UCon _ i as) alts (PNMatchR pas palts) = PNApp (parNomApply (parNomNth (trianglesNom sig alts palts) i) (trianglesNom sig as pas)) parNomReflBullet
triangleNomCaseR sig (UVisibility l) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UVisibility l) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (ULit l) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (ULit l) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UVar x) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UVar x) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (ULam b) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (ULam b) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UApp f a) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UApp f a) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UPack f a) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UPack f a) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UOpen f a) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UOpen f a) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UNode t d as) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UNode t d as) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UTyApp f a) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UTyApp f a) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UBind b) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UBind b) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UNom u) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UNom u) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UCase s0 alts0) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UCase s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UIntAdd w l r) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UIntAdd w l r) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UPrimOp1 w op x) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UPrimOp1 w op x) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UPrimOp2 w op l r) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UPrimOp2 w op l r) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UUSum tag x) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UUSum tag x) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UCaseUSum s0 alts0) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UCaseUSum s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UCaseLit s0 alts0 ks df) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UCaseLit s0 alts0 ks df) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UCaseR s0 alts0) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UCaseR s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UFam f us) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UFam f us) ps) (trianglesNom sig alts palts)
triangleNomCaseR sig (UFix b) alts (PNCaseR ps palts) = PNCaseR (triangleNom sig (UFix b) ps) (trianglesNom sig alts palts)

-- | 'triangleNom' for an unboxed sum match.
triangleNomCaseUSum :: foreach (sig :: Sig) -> foreach (s :: U) (alts :: List U) -> ParNom sig (UCaseUSum s alts) b -> ParNom sig b (devNom sig (UCaseUSum s alts))
triangleNomCaseUSum sig (UUSum _ x) alts (PNCaseUSum ps palts) = case ps of
    PNUSum px -> PNMatchUSum (triangleNom sig x px) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UUSum tag x) alts (PNMatchUSum px palts) = PNApp (parNomNth (trianglesNom sig alts palts) tag) (triangleNom sig x px)
triangleNomCaseUSum sig (UVisibility l) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UVisibility l) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (ULit l) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (ULit l) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UVar x) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UVar x) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (ULam b) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (ULam b) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UApp f a) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UApp f a) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UPack f a) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UPack f a) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UOpen f a) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UOpen f a) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UCon d i as) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UCon d i as) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UNode t d as) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UNode t d as) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UTyApp f a) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UTyApp f a) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UBind b) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UBind b) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UNom u) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UNom u) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UCase s0 alts0) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UCase s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UIntAdd w l r) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UIntAdd w l r) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UPrimOp1 w op x) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UPrimOp1 w op x) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UPrimOp2 w op l r) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UPrimOp2 w op l r) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UCaseUSum s0 alts0) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UCaseUSum s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UCaseLit s0 alts0 ks df) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UCaseLit s0 alts0 ks df) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UCaseR s0 alts0) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UCaseR s0 alts0) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UFam f us) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UFam f us) ps) (trianglesNom sig alts palts)
triangleNomCaseUSum sig (UFix b) alts (PNCaseUSum ps palts) = PNCaseUSum (triangleNom sig (UFix b) ps) (trianglesNom sig alts palts)

-- | 'triangleNom' on a list.
trianglesNom :: foreach (sig :: Sig) -> foreach (as :: List U) -> ParsNom sig as bs -> ParsNom sig bs (devsNom sig as)
trianglesNom sig [] PNNil = PNNil
trianglesNom sig (a : as) (PNCons p ps) = PNCons (triangleNom sig a p) (trianglesNom sig as ps)

-- | Many nominal parallel reduction steps.
type ParNomStar sig = Star (ParNom sig)

-- | Many nominal steps of each term of a list.
type StarArgsNom sig = All2 (ParNomStar sig)

-- | Two terms with a common reduct under 'ParNom'.
type JoinNom sig = Rew.Join (ParNom sig)

-- | A literal has no proper nominal reduct.
fromLitNom :: ParNomStar sig (ULit a) u -> u :~: ULit a
fromLitNom StarRefl = Refl
fromLitNom (StarStep PNLit rest) = fromLitNom rest

-- | Nominally joinable literal values are equal.
litJoinNom :: JoinNom sig (ULit a) (ULit b) -> a :~: b
litJoinNom (Rew.MkJoin x y) = case fromLitNom x of
    Refl -> case fromLitNom y of
        Refl -> Refl

-- | Two lists with a common reduct under 'ParNom', term by term.
type JoinArgsNom sig = All2 (JoinNom sig)

-- | The target of many nominal steps.
starNomTarget :: foreach (a :: U) -> ParNomStar sig a b -> Is b
starNomTarget a StarRefl = Is a
starNomTarget a (StarStep p rest) = case parNomTarget a p of
    Is b -> starNomTarget b rest

-- | Target recovery in 'Inspect' form for 'triangleToConfluentR'.
parNomTargetInspect :: foreach (a :: U) -> ParNom sig a b -> Inspect b
parNomTargetInspect a p = case parNomTarget a p of
    Is b -> Reveal b Refl

-- | Confluence of 'ParNom'.
confluenceNom :: foreach (sig :: Sig) -> foreach (a :: U) -> ParNomStar sig a b -> ParNomStar sig a c -> JoinNom sig b c
confluenceNom sig = triangleToConfluentR @(devNom sig) parNomTargetInspect (triangleNom sig)

-- | Every term joins itself under 'ParNom'.
joinNomRefl :: JoinNom sig a a
joinNomRefl = Rew.joinRefl

-- | Nominal joinability is symmetric.
joinNomSym :: JoinNom sig a b -> JoinNom sig b a
joinNomSym = Rew.joinSym

-- | Nominal joinability is transitive.
joinNomTrans :: foreach (sig :: Sig) -> foreach (b :: U) -> JoinNom sig a b -> JoinNom sig b c -> JoinNom sig a c
joinNomTrans sig = joinTransR (confluenceNom sig)

-- | A nominal step gives nominal joinability.
joinNomStep :: ParNom sig a b -> JoinNom sig a b
joinNomStep p = Rew.MkJoin (starSingle p) StarRefl

-- | Many nominal steps give nominal joinability.
joinNomStar :: ParNomStar sig a b -> JoinNom sig a b
joinNomStar s = Rew.MkJoin s StarRefl

-- | Many nominal parallel steps on a list of terms.
type ParsNomStar sig = Star (ParsNom sig)

-- | Steps of the head of a list under 'ParNom'.
parsNomStarHead :: foreach (as :: List U) -> ParNomStar sig a b -> ParsNomStar sig (a : as) (b : as)
parsNomStarHead _ StarRefl = StarRefl
parsNomStarHead as (StarStep p rest) = StarStep (PNCons p (parNomRefls as)) (parsNomStarHead as rest)

-- | Steps of the tail of a list under 'ParNom'.
parsNomStarTail :: foreach (b :: U) -> ParsNomStar sig as bs -> ParsNomStar sig (b : as) (b : bs)
parsNomStarTail _ StarRefl = StarRefl
parsNomStarTail b (StarStep ps rest) = StarStep (PNCons (parNomRefl b) ps) (parsNomStarTail b rest)

-- | Combine element-wise nominal reductions into a list reduction.
starArgsNomToPars :: foreach (as :: List U) -> StarArgsNom sig as bs -> ParsNomStar sig as bs
starArgsNomToPars [] ANil2 = StarRefl
starArgsNomToPars (a : as) (ACons2 s ss) = case starNomTarget a s of
    Is b -> starTrans (parsNomStarHead as s) (parsNomStarTail b (starArgsNomToPars as ss))

-- | Lift a list reduction to a former under 'ParNom'.
parsNomStarNode :: forall t d as bs sig. ParsNomStar sig as bs -> ParNomStar sig (UNode t d as) (UNode t d bs)
parsNomStarNode StarRefl = StarRefl
parsNomStarNode (StarStep ps rest) = StarStep (PNNode ps) (parsNomStarNode rest)

-- | Lift a list reduction to a constructor under 'ParNom'.
parsNomStarCon :: forall d i as bs sig. ParsNomStar sig as bs -> ParNomStar sig (UCon d i as) (UCon d i bs)
parsNomStarCon StarRefl = StarRefl
parsNomStarCon (StarStep ps rest) = StarStep (PNCon ps) (parsNomStarCon rest)

-- | Split 'JoinArgsNom' into two 'StarArgsNom' reaching common targets.
data SplitJoinNom (sig :: Sig) (as :: List U) (bs :: List U) where
    SplitJoinNom :: StarArgsNom sig as us -> StarArgsNom sig bs us -> SplitJoinNom sig as bs

-- | See 'SplitJoinNom'.
splitJoinNom :: foreach (as :: List U) (bs :: List U) -> JoinArgsNom sig as bs -> SplitJoinNom sig as bs
splitJoinNom [] [] ANil2 = SplitJoinNom ANil2 ANil2
splitJoinNom (_ : as) (_ : bs) (ACons2 (Rew.MkJoin x y) ja) = case splitJoinNom as bs ja of
    SplitJoinNom sa sb -> SplitJoinNom (ACons2 x sa) (ACons2 y sb)
splitJoinNom [] (_ : _) ja = case ja of {}
splitJoinNom (_ : _) [] ja = case ja of {}

-- | Joinable arguments give a joinable former under 'ParNom'.
joinNomNode :: foreach (t :: Nat) (d :: Nat) (as :: List U) (bs :: List U) -> JoinArgsNom sig as bs -> JoinNom sig (UNode t d as) (UNode t d bs)
joinNomNode _ _ as bs ja = case splitJoinNom as bs ja of
    SplitJoinNom sa sb -> Rew.MkJoin (parsNomStarNode (starArgsNomToPars as sa)) (parsNomStarNode (starArgsNomToPars bs sb))

-- | Joinable arguments give a joinable constructor under 'ParNom'.
joinNomCon :: foreach (d :: Nat) (i :: Nat) (as :: List U) (bs :: List U) -> JoinArgsNom sig as bs -> JoinNom sig (UCon d i as) (UCon d i bs)
joinNomCon _ _ as bs ja = case splitJoinNom as bs ja of
    SplitJoinNom sa sb -> Rew.MkJoin (parsNomStarCon (starArgsNomToPars as sa)) (parsNomStarCon (starArgsNomToPars bs sb))

-- | Nominally joinable arguments yield a forward join through a saturated family.
joinNomFamily :: foreach (f :: Nat) (as :: List U) (bs :: List U) -> JoinArgsNom sig as bs -> JoinNom sig (UFam f as) (UFam f bs)
joinNomFamily _ as bs ja = case splitJoinNom as bs ja of
    SplitJoinNom sa sb -> Rew.MkJoin (parsNomStarFamily (starArgsNomToPars as sa)) (parsNomStarFamily (starArgsNomToPars bs sb))

parsNomStarFamily :: Star (ParsNom sig) as bs -> ParNomStar sig (UFam f as) (UFam f bs)
parsNomStarFamily StarRefl = StarRefl
parsNomStarFamily (StarStep p rest) = StarStep (PNFamily p) (parsNomStarFamily rest)

-- | Nominal steps of the function of a curried type application.
tyAppNomLeft :: foreach (a :: U) -> ParNomStar sig f g -> ParNomStar sig (UTyApp f a) (UTyApp g a)
tyAppNomLeft _ StarRefl = StarRefl
tyAppNomLeft a (StarStep p rest) = StarStep (PNTyApp p (parNomRefl a)) (tyAppNomLeft a rest)

-- | Nominal steps of the argument of a curried type application.
tyAppNomRight :: foreach (f :: U) -> ParNomStar sig a b -> ParNomStar sig (UTyApp f a) (UTyApp f b)
tyAppNomRight _ StarRefl = StarRefl
tyAppNomRight f (StarStep p rest) = StarStep (PNTyApp (parNomRefl f) p) (tyAppNomRight f rest)

-- | Joinable head and argument give a joinable curried type application under 'ParNom'.
joinNomTyApp ::
    foreach (f1 :: U) (f2 :: U) (a1 :: U) (a2 :: U) ->
    JoinNom sig f1 f2 ->
    JoinNom sig a1 a2 ->
    JoinNom sig (UTyApp f1 a1) (UTyApp f2 a2)
joinNomTyApp f1 f2 a1 a2 (Rew.MkJoin sf1 sf2) (Rew.MkJoin sa1 sa2) = case starNomTarget f1 sf1 of
    Is fm ->
        Rew.MkJoin
            (starTrans (tyAppNomLeft a1 sf1) (tyAppNomRight fm sa1))
            (starTrans (tyAppNomLeft a2 sf2) (tyAppNomRight fm sa2))

-- | Joinable head and argument list give a joinable iterated type application under 'ParNom'.
joinNomApplyTy ::
    foreach (f1 :: U) (f2 :: U) (as :: List U) (bs :: List U) ->
    JoinNom sig f1 f2 ->
    JoinArgsNom sig as bs ->
    JoinNom sig (applyTyU f1 as) (applyTyU f2 bs)
joinNomApplyTy _ _ [] [] jf ANil2 = jf
joinNomApplyTy f1 f2 (a : as) (b : bs) jf (ACons2 ja rest) =
    joinNomApplyTy (UTyApp f1 a) (UTyApp f2 b) as bs (joinNomTyApp f1 f2 a b jf ja) rest
joinNomApplyTy _ _ [] (_ : _) _ ja = case ja of {}
joinNomApplyTy _ _ (_ : _) [] _ ja = case ja of {}

-- | Joinable arguments give a joinable curried type-constructor application under 'ParNom'.
joinNomConApp ::
    foreach (d :: Nat) (as :: List U) (bs :: List U) ->
    JoinArgsNom sig as bs ->
    JoinNom sig (uConApp d as) (uConApp d bs)
joinNomConApp d as bs = joinNomApplyTy (UNode Zero d []) (UNode Zero d []) as bs joinNomRefl

-- | Joinable bodies give a joinable binder under 'ParNom'.
joinNomBind :: JoinNom sig a b -> JoinNom sig (UBind a) (UBind b)
joinNomBind = Rew.joinImage @UBind PNBind

-- | Joinable payloads give a joinable 'UNom' under 'ParNom'.
joinNomNom :: JoinNom sig a b -> JoinNom sig (UNom a) (UNom b)
joinNomNom = Rew.joinImage @UNom PNNom

-- | Joinable bodies give a joinable lambda under 'ParNom'.
joinNomLam :: JoinNom sig a b -> JoinNom sig (ULam a) (ULam b)
joinNomLam = Rew.joinImage @ULam PNLam

-- | Joinable bodies give a joinable fixed point under 'ParNom'.
joinNomFix :: JoinNom sig a b -> JoinNom sig (UFix a) (UFix b)
joinNomFix = Rew.joinImage @UFix PNFix

-- | Joinable head and argument give a joinable expression application under 'ParNom'.
joinNomApp ::
    foreach (f1 :: U) (f2 :: U) (a1 :: U) (a2 :: U) ->
    JoinNom sig f1 f2 ->
    JoinNom sig a1 a2 ->
    JoinNom sig (UApp f1 a1) (UApp f2 a2)
joinNomApp f1 f2 a1 a2 (Rew.MkJoin sf1 sf2) (Rew.MkJoin sa1 sa2) = case starNomTarget f1 sf1 of
    Is fm ->
        Rew.MkJoin
            (starTrans (appNomLeft a1 sf1) (appNomRight fm sa1))
            (starTrans (appNomLeft a2 sf2) (appNomRight fm sa2))

-- | Join both fields of pack expressions.
joinNomPack ::
    foreach (f1 :: U) (f2 :: U) (a1 :: U) (a2 :: U) ->
    JoinNom sig f1 f2 ->
    JoinNom sig a1 a2 ->
    JoinNom sig (UPack f1 a1) (UPack f2 a2)
joinNomPack f1 f2 a1 a2 (Rew.MkJoin sf1 sf2) (Rew.MkJoin sa1 sa2) = case starNomTarget f1 sf1 of
    Is fm ->
        Rew.MkJoin
            (starTrans (packNomLeft a1 sf1) (packNomRight fm sa1))
            (starTrans (packNomLeft a2 sf2) (packNomRight fm sa2))

-- | Observe an operand in nominal reduction, which omits casts.
primitiveParNom ::
    foreach (sig :: Sig) (e :: Expr) ->
    PrimFieldReduction sig g e e' ->
    ParNomStar sig (eraseE e) (eraseE e')
primitiveParNom sig e (FieldReduces s) = stepParNom sig e s
primitiveParNom _ (ECastR (ELit _) _) (FieldDropsCast _) = StarRefl

-- | Join both fields of open expressions.
joinNomOpen ::
    foreach (f1 :: U) (f2 :: U) (a1 :: U) (a2 :: U) ->
    JoinNom sig f1 f2 ->
    JoinNom sig a1 a2 ->
    JoinNom sig (UOpen f1 a1) (UOpen f2 a2)
joinNomOpen f1 f2 a1 a2 (Rew.MkJoin sf1 sf2) (Rew.MkJoin sa1 sa2) = case starNomTarget f1 sf1 of
    Is fm ->
        Rew.MkJoin
            (starTrans (openNomLeft a1 sf1) (openNomRight fm sa1))
            (starTrans (openNomLeft a2 sf2) (openNomRight fm sa2))

-- | Project the same component of two joinable packages.
joinNomProjection :: foreach (arm :: U) -> JoinNom sig a b -> JoinNom sig (UOpen a arm) (UOpen b arm)
joinNomProjection arm (Rew.MkJoin x y) = Rew.MkJoin (openNomLeft arm x) (openNomLeft arm y)

-- | Nominal steps of the scrutinee of an ordinary match.
caseNomScrut :: foreach (alts :: List U) -> ParNomStar sig e1 e2 -> ParNomStar sig (UCase e1 alts) (UCase e2 alts)
caseNomScrut _ StarRefl = StarRefl
caseNomScrut alts (StarStep p rest) = StarStep (PNCase p (parNomRefls alts)) (caseNomScrut alts rest)

-- | Nominal steps of the alternatives of an ordinary match.
caseNomAlts :: foreach (e :: U) -> ParsNomStar sig as bs -> ParNomStar sig (UCase e as) (UCase e bs)
caseNomAlts _ StarRefl = StarRefl
caseNomAlts e (StarStep ps rest) = StarStep (PNCase (parNomRefl e) ps) (caseNomAlts e rest)

-- | Joinable scrutinee and alternatives give a joinable ordinary match under 'ParNom'.
joinNomCase ::
    foreach (e1 :: U) (e2 :: U) (as :: List U) (bs :: List U) ->
    JoinNom sig e1 e2 ->
    JoinArgsNom sig as bs ->
    JoinNom sig (UCase e1 as) (UCase e2 bs)
joinNomCase e1 e2 as bs (Rew.MkJoin se1 se2) ja = case starNomTarget e1 se1 of
    Is em -> case splitJoinNom as bs ja of
        SplitJoinNom sa sb ->
            Rew.MkJoin
                (starTrans (caseNomScrut as se1) (caseNomAlts em (starArgsNomToPars as sa)))
                (starTrans (caseNomScrut bs se2) (caseNomAlts em (starArgsNomToPars bs sb)))

-- | Lift nominal steps on the first addend.
intAddNomLeft :: foreach (b :: U) -> ParNomStar sig a a' -> ParNomStar sig (UIntAdd w a b) (UIntAdd w a' b)
intAddNomLeft _ StarRefl = StarRefl
intAddNomLeft b (StarStep p rest) = StarStep (PNIntAdd p (parNomRefl b)) (intAddNomLeft b rest)

-- | Lift nominal steps on the second addend.
intAddNomRight :: foreach (a :: U) -> ParNomStar sig b b' -> ParNomStar sig (UIntAdd w a b) (UIntAdd w a b')
intAddNomRight _ StarRefl = StarRefl
intAddNomRight a (StarStep p rest) = StarStep (PNIntAdd (parNomRefl a) p) (intAddNomRight a rest)

-- | Join additions with the same width and joinable operands.
joinNomIntAdd ::
    foreach (a1 :: U) (a2 :: U) (b1 :: U) (b2 :: U) ->
    JoinNom sig a1 a2 ->
    JoinNom sig b1 b2 ->
    JoinNom sig (UIntAdd w a1 b1) (UIntAdd w a2 b2)
joinNomIntAdd a1 _ b1 b2 (Rew.MkJoin pa1 pa2) (Rew.MkJoin pb1 pb2) =
    case starNomTarget a1 pa1 of
        Is a ->
            Rew.MkJoin
                (starTrans (intAddNomLeft b1 pa1) (intAddNomRight a pb1))
                (starTrans (intAddNomLeft b2 pa2) (intAddNomRight a pb2))

-- | Lift nominal steps on the operand of a unary primitive operation.
primOp1Nom :: ParNomStar sig a a' -> ParNomStar sig (UPrimOp1 w op a) (UPrimOp1 w op a')
primOp1Nom StarRefl = StarRefl
primOp1Nom (StarStep p rest) = StarStep (PNPrimOp1 p) (primOp1Nom rest)

-- | Join unary primitive operations with the same width, operator, and joinable operands.
joinNomPrimOp1 :: JoinNom sig a1 a2 -> JoinNom sig (UPrimOp1 w op a1) (UPrimOp1 w op a2)
joinNomPrimOp1 (Rew.MkJoin p1 p2) = Rew.MkJoin (primOp1Nom p1) (primOp1Nom p2)

-- | Lift nominal steps on the left operand of a binary primitive operation.
primOp2NomLeft :: foreach (b :: U) -> ParNomStar sig a a' -> ParNomStar sig (UPrimOp2 w op a b) (UPrimOp2 w op a' b)
primOp2NomLeft _ StarRefl = StarRefl
primOp2NomLeft b (StarStep p rest) = StarStep (PNPrimOp2 p (parNomRefl b)) (primOp2NomLeft b rest)

-- | Lift nominal steps on the right operand of a binary primitive operation.
primOp2NomRight :: foreach (a :: U) -> ParNomStar sig b b' -> ParNomStar sig (UPrimOp2 w op a b) (UPrimOp2 w op a b')
primOp2NomRight _ StarRefl = StarRefl
primOp2NomRight a (StarStep p rest) = StarStep (PNPrimOp2 (parNomRefl a) p) (primOp2NomRight a rest)

-- | Join binary primitive operations with the same width, operator, and joinable operands.
joinNomPrimOp2 ::
    foreach (a1 :: U) (a2 :: U) (b1 :: U) (b2 :: U) ->
    JoinNom sig a1 a2 ->
    JoinNom sig b1 b2 ->
    JoinNom sig (UPrimOp2 w op a1 b1) (UPrimOp2 w op a2 b2)
joinNomPrimOp2 a1 _ b1 b2 (Rew.MkJoin pa1 pa2) (Rew.MkJoin pb1 pb2) =
    case starNomTarget a1 pa1 of
        Is a ->
            Rew.MkJoin
                (starTrans (primOp2NomLeft b1 pa1) (primOp2NomRight a pb1))
                (starTrans (primOp2NomLeft b2 pa2) (primOp2NomRight a pb2))

-- | Lift nominal steps on the payload of an unboxed sum injection.
uSumNom :: ParNomStar sig a a' -> ParNomStar sig (UUSum tag a) (UUSum tag a')
uSumNom StarRefl = StarRefl
uSumNom (StarStep p rest) = StarStep (PNUSum p) (uSumNom rest)

-- | Join unboxed sum injections with the same tag and joinable payloads.
joinNomUSum :: JoinNom sig a1 a2 -> JoinNom sig (UUSum tag a1) (UUSum tag a2)
joinNomUSum (Rew.MkJoin p1 p2) = Rew.MkJoin (uSumNom p1) (uSumNom p2)

-- | Nominal steps of the scrutinee of an unboxed sum match.
caseUSumNomScrut :: foreach (alts :: List U) -> ParNomStar sig e1 e2 -> ParNomStar sig (UCaseUSum e1 alts) (UCaseUSum e2 alts)
caseUSumNomScrut _ StarRefl = StarRefl
caseUSumNomScrut alts (StarStep p rest) = StarStep (PNCaseUSum p (parNomRefls alts)) (caseUSumNomScrut alts rest)

-- | Nominal steps of the alternatives of an unboxed sum match.
caseUSumNomAlts :: foreach (e :: U) -> ParsNomStar sig as bs -> ParNomStar sig (UCaseUSum e as) (UCaseUSum e bs)
caseUSumNomAlts _ StarRefl = StarRefl
caseUSumNomAlts e (StarStep ps rest) = StarStep (PNCaseUSum (parNomRefl e) ps) (caseUSumNomAlts e rest)

-- | Joinable scrutinee and alternatives give a joinable unboxed sum match under 'ParNom'.
joinNomCaseUSum ::
    foreach (e1 :: U) (e2 :: U) (as :: List U) (bs :: List U) ->
    JoinNom sig e1 e2 ->
    JoinArgsNom sig as bs ->
    JoinNom sig (UCaseUSum e1 as) (UCaseUSum e2 bs)
joinNomCaseUSum e1 e2 as bs (Rew.MkJoin se1 se2) ja = case starNomTarget e1 se1 of
    Is em -> case splitJoinNom as bs ja of
        SplitJoinNom sa sb ->
            Rew.MkJoin
                (starTrans (caseUSumNomScrut as se1) (caseUSumNomAlts em (starArgsNomToPars as sa)))
                (starTrans (caseUSumNomScrut bs se2) (caseUSumNomAlts em (starArgsNomToPars bs sb)))

-- | Lift a sequence of scrutinee steps through a literal case.
caseLitNomScrut ::
    foreach (arms :: List U) (def :: U) ->
    ParNomStar sig a b -> ParNomStar sig (UCaseLit a keys arms def) (UCaseLit b keys arms def)
caseLitNomScrut _ _ StarRefl = StarRefl
caseLitNomScrut arms def (StarStep p rest) =
    StarStep (PNCaseLit p (parNomRefls arms) (parNomRefl def)) (caseLitNomScrut arms def rest)

-- | Lift simultaneous steps of all the branches, including the default.
caseLitNomArms ::
    foreach (e :: U) ->
    ParsNomStar sig (d : as) (d' : bs) -> ParNomStar sig (UCaseLit e keys as d) (UCaseLit e keys bs d')
caseLitNomArms _ StarRefl = StarRefl
caseLitNomArms e (StarStep (PNCons pd ps) rest) =
    StarStep (PNCaseLit (parNomRefl e) ps pd) (caseLitNomArms e rest)

-- | Literal cases with joinable scrutinees and branches are joinable.
joinNomCaseLit ::
    foreach (a :: U) (b :: U) (as :: List U) (bs :: List U) (d :: U) (d' :: U) ->
    JoinNom sig a b ->
    JoinArgsNom sig as bs ->
    JoinNom sig d d' ->
    JoinNom sig (UCaseLit a keys as d) (UCaseLit b keys bs d')
joinNomCaseLit a b as bs d d' (Rew.MkJoin pa pb) ja jd = case starNomTarget a pa of
    Is e -> case splitJoinNom (d : as) (d' : bs) (ACons2 jd ja) of
        SplitJoinNom (ACons2 pd pas) (ACons2 pd' pbs) ->
            Rew.MkJoin
                (starTrans (caseLitNomScrut as d pa) (caseLitNomArms e (starArgsNomToPars (d : as) (ACons2 pd pas))))
                (starTrans (caseLitNomScrut bs d' pb) (caseLitNomArms e (starArgsNomToPars (d' : bs) (ACons2 pd' pbs))))

-- | Nominal steps of the scrutinee of a retained match.
caseRNomScrut :: foreach (alts :: List U) -> ParNomStar sig e1 e2 -> ParNomStar sig (UCaseR e1 alts) (UCaseR e2 alts)
caseRNomScrut _ StarRefl = StarRefl
caseRNomScrut alts (StarStep p rest) = StarStep (PNCaseR p (parNomRefls alts)) (caseRNomScrut alts rest)

-- | Nominal steps of the alternatives of a retained match.
caseRNomAlts :: foreach (e :: U) -> ParsNomStar sig as bs -> ParNomStar sig (UCaseR e as) (UCaseR e bs)
caseRNomAlts _ StarRefl = StarRefl
caseRNomAlts e (StarStep ps rest) = StarStep (PNCaseR (parNomRefl e) ps) (caseRNomAlts e rest)

-- | Joinable scrutinee and alternatives give a joinable retained match under 'ParNom'.
joinNomCaseR ::
    foreach (e1 :: U) (e2 :: U) (as :: List U) (bs :: List U) ->
    JoinNom sig e1 e2 ->
    JoinArgsNom sig as bs ->
    JoinNom sig (UCaseR e1 as) (UCaseR e2 bs)
joinNomCaseR e1 e2 as bs (Rew.MkJoin se1 se2) ja = case starNomTarget e1 se1 of
    Is em -> case splitJoinNom as bs ja of
        SplitJoinNom sa sb ->
            Rew.MkJoin
                (starTrans (caseRNomScrut as se1) (caseRNomAlts em (starArgsNomToPars as sa)))
                (starTrans (caseRNomScrut bs se2) (caseRNomAlts em (starArgsNomToPars bs sb)))

-- | Many nominal steps under a shift.
starNomShift :: foreach (c :: Nat) (a :: U) -> ParNomStar sig a b -> ParNomStar sig (shiftU c a) (shiftU c b)
starNomShift _ _ StarRefl = StarRefl
starNomShift c a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomShift c a p) (starNomShift c a1 rest)

-- | Shifting preserves 'JoinNom'.
joinNomShift :: foreach (c :: Nat) (a :: U) (b :: U) -> JoinNom sig a b -> JoinNom sig (shiftU c a) (shiftU c b)
joinNomShift c a b (Rew.MkJoin x y) = Rew.MkJoin (starNomShift c a x) (starNomShift c b y)

-- | 'joinNomShift' on lists.
joinArgsNomShift :: foreach (c :: Nat) (as :: List U) (bs :: List U) -> JoinArgsNom sig as bs -> JoinArgsNom sig (shiftUs c as) (shiftUs c bs)
joinArgsNomShift _ [] [] ANil2 = ANil2
joinArgsNomShift c (a : as) (b : bs) (ACons2 j ja) = ACons2 (joinNomShift c a b j) (joinArgsNomShift c as bs ja)
joinArgsNomShift _ [] (_ : _) ja = case ja of {}
joinArgsNomShift _ (_ : _) [] ja = case ja of {}

-- | Many nominal steps under a substitution.
starNomSubst :: foreach (c :: Nat) (s :: U) (a :: U) -> ParNomStar sig a b -> ParNomStar sig (substU c s a) (substU c s b)
starNomSubst _ _ _ StarRefl = StarRefl
starNomSubst c s a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomSubst c s (parNomRefl s) a p) (starNomSubst c s a1 rest)

-- | Many nominal steps in the substituted argument.
starNomSubstArg :: foreach (c :: Nat) (s :: U) -> ParNomStar sig s s' -> foreach (a :: U) -> ParNomStar sig (substU c s a) (substU c s' a)
starNomSubstArg _ _ StarRefl _ = StarRefl
starNomSubstArg c s (StarStep ps rest) a = case parNomTarget s ps of
    Is s1 -> StarStep (parNomSubst c s ps a (parNomRefl a)) (starNomSubstArg c s1 rest a)

-- | Substitution preserves 'JoinNom'.
joinNomSubst :: foreach (c :: Nat) (s :: U) (a :: U) (b :: U) -> JoinNom sig a b -> JoinNom sig (substU c s a) (substU c s b)
joinNomSubst c s a b (Rew.MkJoin x y) = Rew.MkJoin (starNomSubst c s a x) (starNomSubst c s b y)

-- | Two-sided substitution preserves 'JoinNom'.
joinNomSubst2 ::
    foreach (c :: Nat) (s1 :: U) (s2 :: U) (a :: U) (b :: U) ->
    JoinNom sig s1 s2 ->
    JoinNom sig a b ->
    JoinNom sig (substU c s1 a) (substU c s2 b)
joinNomSubst2 c s1 s2 a b (Rew.MkJoin sx sy) (Rew.MkJoin ax ay) = case starNomTarget s1 sx of
    Is sm ->
        Rew.MkJoin
            (starTrans (starNomSubstArg c s1 sx a) (starNomSubst c sm a ax))
            (starTrans (starNomSubstArg c s2 sy b) (starNomSubst c sm b ay))

-- | Lift a list reduction through 'substParamsU'.
parsNomStarSubstParams :: foreach (as :: List U) (u :: U) -> ParsNomStar sig as bs -> ParNomStar sig (substParamsU as u) (substParamsU bs u)
parsNomStarSubstParams _ _ StarRefl = StarRefl
parsNomStarSubstParams as u (StarStep pas rest) = case parNomTargets as pas of
    Is as1 -> StarStep (parNomSubstParamsU as pas u) (parsNomStarSubstParams as1 u rest)

-- | Joinable parameter lists lift through 'substParamsU' under 'ParNom'.
joinNomSubstParamsU ::
    foreach (as :: List U) (bs :: List U) (u :: U) ->
    JoinArgsNom sig as bs ->
    JoinNom sig (substParamsU as u) (substParamsU bs u)
joinNomSubstParamsU as bs u ja = case splitJoinNom as bs ja of
    SplitJoinNom sa sb ->
        Rew.MkJoin
            (parsNomStarSubstParams as u (starArgsNomToPars as sa))
            (parsNomStarSubstParams bs u (starArgsNomToPars bs sb))

-- | Every list joins itself under 'ParNom'.
joinArgsNomRefl :: foreach (as :: List U) -> JoinArgsNom sig as as
joinArgsNomRefl = all2Refl (\_ -> Rew.joinRefl)

-- | Reverse-append two 'JoinArgsNom' lists.
joinArgsNomRevAppend :: JoinArgsNom sig as1 bs1 -> JoinArgsNom sig as2 bs2 -> JoinArgsNom sig (revAppendUs as1 as2) (revAppendUs bs1 bs2)
joinArgsNomRevAppend ANil2 jb = jb
joinArgsNomRevAppend (ACons2 j ja) jb = joinArgsNomRevAppend ja (ACons2 j jb)

-- | Reverse a 'JoinArgsNom' list.
joinArgsNomRev :: JoinArgsNom sig as bs -> JoinArgsNom sig (revUs as) (revUs bs)
joinArgsNomRev ja = joinArgsNomRevAppend ja ANil2

-- | Nominal joinability at a position of a list.
joinNomNth :: JoinArgsNom sig as bs -> foreach (k :: Nat) -> JoinNom sig (nthU as k) (nthU bs k)
joinNomNth ANil2 _ = joinNomRefl
joinNomNth (ACons2 j _) Zero = j
joinNomNth (ACons2 _ ja) (Succ k) = joinNomNth ja k

-- | Joinable arguments of an application give a joinable application under 'ParNom'.
joinNomApply :: foreach (f :: U) (as :: List U) (bs :: List U) -> JoinArgsNom sig as bs -> JoinNom sig (applyU f as) (applyU f bs)
joinNomApply _ [] [] ANil2 = joinNomRefl
joinNomApply f (a : as) (_ : bs) (ACons2 (Rew.MkJoin x y) ja) = case starNomTarget a x of
    Is u -> case joinNomApply (UApp f u) as bs ja of
        Rew.MkJoin s1 s2 ->
            Rew.MkJoin
                (starTrans (applyNomLeft as (appNomRight f x)) s1)
                (starTrans (applyNomLeft bs (appNomRight f y)) s2)
joinNomApply _ [] (_ : _) ja = case ja of {}
joinNomApply _ (_ : _) [] ja = case ja of {}

-- | Nominal steps of the argument of an application.
appNomRight :: foreach (f :: U) -> ParNomStar sig a b -> ParNomStar sig (UApp f a) (UApp f b)
appNomRight _ StarRefl = StarRefl
appNomRight f (StarStep p rest) = StarStep (PNApp (parNomRefl f) p) (appNomRight f rest)

-- | Nominal steps of the function of a single application.
appNomLeft :: foreach (a :: U) -> ParNomStar sig f g -> ParNomStar sig (UApp f a) (UApp g a)
appNomLeft _ StarRefl = StarRefl
appNomLeft a (StarStep p rest) = StarStep (PNApp p (parNomRefl a)) (appNomLeft a rest)

-- | Lift steps of the left field through pack.
packNomLeft :: foreach (a :: U) -> ParNomStar sig f g -> ParNomStar sig (UPack f a) (UPack g a)
packNomLeft _ StarRefl = StarRefl
packNomLeft a (StarStep p rest) = StarStep (PNPack p (parNomRefl a)) (packNomLeft a rest)

-- | Lift steps of the right field through pack.
packNomRight :: foreach (f :: U) -> ParNomStar sig a b -> ParNomStar sig (UPack f a) (UPack f b)
packNomRight _ StarRefl = StarRefl
packNomRight f (StarStep p rest) = StarStep (PNPack (parNomRefl f) p) (packNomRight f rest)

-- | Lift steps of the left field through open.
openNomLeft :: foreach (a :: U) -> ParNomStar sig f g -> ParNomStar sig (UOpen f a) (UOpen g a)
openNomLeft _ StarRefl = StarRefl
openNomLeft a (StarStep p rest) = StarStep (PNOpen p (parNomRefl a)) (openNomLeft a rest)

-- | Lift steps of the right field through open.
openNomRight :: foreach (f :: U) -> ParNomStar sig a b -> ParNomStar sig (UOpen f a) (UOpen f b)
openNomRight _ StarRefl = StarRefl
openNomRight f (StarStep p rest) = StarStep (PNOpen (parNomRefl f) p) (openNomRight f rest)

-- | Nominal steps of the function of an iterated application.
applyNomLeft :: foreach (as :: List U) -> ParNomStar sig f g -> ParNomStar sig (applyU f as) (applyU g as)
applyNomLeft [] s = s
applyNomLeft (a : as) s = applyNomLeft as (appNomLeft a s)

-- | No nominal steps of each term.
starArgsNomRefl :: foreach (as :: List U) -> StarArgsNom sig as as
starArgsNomRefl = all2Refl (\_ -> StarRefl)

-- | One nominal step of each term, then more steps.
starArgsNomCons :: ParsNom sig as bs -> StarArgsNom sig bs cs -> StarArgsNom sig as cs
starArgsNomCons PNNil ANil2 = ANil2
starArgsNomCons (PNCons p ps) (ACons2 s ss) = ACons2 (StarStep p s) (starArgsNomCons ps ss)

-- | Meet two 'StarArgsNom' with the same target list.
meetArgsNom :: StarArgsNom sig as us -> StarArgsNom sig bs us -> JoinArgsNom sig as bs
meetArgsNom ANil2 ANil2 = ANil2
meetArgsNom (ACons2 x sa) (ACons2 y sb) = ACons2 (Rew.MkJoin x y) (meetArgsNom sa sb)

-- | Steps from any former keep its tag and datum under 'ParNom'.
data FromNodeNom (sig :: Sig) (t :: Nat) (d :: Nat) (as :: List U) (u :: U) where
    FromNodeNom :: StarArgsNom sig as bs -> FromNodeNom sig t d as (UNode t d bs)

-- | See 'FromNodeNom'.
fromNodeNom :: foreach (as :: List U) -> ParNomStar sig (UNode t d as) u -> FromNodeNom sig t d as u
fromNodeNom as StarRefl = FromNodeNom (starArgsNomRefl as)
fromNodeNom as (StarStep (PNNode ps) rest) = case parNomTargets as ps of
    Is bs -> case fromNodeNom bs rest of
        FromNodeNom ss -> FromNodeNom (starArgsNomCons ps ss)

-- | Result of 'nodeJoinNom'.
data NodeJoinNom (sig :: Sig) (t1 :: Nat) (d1 :: Nat) (as :: List U) (b :: U) where
    NodeJoinNom :: JoinArgsNom sig as bs -> NodeJoinNom sig t d as (UNode t d bs)

-- | Two 'ParNom'-joinable formers (any tag, including tag 0) have the same tag and datum.
nodeJoinNom :: foreach (as :: List U) (bs :: List U) -> JoinNom sig (UNode t1 d1 as) (UNode t2 d2 bs) -> NodeJoinNom sig t1 d1 as (UNode t2 d2 bs)
nodeJoinNom as bs (Rew.MkJoin x y) = case fromNodeNom as x of
    FromNodeNom sa -> case fromNodeNom bs y of
        FromNodeNom sb -> NodeJoinNom (meetArgsNom sa sb)

-- | Steps from a constructor keep its head under 'ParNom'.
data FromConNom (sig :: Sig) (d :: Nat) (i :: Nat) (as :: List U) (u :: U) where
    FromConNom :: StarArgsNom sig as bs -> FromConNom sig d i as (UCon d i bs)

-- | See 'FromConNom'.
fromConNom :: foreach (as :: List U) -> ParNomStar sig (UCon d i as) u -> FromConNom sig d i as u
fromConNom as StarRefl = FromConNom (starArgsNomRefl as)
fromConNom as (StarStep (PNCon ps) rest) = case parNomTargets as ps of
    Is bs -> case fromConNom bs rest of
        FromConNom ss -> FromConNom (starArgsNomCons ps ss)

-- | Result of 'conJoinNom'.
data ConJoinNom (sig :: Sig) (d1 :: Nat) (i1 :: Nat) (as :: List U) (b :: U) where
    ConJoinNom :: JoinArgsNom sig as bs -> ConJoinNom sig d i as (UCon d i bs)

-- | Two 'ParNom'-joinable constructors are the same constructor with joinable arguments.
conJoinNom :: foreach (as :: List U) (bs :: List U) -> JoinNom sig (UCon d1 i1 as) (UCon d2 i2 bs) -> ConJoinNom sig d1 i1 as (UCon d2 i2 bs)
conJoinNom as bs (Rew.MkJoin x y) = case fromConNom as x of
    FromConNom sa -> case fromConNom bs y of
        FromConNom sb -> ConJoinNom (meetArgsNom sa sb)

-- | A former cannot join a constructor under 'ParNom'.
nodeNotConNom :: foreach (as :: List U) (bs :: List U) -> JoinNom sig (UNode t d as) (UCon d' i bs) -> r
nodeNotConNom as bs (Rew.MkJoin x y) = case fromNodeNom as x of
    FromNodeNom _ -> case fromConNom bs y of {}

-- | Targets of a 'StarArgsNom'.
starArgsNomTarget :: foreach (as :: List U) -> StarArgsNom sig as bs -> Is bs
starArgsNomTarget [] ANil2 = Is []
starArgsNomTarget (a : as) (ACons2 s ss) = case starNomTarget a s of
    Is b -> case starArgsNomTarget as ss of
        Is bs -> Is (b : bs)

-- | Steps from a curried type application keep 'UTyApp' under 'ParNom'.
data FromTyAppNom (sig :: Sig) (f :: U) (a :: U) (u :: U) where
    FromTyAppNom :: ParNomStar sig f f' -> ParNomStar sig a a' -> FromTyAppNom sig f a (UTyApp f' a')

-- | See 'FromTyAppNom'.
fromTyAppNom :: ParNomStar sig (UTyApp f a) u -> FromTyAppNom sig f a u
fromTyAppNom StarRefl = FromTyAppNom StarRefl StarRefl
fromTyAppNom (StarStep (PNTyApp pf pa) rest) = case fromTyAppNom rest of
    FromTyAppNom sf sa -> FromTyAppNom (StarStep pf sf) (StarStep pa sa)

-- | Result of 'tyAppJoinNom'.
data TyAppJoinNom (sig :: Sig) (f1 :: U) (a1 :: U) (f2 :: U) (a2 :: U) where
    TyAppJoinNom :: JoinNom sig f1 f2 -> JoinNom sig a1 a2 -> TyAppJoinNom sig f1 a1 f2 a2

-- | Two 'ParNom'-joinable curried type applications have joinable heads and arguments.
tyAppJoinNom :: JoinNom sig (UTyApp f1 a1) (UTyApp f2 a2) -> TyAppJoinNom sig f1 a1 f2 a2
tyAppJoinNom (Rew.MkJoin x y) = case fromTyAppNom x of
    FromTyAppNom sf1 sa1 -> case fromTyAppNom y of
        FromTyAppNom sf2 sa2 -> TyAppJoinNom (Rew.MkJoin sf1 sf2) (Rew.MkJoin sa1 sa2)

-- | A curried type application cannot join a former under 'ParNom'.
tyAppNotNodeNom :: foreach (bs :: List U) -> JoinNom sig (UTyApp f a) (UNode t d bs) -> r
tyAppNotNodeNom bs (Rew.MkJoin x y) = case fromTyAppNom x of
    FromTyAppNom _ _ -> case fromNodeNom bs y of {}

-- | A curried type application cannot join a constructor under 'ParNom'.
tyAppNotConNom :: foreach (bs :: List U) -> JoinNom sig (UTyApp f a) (UCon d i bs) -> r
tyAppNotConNom bs (Rew.MkJoin x y) = case fromTyAppNom x of
    FromTyAppNom _ _ -> case fromConNom bs y of {}

-- | Steps from an iterated curried type application under 'ParNom'.
data FromApplyTyNom (sig :: Sig) (f :: U) (as :: List U) (u :: U) where
    FromApplyTyNom :: ParNomStar sig f g -> StarArgsNom sig as bs -> FromApplyTyNom sig f as (applyTyU g bs)

-- | See 'FromApplyTyNom'.
fromApplyTyNom :: forall f u sig. foreach (as :: List U) -> ParNomStar sig (applyTyU f as) u -> FromApplyTyNom sig f as u
fromApplyTyNom [] s = FromApplyTyNom s ANil2
fromApplyTyNom (a : as) s = case fromApplyTyNom @(UTyApp f a) as s of
    FromApplyTyNom sfa sas -> case fromTyAppNom sfa of
        FromTyAppNom sf sa -> FromApplyTyNom sf (ACons2 sa sas)

-- | Result of 'conAppJoinNom'.
data ConAppJoinNom (sig :: Sig) (d1 :: Nat) (as :: List U) (d2 :: Nat) (bs :: List U) where
    ConAppJoinNom :: JoinArgsNom sig as bs -> ConAppJoinNom sig d as d bs

-- | Two 'ParNom'-joinable curried type-constructor applications have the same head and joinable arguments.
conAppJoinNom ::
    foreach (d1 :: Nat) (d2 :: Nat) (as :: List U) (bs :: List U) ->
    JoinNom sig (uConApp d1 as) (uConApp d2 bs) ->
    ConAppJoinNom sig d1 as d2 bs
conAppJoinNom d1 d2 as bs (Rew.MkJoin x y) = case fromApplyTyNom @(UNode Zero d1 []) as x of
    FromApplyTyNom sf1 sa1 -> case fromNodeNom [] sf1 of
        FromNodeNom ANil2 -> case fromApplyTyNom @(UNode Zero d2 []) bs y of
            FromApplyTyNom sf2 sa2 -> case fromNodeNom [] sf2 of
                FromNodeNom ANil2 -> case starArgsNomTarget as sa1 of
                    Is us1 -> case starArgsNomTarget bs sa2 of
                        Is us2 -> case uConSpineConApp d1 us1 of
                            Refl -> case uConSpineConApp d2 us2 of
                                Refl -> ConAppJoinNom (meetArgsNom sa1 sa2)

-- | 'NoUConSpine' cannot equal 'IsUConSpine'.
absurdSpine :: NoUConSpine :~: IsUConSpine d us -> r
absurdSpine eq = case eq of {}

-- | A curried type-constructor application cannot join a non-zero-tag former under 'ParNom'.
conAppNotNodeSuccNom ::
    foreach (d1 :: Nat) (as :: List U) (bs :: List U) ->
    JoinNom sig (uConApp d1 as) (UNode (Succ t2) d2 bs) ->
    r
conAppNotNodeSuccNom d1 as bs (Rew.MkJoin x y) = case fromApplyTyNom @(UNode Zero d1 []) as x of
    FromApplyTyNom sf1 sa1 -> case fromNodeNom [] sf1 of
        FromNodeNom ANil2 -> case fromNodeNom bs y of
            FromNodeNom _ -> case starArgsNomTarget as sa1 of
                Is us1 -> absurdSpine (uConSpineConApp d1 us1)

-- | A variable-headed curried type application has no datatype spine.
uConSpineApplyVar :: foreach (x :: Nat) (as :: List U) -> uConSpine (applyTyU (UVar x) as) :~: NoUConSpine
uConSpineApplyVar x as = case uConSpineAccApply (UVar x) as [] of
    Refl -> Refl

-- | Nominal parallel steps from a variable stay at that variable.
fromVarNom :: ParNomStar sig (UVar x) u -> u :~: UVar x
fromVarNom StarRefl = Refl
fromVarNom (StarStep PNVar rest) = fromVarNom rest

-- | A curried type-constructor application cannot join a variable-headed type application under 'ParNom'.
conAppNotVarAppNom ::
    foreach (d :: Nat) (as :: List U) (x :: Nat) (bs :: List U) ->
    JoinNom sig (uConApp d as) (applyTyU (UVar x) bs) ->
    r
conAppNotVarAppNom d as x bs (Rew.MkJoin p1 p2) = case fromApplyTyNom @(UNode Zero d []) as p1 of
    FromApplyTyNom sf1 sa1 -> case fromNodeNom [] sf1 of
        FromNodeNom ANil2 -> case starArgsNomTarget as sa1 of
            Is us1 -> case fromApplyTyNom @(UVar x) bs p2 of
                FromApplyTyNom sf2 sa2 -> case fromVarNom sf2 of
                    Refl -> case starArgsNomTarget bs sa2 of
                        Is us2 -> case uConSpineApplyVar x us2 of
                            Refl -> absurdSpine (uConSpineConApp d us1)

-- | A curried type-constructor application cannot join a value constructor under 'ParNom'.
conAppNotConNom ::
    foreach (d1 :: Nat) (as :: List U) (bs :: List U) ->
    JoinNom sig (uConApp d1 as) (UCon d2 i bs) ->
    r
conAppNotConNom d1 as bs (Rew.MkJoin x y) = case fromApplyTyNom @(UNode Zero d1 []) as x of
    FromApplyTyNom sf1 sa1 -> case fromNodeNom [] sf1 of
        FromNodeNom ANil2 -> case fromConNom bs y of
            FromConNom _ -> case starArgsNomTarget as sa1 of
                Is us1 -> absurdSpine (uConSpineConApp d1 us1)

-- | Steps from a binder keep the binder under 'ParNom'.
data FromBindNom (sig :: Sig) (a :: U) (u :: U) where
    FromBindNom :: ParNomStar sig a b -> FromBindNom sig a (UBind b)

-- | See 'FromBindNom'.
fromBindNom :: ParNomStar sig (UBind a) u -> FromBindNom sig a u
fromBindNom StarRefl = FromBindNom StarRefl
fromBindNom (StarStep (PNBind p) rest) = case fromBindNom rest of
    FromBindNom s -> FromBindNom (StarStep p s)

-- | Two 'ParNom'-joinable binders have joinable bodies.
bindJoinNom :: JoinNom sig (UBind a) (UBind b) -> JoinNom sig a b
bindJoinNom (Rew.MkJoin x y) = case fromBindNom x of
    FromBindNom sa -> case fromBindNom y of
        FromBindNom sb -> Rew.MkJoin sa sb

-- | Steps from 'UNom' keep 'UNom' under 'ParNom'.
data FromNomNom (sig :: Sig) (a :: U) (u :: U) where
    FromNomNom :: ParNomStar sig a b -> FromNomNom sig a (UNom b)

-- | See 'FromNomNom'.
fromNomNom :: ParNomStar sig (UNom a) u -> FromNomNom sig a u
fromNomNom StarRefl = FromNomNom StarRefl
fromNomNom (StarStep (PNNom p) rest) = case fromNomNom rest of
    FromNomNom s -> FromNomNom (StarStep p s)

-- | Two 'ParNom'-joinable 'UNom' terms have joinable payloads.
nomJoinNom :: JoinNom sig (UNom a) (UNom b) -> JoinNom sig a b
nomJoinNom (Rew.MkJoin x y) = case fromNomNom x of
    FromNomNom sa -> case fromNomNom y of
        FromNomNom sb -> Rew.MkJoin sa sb

-- | Pushed arguments of a constructor via @build_kpush_co@ are 'ParNom' steps of its arguments.
parsNomConArgsKPush ::
    foreach (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    ParsNom
        sig
        (conArgsUOrd (slotOrder slots) xs kos es)
        (conArgsUOrd (slotOrder slots) (kpushXs slots c xs kos es) (kpushKos slots c xs kos es) (kpushEs slots c xs kos es))
parsNomConArgsKPush [] _ _ _ _ = PNNil
parsNomConArgsKPush (SEx (KTy KClassSort h) : slots) c (x : xs) kos es = case isLiftedTypeHead h of
    True -> PNCons (parNomRefl (eraseTy x)) (parsNomConArgsKPush slots (CoInst c (CoRefl x)) xs kos es)
    False -> PNCons (parNomRefl (eraseTy x)) (parsNomConArgsKPush slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es)
parsNomConArgsKPush (SEx (KTy KClassSort h) : _) _ [] _ _ = case isLiftedTypeHead h of
    True -> PNNil
    False -> PNNil
parsNomConArgsKPush (SEx (KTy (KClassVal _) _) : slots) c (x : xs) kos es = case eraseUnreflect x of
    Refl -> PNCons (parNomRefl (eraseTy x)) (parsNomConArgsKPush slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es)
parsNomConArgsKPush (SEx (KTy (KClassVal _) _) : _) _ [] _ _ = PNNil
parsNomConArgsKPush (SEx (KFun _ _ _) : slots) c (x : xs) kos es =
    PNCons (parNomRefl (eraseTy x)) (parsNomConArgsKPush slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es)
parsNomConArgsKPush (SEx (KFun _ _ _) : _) _ [] _ _ = PNNil
parsNomConArgsKPush (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es =
    PNCons (parNomRefl (eraseTy x)) (parsNomConArgsKPush slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es)
parsNomConArgsKPush (SEx (KCoFun _ _ _) : _) _ [] _ _ = PNNil
parsNomConArgsKPush (SEq _ _ _ : slots) c xs (ko : kos) es =
    PNCons parNomReflBullet (parsNomConArgsKPush slots (kpushNextEq c ko) xs kos es)
parsNomConArgsKPush (SEq _ _ _ : _) _ _ [] _ = PNNil
parsNomConArgsKPush (SEqR _ : slots) c xs (_ : kos) es =
    PNCons parNomReflBullet (parsNomConArgsKPush slots (CoCod (CoCod c)) xs kos es)
parsNomConArgsKPush (SEqR _ : _) _ _ [] _ = PNNil
parsNomConArgsKPush (SPrimField _ : slots) c xs kos (e : es) =
    PNCons (parNomRefl (ULam (shiftU Zero (eraseE e)))) (parsNomConArgsKPush slots c xs kos es)
parsNomConArgsKPush (SPrimField _ : _) _ _ _ [] = PNNil
parsNomConArgsKPush (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es =
    PNCons parNomReflBullet (parsNomConArgsKPush slots (CoSizeArrCod c) xs kos es)
parsNomConArgsKPush (SSizeOrd _ _ _ _ : _) _ _ [] _ = PNNil
parsNomConArgsKPush (SField _ _ : slots) c xs kos (e : es) =
    PNCons (parNomRefl (eraseE e)) (parsNomConArgsKPush slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es)
parsNomConArgsKPush (SField _ _ : _) _ _ _ [] = PNNil

-- | Representationally pushed arguments of a constructor are 'ParNom' steps of its arguments.
parsNomConArgsPushR ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xsAll :: List Ty) (kosAll :: List RArg) (esAll :: List Expr) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) ->
    ParsNom
        sig
        (conArgsUOrd ord xs kos es)
        ( conArgsUOrd
            ord
            (pushXsOrdR ord j rco xs k xsAll kosAll esAll)
            (pushKosOrdR ord j rco xsAll k kos es kosAll esAll)
            (pushEsOrdR ord j rco xsAll k kos es kosAll esAll)
        )
parsNomConArgsPushR [] _ _ _ _ _ _ _ _ _ = PNNil
parsNomConArgsPushR (TagTy : ord) j rco xsAll kosAll esAll (x : xs) k kos es =
    PNCons (parNomRefl (eraseTy x)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs k kos es)
parsNomConArgsPushR (TagTy : ord) j rco xsAll kosAll esAll [] k kos es = case pushXsOrdRNil ord j rco k xsAll kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagTyK : ord) j rco xsAll kosAll esAll (x : xs) k kos es = case eraseUnreflect x of
    Refl -> PNCons (parNomRefl (eraseTy x)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPushR (TagTyK : ord) j rco xsAll kosAll esAll [] k kos es = case pushXsOrdRNil ord j rco (Succ k) xsAll kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagTyArr : ord) j rco xsAll kosAll esAll (x : xs) k kos es =
    PNCons (parNomRefl (eraseTy x)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPushR (TagTyArr : ord) j rco xsAll kosAll esAll [] k kos es = case pushXsOrdRNil ord j rco (Succ k) xsAll kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagCo : ord) j rco xsAll kosAll esAll xs k (_ : kos) es =
    PNCons parNomReflBullet (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ (Succ k)) kos es)
parsNomConArgsPushR (TagCo : ord) j rco xsAll kosAll esAll xs k [] es = case pushKosOrdRNil ord j rco xsAll (Succ (Succ k)) es kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagTm : ord) j rco xsAll kosAll esAll xs k kos (e : es) =
    PNCons (parNomRefl (eraseE e)) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPushR (TagPrim : ord) j rco xsAll kosAll esAll xs k kos (e : es) =
    PNCons (parNomRefl (ULam (shiftU Zero (eraseE e)))) (parsNomConArgsPushR ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsNomConArgsPushR (TagTm : ord) j rco xsAll kosAll esAll xs k kos [] = case pushEsOrdRNil ord j rco xsAll (Succ k) kos kosAll esAll of
    Refl -> PNNil
parsNomConArgsPushR (TagPrim : ord) j rco xsAll kosAll esAll xs k kos [] = case pushEsOrdRNil ord j rco xsAll (Succ k) kos kosAll esAll of
    Refl -> PNNil

-- | Substitute the observed literal into the selected case body.
parLitCase ::
    foreach (l :: PrimLit) (keys :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    ParNom
        sig
        (UCaseLit (ULit l) keys (eraseEs arms) (eraseE def))
        (eraseE (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)))
parLitCase l keys arms def = case eraseSubstE Zero (RANom (CoRefl unitBody)) (ELit l) (branchAt (findLit l keys) arms def) of
    Refl -> case eraseBranchAt (findLit l keys) arms def of
        Refl -> PNMatchLit (parNomRefls (eraseEs arms)) (parNomRefl (eraseE def))

-- | Lift nominal steps under a lambda.
lamNomStar :: ParNomStar sig a b -> ParNomStar sig (ULam a) (ULam b)
lamNomStar StarRefl = StarRefl
lamNomStar (StarStep p rest) = StarStep (PNLam p) (lamNomStar rest)

-- | Lift nominal steps on the function of a bullet application.
appNomLeftBullet :: ParNomStar sig f g -> ParNomStar sig (UApp f uBullet) (UApp g uBullet)
appNomLeftBullet StarRefl = StarRefl
appNomLeftBullet (StarStep p rest) = StarStep (PNApp p parNomReflBullet) (appNomLeftBullet rest)

-- | Lift a single 'ParNom' step under 'wrapULams'.
parNomWrapULams :: foreach (m :: Nat) -> ParNom sig a b -> ParNom sig (wrapULams m a) (wrapULams m b)
parNomWrapULams Zero p = p
parNomWrapULams (Succ m) p = PNLam (parNomWrapULams m p)

-- | Lift a single 'ParNom' step under 'shiftUN'.
parNomShiftUN :: foreach (k :: Nat) (n :: Nat) (u :: U) -> ParNom sig u u' -> ParNom sig (shiftUN k n u) (shiftUN k n u')
parNomShiftUN _ Zero _ p = p
parNomShiftUN k (Succ n) u p = parNomShift k (shiftUN k n u) (parNomShiftUN k n u p)

-- | Lift a single 'ParNom' step through 'eraseCloseCoU'.
parNomCloseCoU ::
    foreach (tgt :: CloseCoTarget) (u :: U) ->
    ParNom sig u u' ->
    ParNom sig (eraseCloseCoU tgt u) (eraseCloseCoU tgt u')
parNomCloseCoU (CCTDelay _ _) u p =
    PNLam
        ( PNApp
            ( PNApp
                (PNLam (parNomShift (Succ Zero) u p))
                (PNNode (PNCons (PNNom PNVar) PNNil))
            )
            PNVar
        )
parNomCloseCoU (CCTArr _ _ _ _ tgt) u p =
    PNLam
        ( parNomCloseCoU
            tgt
            (UApp (shiftU (Succ Zero) u) (UVar (Succ Zero)))
            (PNApp (parNomShift (Succ Zero) u p) PNVar)
        )
parNomCloseCoU (CCTCon d _ _ plans) u p =
    PNCase
        (PNApp (PNLam p) (PNNode PNNil))
        (parNomCloseCoCaseAlts d (planLengths plans) Zero u p plans)

parNomCloseCoAltArgs ::
    foreach (arities :: List Nat) (m :: Nat) (c :: Nat) (u :: U) ->
    ParNom sig u u' ->
    foreach (plan :: List CloseCoSlot) ->
    ParsNom sig (closeCoAltArgs arities m c u plan) (closeCoAltArgs arities m c u' plan)
parNomCloseCoAltArgs _ _ _ _ _ [] = PNNil
parNomCloseCoAltArgs arities m c u p (CCSlotFresh : rest) =
    PNCons PNVar (parNomCloseCoAltArgs arities m c u p rest)
parNomCloseCoAltArgs arities m c u p (CCSlotClose tgt : rest) =
    PNCons
        ( parNomCloseCoU
            tgt
            (UCase (shiftUN (Succ Zero) m u) (projAlts arities c (lenPlan rest)))
            (PNCase (parNomShiftUN (Succ Zero) m u p) (parNomRefls (projAlts arities c (lenPlan rest))))
        )
        (parNomCloseCoAltArgs arities m c u p rest)

parNomCloseCoCaseAlts ::
    forall sig u'.
    foreach (d :: Nat) (arities :: List Nat) (c :: Nat) (u :: U) ->
    ParNom sig u u' ->
    foreach (plans :: List (List CloseCoSlot)) ->
    ParsNom sig (closeCoCaseAlts d arities c u plans) (closeCoCaseAlts d arities c u' plans)
parNomCloseCoCaseAlts _ _ _ _ _ [] = PNNil
parNomCloseCoCaseAlts d arities c u p (plan : plans) =
    PNCons
        ( parNomWrapULams
            (lenPlan plan)
            ( PNCon (parNomCloseCoAltArgs arities (lenPlan plan) c u p plan) ::
                ParNom
                    sig
                    (UCon (Succ d) c (closeCoAltArgs arities (lenPlan plan) c u plan))
                    (UCon (Succ d) c (closeCoAltArgs arities (lenPlan plan) c u' plan))
            )
        )
        (parNomCloseCoCaseAlts d arities (Succ c) u p plans)

-- | Lift a 'ParNomStar' reduction through 'eraseCloseCoU'.
starNomCloseCoU ::
    forall sig u'.
    foreach (tgt :: CloseCoTarget) (u :: U) ->
    ParNomStar sig u u' ->
    ParNomStar sig (eraseCloseCoU tgt u) (eraseCloseCoU tgt u')
starNomCloseCoU _ _ StarRefl = StarRefl
starNomCloseCoU tgt u (StarStep p rest) = case parNomTarget u p of
    Is u1 -> StarStep (parNomCloseCoU tgt u p) (starNomCloseCoU tgt u1 rest)

-- | Joinable bodies give a joinable 'eraseCloseCoU' under 'ParNom'.
joinNomCloseCoU ::
    foreach (tgt :: CloseCoTarget) (a :: U) (b :: U) ->
    JoinNom sig a b ->
    JoinNom sig (eraseCloseCoU tgt a) (eraseCloseCoU tgt b)
joinNomCloseCoU tgt a b (Rew.MkJoin x y) = Rew.MkJoin (starNomCloseCoU tgt a x) (starNomCloseCoU tgt b y)

-- | Pushing 'SubCov' or 'SubContra' into constructor arguments leaves their erasure unchanged.
erasePushSizeSubConArgs ::
    foreach (sig :: Sig) (dir :: VarianceDir) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ev :: SizeOrdEv) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    conArgsUOrd (slotOrder slots) xs (pushSizeSubKos dir x envA envB ev slots xs kos es) (pushSizeSubEs sig dir x envA envB ev slots xs kos es)
        :~: conArgsUOrd (slotOrder slots) xs kos es
erasePushSizeSubConArgs _ _ _ _ _ _ [] _ _ _ = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEx (KTy KClassSort h) : slots) (ty : xs) kos es = case isLiftedTypeHead h of
    True -> case erasePushSizeSubConArgs sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es of Refl -> Refl
    False -> case erasePushSizeSubConArgs sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SEx (KTy KClassSort h) : _) [] _ _ = case isLiftedTypeHead h of
    True -> Refl
    False -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEx (KTy (KClassVal _) _) : slots) (ty : xs) kos es =
    case erasePushSizeSubConArgs sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SEx (KTy (KClassVal _) _) : _) [] _ _ = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEx (KFun _ _ _) : slots) (ty : xs) kos es =
    case erasePushSizeSubConArgs sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SEx (KFun _ _ _) : _) [] _ _ = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEx (KCoFun _ _ _) : slots) (ty : xs) kos es =
    case erasePushSizeSubConArgs sig dir (Succ x) (ArgTy ty : envA) (ArgTy ty : envB) ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SEx (KCoFun _ _ _) : _) [] _ _ = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEq _ _ _ : slots) xs (RANom c : kos) es =
    case erasePushSizeSubConArgs sig dir (Succ x) (ArgCo c : envA) (ArgCo c : envB) ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEq _ _ _ : slots) xs (RARep _ : kos) es =
    case erasePushSizeSubConArgs sig dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEq _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    case erasePushSizeSubConArgs sig dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeOrd _ : kos) es =
    case erasePushSizeSubConArgs sig dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEq _ _ _ : slots) xs (RASizeSub _ : kos) es =
    case erasePushSizeSubConArgs sig dir (Succ x) envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SEq _ _ _ : _) _ [] _ = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SEqR _ : slots) xs (_ : kos) es =
    case erasePushSizeSubConArgs sig dir x envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SEqR _ : _) _ [] _ = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SPrimField _ : slots) xs kos (_ : es) =
    case erasePushSizeSubConArgs sig dir x envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SPrimField _ : _) _ _ [] = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es =
    case erasePushSizeSubConArgs sig dir x envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RANom _ : kos) es =
    case erasePushSizeSubConArgs sig dir x envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RARep _ : kos) es =
    case erasePushSizeSubConArgs sig dir x envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RAPhant _ _ : kos) es =
    case erasePushSizeSubConArgs sig dir x envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SSizeOrd _ _ _ _ : slots) xs (RASizeSub _ : kos) es =
    case erasePushSizeSubConArgs sig dir x envA envB ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SSizeOrd _ _ _ _ : _) _ [] _ = Refl
erasePushSizeSubConArgs sig dir x envA envB ev (SField _ f : slots) xs kos (e : es) =
    case freshFlagTy x f of
        True -> case erasePushSizeSubConArgs sig dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es of Refl -> Refl
        False -> case erasePushSizeSubConArgs sig dir (Succ x) (ArgTy (reflect e) : envA) (ArgTy (reflect e) : envB) ev slots xs kos es of Refl -> Refl
erasePushSizeSubConArgs _ _ _ _ _ _ (SField _ _ : _) _ _ [] = Refl

-- | Length of a list of erased terms.
lenUs :: List U -> Nat
lenUs [] = Zero
lenUs (_ : us) = Succ (lenUs us)

-- | Right identity of 'addR'.
addRZero :: foreach (n :: Nat) -> addR n Zero :~: n
addRZero Zero = Refl
addRZero (Succ n) = case addRSucc n Zero of
    Refl -> case addRZero n of Refl -> Refl

-- | Thickening an index against itself returns 'Nothing'.
thickSelf :: foreach (n :: Nat) -> thick n n :~: Nothing
thickSelf Zero = Refl
thickSelf (Succ n) = case thickSelf n of Refl -> Refl

-- | 'shiftUN0' coincides with @shiftUN Zero@.
shiftUN0IsZero :: foreach (n :: Nat) (u :: U) -> shiftUN0 n u :~: shiftUN Zero n u
shiftUN0IsZero Zero _ = Refl
shiftUN0IsZero (Succ n) u = case shiftUN0IsZero n u of Refl -> Refl

-- | 'lenUs' is invariant under substitution.
lenUsSubst :: foreach (c :: Nat) (s :: U) (us :: List U) -> lenUs (substUs c s us) :~: lenUs us
lenUsSubst _ _ [] = Refl
lenUsSubst c s (_ : us) = case lenUsSubst c s us of Refl -> Refl

-- | A matched 'CloseCoSlot' plan has the same length as the erased constructor arguments.
planMatchesLen ::
    foreach (plan :: List CloseCoSlot) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    planMatchesArgs plan ord xs kos es :~: True ->
    lenUs (conArgsUOrd ord xs kos es) :~: lenPlan plan
planMatchesLen [] [] [] [] [] _ = Refl
planMatchesLen [] [] (_ : _) _ _ eq = case eq of {}
planMatchesLen [] [] [] (_ : _) _ eq = case eq of {}
planMatchesLen [] [] [] [] (_ : _) eq = case eq of {}
planMatchesLen [] (_ : _) _ _ _ eq = case eq of {}
planMatchesLen (_ : _) [] _ _ _ eq = case eq of {}
planMatchesLen (CCSlotFresh : plan) (TagTy : ord) (_ : xs) kos es eq = case planMatchesLen plan ord xs kos es eq of Refl -> Refl
planMatchesLen (CCSlotFresh : _) (TagTy : _) [] _ _ eq = case eq of {}
planMatchesLen (CCSlotClose _ : _) (TagTy : _) _ _ _ eq = case eq of {}
planMatchesLen (CCSlotFresh : plan) (TagTyK : ord) (_ : xs) kos es eq = case planMatchesLen plan ord xs kos es eq of Refl -> Refl
planMatchesLen (CCSlotFresh : _) (TagTyK : _) [] _ _ eq = case eq of {}
planMatchesLen (CCSlotClose _ : _) (TagTyK : _) _ _ _ eq = case eq of {}
planMatchesLen (CCSlotFresh : plan) (TagTyArr : ord) (_ : xs) kos es eq = case planMatchesLen plan ord xs kos es eq of Refl -> Refl
planMatchesLen (CCSlotFresh : _) (TagTyArr : _) [] _ _ eq = case eq of {}
planMatchesLen (CCSlotClose _ : _) (TagTyArr : _) _ _ _ eq = case eq of {}
planMatchesLen (CCSlotFresh : plan) (TagCo : ord) xs (_ : kos) es eq = case planMatchesLen plan ord xs kos es eq of Refl -> Refl
planMatchesLen (CCSlotFresh : _) (TagCo : _) _ [] _ eq = case eq of {}
planMatchesLen (CCSlotClose _ : _) (TagCo : _) _ _ _ eq = case eq of {}
planMatchesLen (CCSlotFresh : plan) (TagPrim : ord) xs kos (_ : es) eq = case planMatchesLen plan ord xs kos es eq of Refl -> Refl
planMatchesLen (CCSlotFresh : _) (TagPrim : _) _ _ [] eq = case eq of {}
planMatchesLen (CCSlotClose _ : _) (TagPrim : _) _ _ _ eq = case eq of {}
planMatchesLen (CCSlotFresh : plan) (TagTm : ord) xs kos (_ : es) eq = case planMatchesLen plan ord xs kos es eq of Refl -> Refl
planMatchesLen (CCSlotFresh : _) (TagTm : _) _ _ [] eq = case eq of {}
planMatchesLen (CCSlotClose _ : plan) (TagTm : ord) xs kos (_ : es) eq = case planMatchesLen plan ord xs kos es eq of Refl -> Refl
planMatchesLen (CCSlotClose _ : _) (TagTm : _) _ _ [] eq = case eq of {}

-- | Iterated substitution matching beta-reduction of @applyU (wrapULams (lenUs vs) body) vs@.
substWrapArgs :: List U -> U -> U
substWrapArgs [] body = body
substWrapArgs (v : vs) body = substWrapArgs vs (substU (lenUs vs) (shiftUN0 (lenUs vs) v) body)

-- | List version of 'substWrapArgs'.
substWrapArgsUs :: List U -> List U -> List U
substWrapArgsUs [] bs = bs
substWrapArgsUs (v : vs) bs = substWrapArgsUs vs (substUs (lenUs vs) (shiftUN0 (lenUs vs) v) bs)

substWrapArgsCon ::
    foreach (vs :: List U) (d :: Nat) (c :: Nat) (bs :: List U) ->
    substWrapArgs vs (UCon d c bs) :~: UCon d c (substWrapArgsUs vs bs)
substWrapArgsCon [] _ _ _ = Refl
substWrapArgsCon (v : vs) d c bs = substWrapArgsCon vs d c (substUs (lenUs vs) (shiftUN0 (lenUs vs) v) bs)

substWrapArgsNil :: foreach (vs :: List U) -> substWrapArgsUs vs [] :~: []
substWrapArgsNil [] = Refl
substWrapArgsNil (_ : vs) = substWrapArgsNil vs

substWrapArgsCons ::
    foreach (vs :: List U) (b :: U) (bs :: List U) ->
    substWrapArgsUs vs (b : bs) :~: substWrapArgs vs b : substWrapArgsUs vs bs
substWrapArgsCons [] _ _ = Refl
substWrapArgsCons (v : vs) b bs = substWrapArgsCons vs (substU (lenUs vs) (shiftUN0 (lenUs vs) v) b) (substUs (lenUs vs) (shiftUN0 (lenUs vs) v) bs)

-- | Beta-reduce a multi-lambda wrapper applied to a list of arguments.
applyWrapULams ::
    foreach (vs :: List U) (body :: U) ->
    ParNomStar sig (applyU (wrapULams (lenUs vs) body) vs) (substWrapArgs vs body)
applyWrapULams [] _ = StarRefl
applyWrapULams (v : vs) body =
    case substWrapULams (lenUs vs) Zero v body of
        Refl -> case addRZero (lenUs vs) of
            Refl ->
                starTrans
                    (applyNomLeft vs (starSingle (PNBeta (parNomRefl (wrapULams (lenUs vs) body)) (parNomRefl v))))
                    (applyWrapULams vs (substU (lenUs vs) (shiftUN0 (lenUs vs) v) body))

-- | 'substWrapArgs' cancels @lenUs vs@ shifts at zero.
substWrapArgsShift0 ::
    foreach (vs :: List U) (w :: U) ->
    substWrapArgs vs (shiftUN Zero (lenUs vs) w) :~: w
substWrapArgsShift0 [] _ = Refl
substWrapArgsShift0 (v : vs) w =
    case addRZero (lenUs vs) of
        Refl -> case substShiftUNTop Zero (lenUs vs) (shiftUN0 (lenUs vs) v) w of
            Refl -> substWrapArgsShift0 vs w

-- | Lower bound on the length of an appended list.
leLenAppendR :: foreach (pre :: List U) (post :: List U) -> LE (lenUs post) (lenUs (appendUs pre post))
leLenAppendR [] post = leRefl (lenUs post)
leLenAppendR (_ : pre) post = leTrans (leLenAppendR pre post) (leSuccR (leRefl (lenUs (appendUs pre post))))

-- | 'substWrapArgs' projects the element at de Bruijn index @lenUs post@.
substWrapArgsVar ::
    foreach (pre :: List U) (v :: U) (post :: List U) ->
    substWrapArgs (appendUs pre (v : post)) (UVar (lenUs post)) :~: v
substWrapArgsVar [] v post =
    case thickSelf (lenUs post) of
        Refl -> case shiftUN0IsZero (lenUs post) v of
            Refl -> substWrapArgsShift0 post v
substWrapArgsVar (_ : pre) v post =
    case thickLtE (leLenAppendR pre (v : post)) of
        Refl -> substWrapArgsVar pre v post

-- | 'substWrapArgs' cancels the @lenUs vs@ inner shifts inside a 'CCSlotClose' projection.
substWrapArgsCloseCo ::
    foreach (vs :: List U) (tgt :: CloseCoTarget) (arities :: List Nat) (c :: Nat) (idx :: Nat) (u :: U) ->
    (foreach (m' :: Nat) -> Lookup arities c m' -> LE (Succ idx) m') ->
    substWrapArgs vs (eraseCloseCoU tgt (UCase (shiftUN (Succ Zero) (lenUs vs) u) (projAlts arities c idx)))
        :~: eraseCloseCoU tgt (UCase u (projAlts arities c idx))
substWrapArgsCloseCo [] _ _ _ _ _ _ = Refl
substWrapArgsCloseCo (v : vs) tgt arities c idx u ok =
    let k = lenUs vs
        s = shiftUN0 k v
     in case substEraseCloseCoU k s tgt (UCase (shiftUN (Succ Zero) (Succ k) u) (projAlts arities c idx)) of
            Refl -> case addRSucc k Zero of
                Refl -> case addRZero k of
                    Refl -> case substShiftUNTop (Succ Zero) k (shiftU Zero s) u of
                        Refl -> case substProjAlts (Succ k) (shiftU Zero s) arities c idx ok of
                            Refl -> substWrapArgsCloseCo vs tgt arities c idx u ok

-- | Looking up a plan yields the corresponding arity in 'planLengths'.
lookupPlanLengths ::
    foreach (plans :: List (List CloseCoSlot)) (c :: Nat) (plan :: List CloseCoSlot) ->
    Lookup plans c plan ->
    Lookup (planLengths plans) c (lenPlan plan)
lookupPlanLengths (_ : _) Zero _ LHere = LHere
lookupPlanLengths (_ : plans) (Succ c) plan (LThere l) = LThere (lookupPlanLengths plans c plan l)

-- | Looking up constructor @c@ in 'closeCoCaseAlts' yields its wrapped constructor alternative.
nthCloseCoCaseAlts ::
    foreach (d :: Nat) (arities :: List Nat) (off :: Nat) (u :: U) (plans :: List (List CloseCoSlot)) (c :: Nat) (plan :: List CloseCoSlot) ->
    Lookup plans c plan ->
    nthU (closeCoCaseAlts d arities off u plans) c
        :~: wrapULams (lenPlan plan) (UCon (Succ d) (addR c off) (closeCoAltArgs arities (lenPlan plan) (addR c off) u plan))
nthCloseCoCaseAlts _ _ _ _ (_ : _) Zero _ LHere = Refl
nthCloseCoCaseAlts d arities off u (_ : plans) (Succ c) plan (LThere l) =
    nthCloseCoCaseAlts d arities (Succ off) u plans c plan l

-- | Looking up constructor @c@ in 'projAlts' yields the projection lambda wrapper.
nthProjAlts ::
    foreach (arities :: List Nat) (c :: Nat) (m :: Nat) (idx :: Nat) ->
    Lookup arities c m ->
    nthU (projAlts arities c idx) c :~: wrapULams m (UVar idx)
nthProjAlts (_ : _) Zero _ _ LHere = Refl
nthProjAlts (_ : arities) (Succ c) m idx (LThere l) = nthProjAlts arities c m idx l

-- | Appending a singleton onto the left prefix shifts one element across 'appendUs'.
appendUsSnoc :: foreach (pre :: List U) (x :: U) (post :: List U) -> appendUs (appendUs pre [x]) post :~: appendUs pre (x : post)
appendUsSnoc [] _ _ = Refl
appendUsSnoc (_ : pre) x post = case appendUsSnoc pre x post of Refl -> Refl

-- | Reduce each field of a 'CCTCon' closing alternative to the pushed constructor fields.
closeCoAltArgsStar ::
    foreach (sig :: Sig) (d :: Nat) (c :: Nat) (arities :: List Nat) (m :: Nat) (preU :: List U) (preU0 :: List U) (plan :: List CloseCoSlot) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    planMatchesArgs plan ord xs kos es :~: True ->
    lenUs (appendUs preU (conArgsUOrd ord xs kos es)) :~: m ->
    lenUs (appendUs preU0 (substUs Zero (eraseTy TSize0) (conArgsUOrd ord xs kos es))) :~: m ->
    Lookup arities c m ->
    LE (lenPlan plan) m ->
    StarArgsNom
        sig
        ( substWrapArgsUs
            (appendUs preU0 (substUs Zero (eraseTy TSize0) (conArgsUOrd ord xs kos es)))
            (closeCoAltArgs arities m c (UCon (Succ d) c (appendUs preU (conArgsUOrd ord xs kos es))) plan)
        )
        (conArgsUOrd ord (pushCloseCoXs plan ord xs) (pushCloseCoKos plan ord kos) (pushCloseCoEs plan ord es))
closeCoAltArgsStar _ _ _ _ _ _ preU0 [] [] [] [] [] _ _ _ _ _ =
    case substWrapArgsNil (appendUs preU0 []) of Refl -> ANil2
closeCoAltArgsStar _ _ _ _ _ _ _ [] [] (_ : _) _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ [] [] [] (_ : _) _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ [] [] [] [] (_ : _) eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ [] (_ : _) _ _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ (_ : _) [] _ _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar sig d c arities m preU preU0 (CCSlotFresh : plan) (TagTy : ord) (x : xs) kos es eq lenA lenA0 larity le =
    let u0 = eraseTy TSize0
        restU = conArgsUOrd ord xs kos es
        restU0 = substUs Zero u0 restU
        allU = appendUs preU (eraseTy x : restU)
        allU0 = appendUs preU0 (substU Zero u0 (eraseTy x) : restU0)
     in case substWrapArgsCons allU0 (UVar (lenPlan plan)) (closeCoAltArgs arities m c (UCon (Succ d) c allU) plan) of
            Refl -> case planMatchesLen plan ord xs kos es eq of
                Refl -> case lenUsSubst Zero u0 restU of
                    Refl -> case substWrapArgsVar preU0 (substU Zero u0 (eraseTy x)) restU0 of
                        Refl -> case eraseSubstTy Zero (RANom (CoRefl unitBody)) (unreflect TSize0) x of
                            Refl -> case appendUsSnoc preU (eraseTy x) restU of
                                Refl -> case appendUsSnoc preU0 (substU Zero u0 (eraseTy x)) restU0 of
                                    Refl ->
                                        ACons2
                                            StarRefl
                                            (closeCoAltArgsStar sig d c arities m (appendUs preU [eraseTy x]) (appendUs preU0 [substU Zero u0 (eraseTy x)]) plan ord xs kos es eq lenA lenA0 larity (leTrans (leSuccR (leRefl (lenPlan plan))) le))
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotFresh : _) (TagTy : _) [] _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotClose _ : _) (TagTy : _) _ _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar sig d c arities m preU preU0 (CCSlotFresh : plan) (TagTyK : ord) (x : xs) kos es eq lenA lenA0 larity le =
    let u0 = eraseTy TSize0
        restU = conArgsUOrd ord xs kos es
        restU0 = substUs Zero u0 restU
        allU = appendUs preU (eraseTy x : restU)
        allU0 = appendUs preU0 (substU Zero u0 (eraseTy x) : restU0)
     in case substWrapArgsCons allU0 (UVar (lenPlan plan)) (closeCoAltArgs arities m c (UCon (Succ d) c allU) plan) of
            Refl -> case planMatchesLen plan ord xs kos es eq of
                Refl -> case lenUsSubst Zero u0 restU of
                    Refl -> case substWrapArgsVar preU0 (substU Zero u0 (eraseTy x)) restU0 of
                        Refl -> case eraseSubstTy Zero (RANom (CoRefl unitBody)) (unreflect TSize0) x of
                            Refl -> case appendUsSnoc preU (eraseTy x) restU of
                                Refl -> case appendUsSnoc preU0 (substU Zero u0 (eraseTy x)) restU0 of
                                    Refl ->
                                        ACons2
                                            StarRefl
                                            (closeCoAltArgsStar sig d c arities m (appendUs preU [eraseTy x]) (appendUs preU0 [substU Zero u0 (eraseTy x)]) plan ord xs kos es eq lenA lenA0 larity (leTrans (leSuccR (leRefl (lenPlan plan))) le))
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotFresh : _) (TagTyK : _) [] _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotClose _ : _) (TagTyK : _) _ _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar sig d c arities m preU preU0 (CCSlotFresh : plan) (TagTyArr : ord) (x : xs) kos es eq lenA lenA0 larity le =
    let u0 = eraseTy TSize0
        restU = conArgsUOrd ord xs kos es
        restU0 = substUs Zero u0 restU
        allU = appendUs preU (eraseTy x : restU)
        allU0 = appendUs preU0 (substU Zero u0 (eraseTy x) : restU0)
     in case substWrapArgsCons allU0 (UVar (lenPlan plan)) (closeCoAltArgs arities m c (UCon (Succ d) c allU) plan) of
            Refl -> case planMatchesLen plan ord xs kos es eq of
                Refl -> case lenUsSubst Zero u0 restU of
                    Refl -> case substWrapArgsVar preU0 (substU Zero u0 (eraseTy x)) restU0 of
                        Refl -> case eraseSubstTy Zero (RANom (CoRefl unitBody)) (unreflect TSize0) x of
                            Refl -> case appendUsSnoc preU (eraseTy x) restU of
                                Refl -> case appendUsSnoc preU0 (substU Zero u0 (eraseTy x)) restU0 of
                                    Refl ->
                                        ACons2
                                            StarRefl
                                            (closeCoAltArgsStar sig d c arities m (appendUs preU [eraseTy x]) (appendUs preU0 [substU Zero u0 (eraseTy x)]) plan ord xs kos es eq lenA lenA0 larity (leTrans (leSuccR (leRefl (lenPlan plan))) le))
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotFresh : _) (TagTyArr : _) [] _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotClose _ : _) (TagTyArr : _) _ _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar sig d c arities m preU preU0 (CCSlotFresh : plan) (TagCo : ord) xs (_ : kos) es eq lenA lenA0 larity le =
    let u0 = eraseTy TSize0
        b = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero []
        restU = conArgsUOrd ord xs kos es
        restU0 = substUs Zero u0 restU
        allU = appendUs preU (b : restU)
        allU0 = appendUs preU0 (b : restU0)
     in case substWrapArgsCons allU0 (UVar (lenPlan plan)) (closeCoAltArgs arities m c (UCon (Succ d) c allU) plan) of
            Refl -> case planMatchesLen plan ord xs kos es eq of
                Refl -> case lenUsSubst Zero u0 restU of
                    Refl -> case substWrapArgsVar preU0 b restU0 of
                        Refl -> case appendUsSnoc preU b restU of
                            Refl -> case appendUsSnoc preU0 b restU0 of
                                Refl ->
                                    ACons2
                                        StarRefl
                                        (closeCoAltArgsStar sig d c arities m (appendUs preU [b]) (appendUs preU0 [b]) plan ord xs kos es eq lenA lenA0 larity (leTrans (leSuccR (leRefl (lenPlan plan))) le))
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotFresh : _) (TagCo : _) _ [] _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotClose _ : _) (TagCo : _) _ _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar sig d c arities m preU preU0 (CCSlotFresh : plan) (TagPrim : ord) xs kos (e : es) eq lenA lenA0 larity le =
    let u0 = eraseTy TSize0
        h = ULam (shiftU Zero (eraseE e))
        h0 = substU Zero u0 h
        restU = conArgsUOrd ord xs kos es
        restU0 = substUs Zero u0 restU
        allU = appendUs preU (h : restU)
        allU0 = appendUs preU0 (h0 : restU0)
     in case substWrapArgsCons allU0 (UVar (lenPlan plan)) (closeCoAltArgs arities m c (UCon (Succ d) c allU) plan) of
            Refl -> case planMatchesLen plan ord xs kos es eq of
                Refl -> case lenUsSubst Zero u0 restU of
                    Refl -> case substWrapArgsVar preU0 h0 restU0 of
                        Refl -> case shiftSubstU Zero Zero LEZero u0 (eraseE e) of
                            Refl -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (unreflect TSize0) e of
                                Refl -> case appendUsSnoc preU h restU of
                                    Refl -> case appendUsSnoc preU0 h0 restU0 of
                                        Refl ->
                                            ACons2
                                                StarRefl
                                                (closeCoAltArgsStar sig d c arities m (appendUs preU [h]) (appendUs preU0 [h0]) plan ord xs kos es eq lenA lenA0 larity (leTrans (leSuccR (leRefl (lenPlan plan))) le))
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotFresh : _) (TagPrim : _) _ _ [] eq _ _ _ _ = case eq of {}
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotClose _ : _) (TagPrim : _) _ _ _ eq _ _ _ _ = case eq of {}
closeCoAltArgsStar sig d c arities m preU preU0 (CCSlotFresh : plan) (TagTm : ord) xs kos (e : es) eq lenA lenA0 larity le =
    let u0 = eraseTy TSize0
        h = eraseE e
        h0 = substU Zero u0 h
        restU = conArgsUOrd ord xs kos es
        restU0 = substUs Zero u0 restU
        allU = appendUs preU (h : restU)
        allU0 = appendUs preU0 (h0 : restU0)
     in case substWrapArgsCons allU0 (UVar (lenPlan plan)) (closeCoAltArgs arities m c (UCon (Succ d) c allU) plan) of
            Refl -> case planMatchesLen plan ord xs kos es eq of
                Refl -> case lenUsSubst Zero u0 restU of
                    Refl -> case substWrapArgsVar preU0 h0 restU0 of
                        Refl -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (unreflect TSize0) e of
                            Refl -> case appendUsSnoc preU h restU of
                                Refl -> case appendUsSnoc preU0 h0 restU0 of
                                    Refl ->
                                        ACons2
                                            StarRefl
                                            (closeCoAltArgsStar sig d c arities m (appendUs preU [h]) (appendUs preU0 [h0]) plan ord xs kos es eq lenA lenA0 larity (leTrans (leSuccR (leRefl (lenPlan plan))) le))
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotFresh : _) (TagTm : _) _ _ [] eq _ _ _ _ = case eq of {}
closeCoAltArgsStar sig d c arities m preU preU0 (CCSlotClose tgt : plan) (TagTm : ord) xs kos (e : es) eq lenA lenA0 larity le =
    let u0 = eraseTy TSize0
        h = eraseE e
        h0 = substU Zero u0 h
        restU = conArgsUOrd ord xs kos es
        restU0 = substUs Zero u0 restU
        allU = appendUs preU (h : restU)
        allU0 = appendUs preU0 (h0 : restU0)
        idx = lenPlan plan
        proj = projAlts arities c idx
     in case substWrapArgsCons allU0 (eraseCloseCoU tgt (UCase (shiftUN (Succ Zero) m (UCon (Succ d) c allU)) proj)) (closeCoAltArgs arities m c (UCon (Succ d) c allU) plan) of
            Refl -> case appendUsSnoc preU h restU of
                Refl -> case appendUsSnoc preU0 h0 restU0 of
                    Refl ->
                        ACons2
                            ( case lenA0 of
                                Refl -> case substWrapArgsCloseCo allU0 tgt arities c idx (UCon (Succ d) c allU) (\m' l' -> case lookupUnique larity l' of Refl -> le) of
                                    Refl ->
                                        starNomCloseCoU
                                            @sig
                                            @(eraseE e)
                                            tgt
                                            (UCase (UCon (Succ d) c allU) proj)
                                            ( case nthProjAlts arities c m idx larity of
                                                Refl -> case lenA of
                                                    Refl -> case planMatchesLen plan ord xs kos es eq of
                                                        Refl -> case substWrapArgsVar preU h restU of
                                                            Refl ->
                                                                StarStep
                                                                    (PNMatch (parNomRefls allU) (parNomRefls proj))
                                                                    (applyWrapULams allU (UVar idx))
                                            )
                            )
                            (closeCoAltArgsStar sig d c arities m (appendUs preU [h]) (appendUs preU0 [h0]) plan ord xs kos es eq lenA lenA0 larity (leTrans (leSuccR (leRefl idx)) le))
closeCoAltArgsStar _ _ _ _ _ _ _ (CCSlotClose _ : _) (TagTm : _) _ _ [] eq _ _ _ _ = case eq of {}

-- | Multi-step nominal erasure proof for 'SCloseCoCon'.
closeCoConStar ::
    foreach (sig :: Sig) (d :: Nat) (c :: Nat) (pre :: List Ty) (post :: List Ty) (plans :: List (List CloseCoSlot)) (plan :: List CloseCoSlot) (args :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Lookup plans c plan ->
    planMatchesArgs plan ord xs kos es :~: True ->
    ParNomStar
        sig
        (eraseE (ECloseCo (CCTCon d pre post plans) (ECon d c args ord xs kos es)))
        (eraseE (ECon d c (appendTys pre (TSizeInfty : post)) ord (pushCloseCoXs plan ord xs) (pushCloseCoKos plan ord kos) (pushCloseCoEs plan ord es)))
closeCoConStar sig d c _ _ plans plan _ ord xs kos es lplan eq =
    let u0 = eraseTy TSize0
        us = conArgsUOrd ord xs kos es
        us0 = substUs Zero u0 us
        u = UCon (Succ d) c us
        arities = planLengths plans
        alts = closeCoCaseAlts d arities Zero u plans
        m = lenPlan plan
        larity = lookupPlanLengths plans c plan lplan
        body = UCon (Succ d) c (closeCoAltArgs arities m c u plan)
     in case planMatchesLen plan ord xs kos es eq of
            Refl -> case lenUsSubst Zero u0 us of
                Refl -> case nthCloseCoCaseAlts d arities Zero u plans c plan lplan of
                    Refl -> case addRZero c of
                        Refl -> case substWrapArgsCon us0 (Succ d) c (closeCoAltArgs arities m c u plan) of
                            Refl ->
                                StarStep
                                    (PNCase (PNBeta (parNomRefl u) (PNNode PNNil)) (parNomRefls alts))
                                    ( StarStep
                                        (PNMatch (parNomRefls us0) (parNomRefls alts))
                                        ( starTrans
                                            (applyWrapULams us0 body)
                                            ( parsNomStarCon
                                                ( starArgsNomToPars
                                                    (substWrapArgsUs us0 (closeCoAltArgs arities m c u plan))
                                                    (closeCoAltArgsStar sig d c arities m [] [] plan ord xs kos es eq Refl Refl larity (leRefl m))
                                                )
                                            )
                                        )
                                    )

-- | An observed strict field preserves nominal parallel reduction under its constant function.
fieldPar ::
    forall g fs.
    foreach (sig :: Sig) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    FieldStep ELit (PrimFieldReduction sig g) ord es fs -> ParsNomStar sig (conArgsUOrd ord xs kos es) (conArgsUOrd ord xs kos fs)
fieldPar sig (TagPrim : ord) xs kos (e : es) (FieldHere (FieldReduces st)) =
    parsNomStarHead (conArgsUOrd ord xs kos es) (lamNomStar (starNomShift Zero (eraseE e) (stepParNom sig e st)))
fieldPar _ (TagPrim : _) _ _ (ECastR (ELit _) _ : _) (FieldHere (FieldDropsCast _)) = StarRefl
fieldPar sig (TagPrim : ord) xs kos (ELit l : es) (FieldPastPrim s) =
    parsNomStarTail (ULam (shiftU Zero (ULit l))) (fieldPar sig ord xs kos es s)
fieldPar sig (TagTm : ord) xs kos (e : es) (FieldPastLazy LazyTm s) =
    parsNomStarTail (eraseE e) (fieldPar sig ord xs kos es s)
fieldPar _ (TagTy : _) [] _ _ (FieldPastErased EraseTy _) = StarRefl
fieldPar sig (TagTy : ord) (x : xs) kos es (FieldPastErased EraseTy s) =
    parsNomStarTail (eraseTy x) (fieldPar sig ord xs kos es s)
fieldPar _ (TagTyK : _) [] _ _ (FieldPastErased EraseTyK _) = StarRefl
fieldPar sig (TagTyK : ord) (x : xs) kos es (FieldPastErased EraseTyK s) =
    parsNomStarTail (eraseTy x) (fieldPar sig ord xs kos es s)
fieldPar _ (TagTyArr : _) [] _ _ (FieldPastErased EraseTyArr _) = StarRefl
fieldPar sig (TagTyArr : ord) (x : xs) kos es (FieldPastErased EraseTyArr s) =
    parsNomStarTail (eraseTy x) (fieldPar sig ord xs kos es s)
fieldPar _ (TagCo : _) _ [] _ (FieldPastErased EraseCo _) = StarRefl
fieldPar sig (TagCo : ord) xs (_ : kos) es (FieldPastErased EraseCo s) =
    parsNomStarTail uBullet (fieldPar sig ord xs kos es s)
fieldPar _ (TagPrim : _) _ _ _ (FieldPastErased t _) = case t of {}
fieldPar _ (TagTm : _) _ _ _ (FieldPastErased t _) = case t of {}
fieldPar _ (TagPrim : _) _ _ _ (FieldPastLazy t _) = case t of {}
fieldPar _ (TagTy : _) _ _ _ (FieldPastLazy t _) = case t of {}
fieldPar _ (TagTyK : _) _ _ _ (FieldPastLazy t _) = case t of {}
fieldPar _ (TagTyArr : _) _ _ _ (FieldPastLazy t _) = case t of {}
fieldPar _ (TagCo : _) _ _ _ (FieldPastLazy t _) = case t of {}

-- | Every evaluation step is zero or more 'ParNom' steps of the erasure.
stepParNom :: forall g e'. foreach (sig :: Sig) (e :: Expr) -> Step sig g e e' -> ParNomStar sig (eraseE e) (eraseE e')
stepParNom sig e st = case st of
    SConField change -> case e of ECon _ _ _ ord xs kos es -> parsNomStarCon (fieldPar sig ord xs kos es change)
    SBeta -> case e of
        EApp (ELam _ _ _ b) a -> case eraseSubstE Zero (RANom (CoRefl unitBody)) a b of
            Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseE a)))
    SBetaR -> case e of
        EApp (ELamR _ _ _ _ b) a -> case eraseSubstE Zero (RANom (CoRefl unitBody)) a b of
            Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseE a)))
    STBeta -> case e of
        ETApp (ETLam _ _ b) t -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (unreflect t) b of
            Refl -> case eraseUnreflect t of
                Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseTy t)))
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case eraseSubstE Zero (RANom co) (ETy unitBody) b of
            Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) parNomReflBullet)
    SCoBetaR -> case e of
        ECoAppR (ECoLamR _ _ b) co -> case eraseSubstE Zero (RARep co) (ETy unitBody) b of
            Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) parNomReflBullet)
    SAppL st' -> case e of
        EApp f a -> appNomLeft (eraseE a) (stepParNom sig f st')
    STAppL st' -> case e of
        ETApp e0 t -> appNomLeft (eraseTy t) (stepParNom sig e0 st')
    SCoAppL st' -> case e of
        ECoApp f _ -> appNomLeftBullet (stepParNom sig f st')
    SCoAppLR st' -> case e of
        ECoAppR f _ -> appNomLeftBullet (stepParNom sig f st')
    SCastCong _ st' -> case e of
        ECast e0 _ -> stepParNom sig e0 st'
    SCastLam _ -> StarRefl
    SCastCon _ _ _ -> StarRefl
    SCastMatch -> StarRefl
    SCastMultOne -> StarRefl
    SCastMultMany -> StarRefl
    SCastMultMul -> StarRefl
    SCastSize0 -> StarRefl
    SCastSizeUp -> StarRefl
    SCastSizeMax -> StarRefl
    SCastSizeFin -> StarRefl
    SCastSizeInfty -> StarRefl
    SCastLit -> StarRefl
    SCastPack _ -> StarRefl
    SCastSubMult _ _ -> StarRefl
    SCastDelay -> StarRefl
    SCastCoerceSize _ _ -> StarRefl
    SCastCloseCo _ _ -> StarRefl
    SSubMultRefl -> StarRefl
    SSubMultTrans -> StarRefl
    SSubMultCong _ st' -> case e of
        ESubMult e0 _ -> stepParNom sig e0 st'
    SSubMultAppOne _ -> StarRefl
    SSubMultAppArr _ -> StarRefl
    SSubMultTApp _ -> StarRefl
    SSubMultAppPi _ -> StarRefl
    SPackCong st' -> case e of
        EPack _ w payload -> packNomRight (eraseTy w) (stepParNom sig payload st')
    SObservedScrut st -> case e of EObservedCase _ p q _ arms -> advanceObservationStar (eraseE p) (eraseE q) (eraseEs arms) (stepParNom sig q st)
    SObservedPack _ -> case e of
        EObservedCase schema p cur@(EPack _ w x) _ arms -> case eraseOpenArms w (EObservedField schema p cur) arms of
            Refl -> starSingle (releaseObservation (eraseE p) (eraseTy w) (eraseE x) (eraseEs arms))
    SObservedCast _ _ -> case e of
        EObservedCase schema@(TExists _ k2 _) p cur@(ECastR pkg@(EPack (TExists _ k1 _) w x) co) _ arms ->
            let mark = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case erasedPackWitness k2 w mark of
                    Refl -> case eraseOpenArms (adjustPackWitness k2 w mark) (EObservedField schema p cur) arms of Refl -> starSingle (releaseObservation (eraseE p) (eraseTy w) (eraseE x) (eraseEs arms))
    SObservedFieldScrut st -> case e of EObservedField _ q _ -> openNomLeft (UVar Zero) (stepParNom sig q st)
    SObservedFieldPack _ -> case e of EObservedField _ (EPack _ w x) _ -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE x)) PNVar)
    SObservedFieldCast _ _ -> case e of EObservedField _ (ECastR (EPack _ w x) _) _ -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE x)) PNVar)
    SNestedScrut st' -> case e of
        EUnpackNested _ pkg _ arms -> openNomLeft (UOpen (UVar Zero) (UCase (UVar Zero) (shiftUs Zero (shiftUs (Succ Zero) (eraseEs arms))))) (stepParNom sig pkg st')
    SNestedPack _ -> case e of
        EUnpackNested _ (EPack _ w payload) _ arms -> case eraseOuterDemand w (eraseE payload) arms of
            Refl -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE payload)) (parNomRefl (UOpen (UVar Zero) (UCase (UVar Zero) (shiftUs Zero (shiftUs (Succ Zero) (eraseEs arms)))))))
    SNestedCast _ _ -> case e of
        EUnpackNested (TExists _ k2 _) (ECastR pkg@(EPack (TExists _ k1 _) w payload) co) _ arms ->
            let mark = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case erasedPackWitness k2 w mark of
                    Refl -> case eraseOuterDemand (adjustPackWitness k2 w mark) (eraseE payload) arms of
                        Refl -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE payload)) (parNomRefl (UOpen (UVar Zero) (UCase (UVar Zero) (shiftUs Zero (shiftUs (Succ Zero) (eraseEs arms)))))))
    SOpenCaseScrut st' -> case e of
        EUnpackCase _ pkg _ arms -> openNomLeft (UCase (UVar Zero) (shiftUs Zero (eraseEs arms))) (stepParNom sig pkg st')
    SOpenCasePack _ -> case e of
        EUnpackCase _ (EPack _ w payload) _ arms -> case eraseDemandArms w (eraseE payload) arms of
            Refl -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE payload)) (parNomRefl (UCase (UVar Zero) (shiftUs Zero (eraseEs arms)))))
    SOpenCaseCast _ _ -> case e of
        EUnpackCase (TExists _ k2 _) (ECastR pkg@(EPack (TExists _ k1 _) w payload) co) _ arms ->
            let mark = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case erasedPackWitness k2 w mark of
                    Refl -> case eraseDemandArms (adjustPackWitness k2 w mark) (eraseE payload) arms of
                        Refl -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE payload)) (parNomRefl (UCase (UVar Zero) (shiftUs Zero (eraseEs arms)))))
    SUnpack _ -> case e of
        EUnpack _ schema pkg _ body -> case eraseOpenPackBody (THidden pkg) (EPrivateField schema pkg pkg) body of
            Refl -> starSingle (PNBeta (parNomRefl (substU (Succ Zero) (shiftU Zero (UOpen (eraseE pkg) (UVar (Succ Zero)))) (eraseE body))) (parNomRefl (UOpen (eraseE pkg) (UVar Zero))))
    SSuspendScrut st -> case e of
        EPrivateField _ _ cur -> openNomLeft (UVar Zero) (stepParNom sig cur st)
    SSuspendPack _ _ -> case e of
        EPrivateField _ _ (EPack _ w x) -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE x)) PNVar)
    SSuspendCast _ _ _ -> case e of
        EPrivateField _ _ (ECastR (EPack _ w x) _) -> starSingle (PNUnpack (parNomRefl (eraseTy w)) (parNomRefl (eraseE x)) PNVar)
    SUnpackPack -> case e of
        EUnpackPack _ _ w payload body -> case eraseOpenPackBody w payload body of
            Refl -> starSingle (PNBeta (parNomRefl (substU (Succ Zero) (shiftU Zero (eraseTy w)) (eraseE body))) (parNomRefl (eraseE payload)))
    SPush (LookupAlg ld alg) lc _ _ _ -> case e of
        ECast (ECon _ _ _ _ xs kos es) co -> case lookupVal sig ld of
            Is decl -> case alg of
                AlgInd -> case decl of
                    MkDecl ks cs -> case lookupVal cs lc of
                        Is (MkCon slots) ->
                            starSingle (PNCon (parsNomConArgsKPush slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es))
                AlgCo -> case decl of
                    MkCoDecl ks cs -> case lookupVal cs lc of
                        Is (MkCon slots) ->
                            starSingle (PNCon (parsNomConArgsKPush slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es))
    SCastTrans -> StarRefl
    SCastNomR -> StarRefl
    SCastRCong _ st' -> case e of
        ECastR e0 _ -> stepParNom sig e0 st'
    SCastRNom -> StarRefl
    SCastRTrans -> StarRefl
    SPushRCon _ _ _ -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> starSingle (PNCon (parsNomConArgsPushR ord j rco xs kos es xs Zero kos es))
    SPushRApp -> StarRefl
    SPushRAppR -> StarRefl
    SPushRAppSM _ _ -> StarRefl
    SPushRAppCS _ -> StarRefl
    SPushRAppCloseCo _ -> StarRefl
    SPushRTAppK _ -> case e of
        ETApp _ t -> case eraseUnreflect t of
            Refl -> StarRefl
    SPushRTAppArr _ _ -> StarRefl
    SPushRTAppKSM _ _ -> case e of
        ETApp _ t -> case eraseUnreflect t of
            Refl -> StarRefl
    SPushRTAppArrSM _ _ _ -> StarRefl
    SPushRCoApp -> StarRefl
    SPushRCoAppR -> StarRefl
    SCaseMatchScrut st' -> case e of
        ECaseMatch e0 _ m u -> caseNomScrut [eraseE m, eraseE u] (stepParNom sig e0 st')
    SCaseMatchM -> case e of
        ECaseMatch _ _ m u -> starSingle (PNMatch PNNil (parNomRefls [eraseE m, eraseE u]))
    SCaseMatchU -> case e of
        ECaseMatch _ _ m u -> starSingle (PNMatch PNNil (parNomRefls [eraseE m, eraseE u]))
    SCaseMatchCastM -> case e of
        ECaseMatch _ _ m u -> starSingle (PNMatch PNNil (parNomRefls [eraseE m, eraseE u]))
    SCaseMatchCastU -> case e of
        ECaseMatch _ _ m u -> starSingle (PNMatch PNNil (parNomRefls [eraseE m, eraseE u]))
    SCastSolo -> StarRefl
    SCastUTuple -> StarRefl
    SCastUSum -> StarRefl
    SCaseSoloScrut s -> case e of
        ECaseSolo producer arm -> appNomLeft (eraseE arm) (stepParNom sig producer s)
    SCaseSolo -> case e of
        ECaseSolo (ESolo field) arm -> case substShiftU Zero (eraseE arm) (eraseE field) of
            Refl -> starSingle (PNBeta (PNApp PNVar (parNomRefl (shiftU Zero (eraseE field)))) (parNomRefl (eraseE arm)))
    SCaseSoloCast _ -> case e of
        ECaseSolo (ECastR (ESolo field) _) arm -> case substShiftU Zero (eraseE arm) (eraseE field) of
            Refl -> starSingle (PNBeta (PNApp PNVar (parNomRefl (shiftU Zero (eraseE field)))) (parNomRefl (eraseE arm)))
    SIntAddLeft s -> case e of
        EIntAdd _ a b -> intAddNomLeft (eraseE b) (primitiveParNom sig a s)
    SIntAddRight s -> case e of
        EIntAdd _ (ELit (LInt n)) b -> intAddNomRight (ULit (LInt n)) (primitiveParNom sig b s)
    SIntAddValues -> starSingle PNIntAddValues
    SPrimOp1Arg s -> case e of
        EPrimOp1 _ _ a -> primOp1Nom (primitiveParNom sig a s)
    SPrimOp1Val eq -> starSingle (PNPrimOp1Val eq)
    SPrimOp2Left s -> case e of
        EPrimOp2 _ _ a b -> primOp2NomLeft (eraseE b) (primitiveParNom sig a s)
    SPrimOp2Right s -> case e of
        EPrimOp2 _ _ (ELit l) b -> primOp2NomRight (ULit l) (primitiveParNom sig b s)
    SPrimOp2Val eq -> starSingle (PNPrimOp2Val eq)
    SCaseUTupleScrut s -> case e of
        ECaseUTuple scrut _ arm -> appNomLeft (eraseE arm) (stepParNom sig scrut s)
    SCaseUTuple -> case e of
        ECaseUTuple (EUTuple _ _ es) _ arm -> case eraseApplyArgs arm es of
            Refl -> case substApplyU Zero (eraseE arm) (UVar Zero) (shiftUs Zero (eraseEs es)) of
                Refl -> case substShiftUs Zero (eraseE arm) (eraseEs es) of
                    Refl -> starSingle (PNBeta (parNomRefl (applyU (UVar Zero) (shiftUs Zero (eraseEs es)))) (parNomRefl (eraseE arm)))
    SCaseUTupleCast _ _ -> case e of
        ECaseUTuple (ECastR (EUTuple _ _ es) rco) _ arm -> case eraseApplyArgs arm (castUTupleElems Zero rco es) of
            Refl -> case eraseCastUTupleElems Zero rco es of
                Refl -> case substApplyU Zero (eraseE arm) (UVar Zero) (shiftUs Zero (eraseEs es)) of
                    Refl -> case substShiftUs Zero (eraseE arm) (eraseEs es) of
                        Refl -> starSingle (PNBeta (parNomRefl (applyU (UVar Zero) (shiftUs Zero (eraseEs es)))) (parNomRefl (eraseE arm)))
    SCaseUSumScrut s -> case e of
        ECaseUSum scrut _ arms -> caseUSumNomScrut (eraseEs arms) (stepParNom sig scrut s)
    SCaseUSum l -> case e of
        ECaseUSum (EUSum _ _ _ x) _ arms -> case eraseLookup arms l of
            Refl -> starSingle (PNMatchUSum (parNomRefl (eraseE x)) (parNomRefls (eraseEs arms)))
    SCaseUSumCast _ l -> case e of
        ECaseUSum (ECastR (EUSum _ _ _ x) _) _ arms -> case eraseLookup arms l of
            Refl -> starSingle (PNMatchUSum (parNomRefl (eraseE x)) (parNomRefls (eraseEs arms)))
    SCaseLitScrut st -> case e of
        ECaseLit e0 _ _ arms def -> caseLitNomScrut (eraseEs arms) (eraseE def) (stepParNom sig e0 st)
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> starSingle (parLitCase l keys arms def)
    SLitCaseCast _ -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> starSingle (parLitCase l keys arms def)
    SCaseScrut st' -> case e of
        ECase _ e0 _ alts -> caseNomScrut (eraseEs alts) (stepParNom sig e0 st')
    SCase _ l -> case e of
        ECase _ (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts l of
            Is alt -> case eraseApplyOrd ord alt xs kos es of
                Refl -> case eraseLookup alts l of
                    Refl -> starSingle (PNMatch (parNomRefls (conArgsUOrd ord xs kos es)) (parNomRefls (eraseEs alts)))
    SCaseRScrut st' -> case e of
        ECaseR _ _ e0 _ _ alts -> caseRNomScrut (eraseEs alts) (stepParNom sig e0 st')
    SCaseR _ l -> case e of
        ECaseR _ _ (ECon _ _ _ ord xs kos es) _ _ alts -> case lookupVal alts l of
            Is alt -> case eraseApplyOrd ord alt xs kos es of
                Refl -> case eraseLookup alts l of
                    Refl -> starSingle (PNMatchR (parNomRefls (conArgsUOrd ord xs kos es)) (parNomRefls (eraseEs alts)))
    SLet -> case e of
        ELet _ _ a b -> case eraseSubstE Zero (RANom (CoRefl unitBody)) a b of
            Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) (parNomRefl (eraseE a)))
    SFix -> case e of
        EFix t e0 -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (EFix t e0) e0 of
            Refl -> starSingle (PNUnroll (parNomRefl (eraseE e0)))
    SSizeOrdBeta -> case e of
        ESizeOrdApp (ESizeOrdLam _ b) ev -> case eraseInstSizeOrdE b ev of
            Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) parNomReflBullet)
    SSizeSubBeta -> case e of
        ESizeSubApp (ESizeSubLam _ _ b) sc -> case eraseInstSizeSubE b sc of
            Refl -> starSingle (PNBeta (parNomRefl (eraseE b)) parNomReflBullet)
    SSizeOrdAppL st' -> case e of
        ESizeOrdApp f _ -> appNomLeftBullet (stepParNom sig f st')
    SSizeSubAppL st' -> case e of
        ESizeSubApp f _ -> appNomLeftBullet (stepParNom sig f st')
    SForceCong st' -> case e of
        EForce j _ d -> appNomLeftBullet (appNomLeft (eraseTy j) (stepParNom sig d st'))
    SForceBeta -> StarRefl
    SForceSubDelay _ -> StarRefl
    SCoerceSizeRefl -> StarRefl
    SCoerceSizeTrans -> StarRefl
    SCoerceSizeCast -> StarRefl
    SCoerceSizeCong _ st' -> case e of
        ECoerceSize e0 _ -> stepParNom sig e0 st'
    SCoerceSizeConCov _ ld lc -> case e of
        ECoerceSize (ECon _ _ _ _ xs kos es) (SubCov _ _ pre post i j ev) -> case lookupVal sig ld of
            Is (MkDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    case erasePushSizeSubConArgs
                        sig
                        VarCov
                        (lenTys post)
                        (tyArgs (revTys (appendTys pre (i : post))))
                        (tyArgs (revTys (appendTys pre (j : post))))
                        ev
                        slots
                        xs
                        kos
                        es of
                        Refl -> StarRefl
    SCoerceSizeConContra _ ld lc -> case e of
        ECoerceSize (ECon _ _ _ _ xs kos es) (SubContra _ _ pre post i j ev) -> case lookupVal sig ld of
            Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    case erasePushSizeSubConArgs
                        sig
                        VarContra
                        (lenTys post)
                        (tyArgs (revTys (appendTys pre (i : post))))
                        (tyArgs (revTys (appendTys pre (j : post))))
                        ev
                        slots
                        xs
                        kos
                        es of
                        Refl -> StarRefl
    SCoerceSizeAppFun _ -> StarRefl
    SCloseCoCong st' -> case e of
        ECloseCo tgt body -> starNomCloseCoU tgt (eraseE body) (stepParNom sig body st')
    SCloseCoCon _ lplan eq -> case e of
        ECloseCo (CCTCon d pre post plans) (ECon _ c args ord xs kos es) ->
            case lookupVal plans lplan of
                Is plan -> closeCoConStar sig d c pre post plans plan args ord xs kos es lplan eq
    SForceCloseCo _ -> case e of
        EForce j _ (ECloseCo (CCTDelay _ _) v) ->
            let body1 =
                    UApp
                        ( UApp
                            (ULam (shiftU (Succ Zero) (eraseE v)))
                            (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) Zero [UNom (UVar Zero)])
                        )
                        (UVar Zero)
             in case substShiftU (Succ Zero) (shiftU Zero (eraseTy j)) (eraseE v) of
                    Refl -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (unreflect (TSizeUp j)) v of
                        Refl -> case eraseUnreflect j of
                            Refl ->
                                StarStep
                                    (PNApp (PNBeta (parNomRefl body1) (parNomRefl (eraseTy j))) parNomReflBullet)
                                    ( starSingle
                                        ( PNApp
                                            (PNApp (PNBeta (parNomRefl (eraseE v)) (parNomRefl (eraseTy (TSizeUp j)))) (parNomRefl (eraseTy j)))
                                            parNomReflBullet
                                        )
                                    )
    SAppCloseCo _ -> case e of
        EApp (ECloseCo (CCTArr _ _ _ _ tgt) v) arg ->
            case substEraseCloseCoU Zero (eraseE arg) tgt (UApp (shiftU (Succ Zero) (eraseE v)) (UVar (Succ Zero))) of
                Refl -> case substShiftU (Succ Zero) (shiftU Zero (eraseE arg)) (eraseE v) of
                    Refl -> case eraseShiftE Zero arg of
                        Refl ->
                            starSingle
                                ( PNBeta
                                    (parNomRefl (eraseCloseCoU tgt (UApp (shiftU (Succ Zero) (eraseE v)) (UVar (Succ Zero)))))
                                    (parNomRefl (eraseE arg))
                                )
    SPushRSizeOrdAppLt _ -> StarRefl
    SPushRSizeOrdAppLe _ -> StarRefl
    SPushRSizeSubApp _ -> StarRefl
    SPushRForce _ _ -> StarRefl

--------------------------------------------------------------------------------
-- Part 2: Representational parallel reduction (ParRep)
--------------------------------------------------------------------------------

-- | Canonical phantom target in 'devRole' (node tag 6, disjoint from type formers).
uPhant :: U
uPhant = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []

-- | Append two role lists.
appendRoles :: List Role -> List Role -> List Role
appendRoles [] rs2 = rs2
appendRoles (r : rs1) rs2 = r : appendRoles rs1 rs2

-- | Right identity of 'appendRoles'.
appendRolesNil :: foreach (rs :: List Role) -> appendRoles rs [] :~: rs
appendRolesNil [] = Refl
appendRolesNil (_ : rs) = case appendRolesNil rs of
    Refl -> Refl

-- | Associativity of 'appendRoles'.
appendRolesAssoc ::
    foreach (r1 :: List Role) (r2 :: List Role) (r3 :: List Role) ->
    appendRoles (appendRoles r1 r2) r3 :~: appendRoles r1 (appendRoles r2 r3)
appendRolesAssoc [] _ _ = Refl
appendRolesAssoc (_ : r1) r2 r3 = case appendRolesAssoc r1 r2 r3 of
    Refl -> Refl

-- | True when a role list and an erased-argument list have the same length.
sameLenU :: List Role -> List U -> Bool
sameLenU [] [] = True
sameLenU (_ : rs) (_ : as) = sameLenU rs as
sameLenU [] (_ : _) = False
sameLenU (_ : _) [] = False

-- | True when an erased-argument list is no longer than a role list.
prefixLenU :: List Role -> List U -> Bool
prefixLenU _ [] = True
prefixLenU (_ : rs) (_ : as) = prefixLenU rs as
prefixLenU [] (_ : _) = False

-- | Equal lengths imply prefix length.
sameLenToPrefix :: foreach (rs :: List Role) (as :: List U) -> sameLenU rs as :~: True -> prefixLenU rs as :~: True
sameLenToPrefix [] [] Refl = Refl
sameLenToPrefix (_ : rs) (_ : as) eq = sameLenToPrefix rs as eq
sameLenToPrefix [] (_ : _) eq = case eq of {}
sameLenToPrefix (_ : _) [] eq = case eq of {}

-- | If a prefix already matches length, the remaining suffix is empty.
sameLenAppendTail ::
    foreach (rs1 :: List Role) (rs2 :: List Role) (as :: List U) ->
    sameLenU rs1 as :~: True ->
    sameLenU (appendRoles rs1 rs2) as :~: True ->
    rs2 :~: []
sameLenAppendTail [] [] [] Refl Refl = Refl
sameLenAppendTail [] (_ : _) [] Refl eq2 = case eq2 of {}
sameLenAppendTail (_ : rs1) rs2 (_ : as) eq1 eq2 = sameLenAppendTail rs1 rs2 as eq1 eq2
sameLenAppendTail [] _ (_ : _) eq1 _ = case eq1 of {}
sameLenAppendTail (_ : _) _ [] eq1 _ = case eq1 of {}

-- | Snoc preserves 'sameLenU'.
sameLenSnoc ::
    foreach (rs :: List Role) (as :: List U) (r :: Role) (a :: U) ->
    sameLenU rs as :~: True ->
    sameLenU (appendRoles rs [r]) (appendUs as [a]) :~: True
sameLenSnoc [] [] _ _ Refl = Refl
sameLenSnoc (_ : rs) (_ : as) r a eq = sameLenSnoc rs as r a eq
sameLenSnoc [] (_ : _) _ _ eq = case eq of {}
sameLenSnoc (_ : _) [] _ _ eq = case eq of {}

-- | 'sameLenU' across 'revAppendRoles' and 'revAppendUs'.
sameLenURevAppend ::
    foreach (rs1 :: List Role) (as1 :: List U) (rs2 :: List Role) (as2 :: List U) ->
    sameLenU rs1 as1 :~: True ->
    sameLenU rs2 as2 :~: True ->
    sameLenU (revAppendRoles rs1 rs2) (revAppendUs as1 as2) :~: True
sameLenURevAppend [] [] _ _ Refl eq2 = eq2
sameLenURevAppend (r : rs1) (a : as1) rs2 as2 eq1 eq2 = sameLenURevAppend rs1 as1 (r : rs2) (a : as2) eq1 eq2
sameLenURevAppend [] (_ : _) _ _ eq1 _ = case eq1 of {}
sameLenURevAppend (_ : _) [] _ _ eq1 _ = case eq1 of {}

-- | Reversing preserves 'sameLenU'.
sameLenURev ::
    foreach (rs :: List Role) (as :: List U) ->
    sameLenU rs as :~: True ->
    sameLenU (revRoles rs) (revUs as) :~: True
sameLenURev rs as eq = sameLenURevAppend rs as [] [] eq Refl

-- | 'appendUs' distributes into the accumulator of 'revAppendUs'.
appendRevAppendUs ::
    foreach (xs :: List U) (acc :: List U) (ys :: List U) ->
    appendUs (revAppendUs xs acc) ys :~: revAppendUs xs (appendUs acc ys)
appendRevAppendUs [] _ _ = Refl
appendRevAppendUs (x : xs) acc ys = appendRevAppendUs xs (x : acc) ys

-- | Appending one element on the right of 'revUs' conses it before reversing.
revUsCons :: foreach (u :: U) (acc :: List U) -> appendUs (revUs acc) [u] :~: revUs (u : acc)
revUsCons u acc = appendRevAppendUs acc [] [u]

-- | Reversing 'revAppendUs' recovers the reversed accumulator followed by the prefix.
revUsRevAppend ::
    foreach (xs :: List U) (acc :: List U) (ys :: List U) ->
    revAppendUs (revAppendUs xs acc) ys :~: revAppendUs acc (appendUs xs ys)
revUsRevAppend [] _ _ = Refl
revUsRevAppend (x : xs) acc ys = revUsRevAppend xs (x : acc) ys

-- | Double reversal of a list of erased terms is the identity.
revUsRevUs :: foreach (xs :: List U) -> revUs (revUs xs) :~: xs
revUsRevUs xs = case revUsRevAppend xs [] [] of
    Refl -> appendUsNil xs

-- | Shifting commutes with 'revAppendUs'.
shiftRevAppendUs ::
    foreach (c :: Nat) (as :: List U) (acc :: List U) ->
    shiftUs c (revAppendUs as acc) :~: revAppendUs (shiftUs c as) (shiftUs c acc)
shiftRevAppendUs _ [] _ = Refl
shiftRevAppendUs c (a : as) acc = shiftRevAppendUs c as (a : acc)

-- | Shifting commutes with 'revUs'.
shiftRevUs :: foreach (c :: Nat) (as :: List U) -> shiftUs c (revUs as) :~: revUs (shiftUs c as)
shiftRevUs c as = shiftRevAppendUs c as []

-- | Substitution commutes with 'revAppendUs'.
substRevAppendUs ::
    foreach (c :: Nat) (s :: U) (as :: List U) (acc :: List U) ->
    substUs c s (revAppendUs as acc) :~: revAppendUs (substUs c s as) (substUs c s acc)
substRevAppendUs _ _ [] _ = Refl
substRevAppendUs c s (a : as) acc = substRevAppendUs c s as (a : acc)

-- | Substitution commutes with 'revUs'.
substRevUs :: foreach (c :: Nat) (s :: U) (as :: List U) -> substUs c s (revUs as) :~: revUs (substUs c s as)
substRevUs c s as = substRevAppendUs c s as []

-- | Shifting preserves 'sameLenU'.
sameLenUShift :: foreach (c :: Nat) (rs :: List Role) (as :: List U) -> sameLenU rs (shiftUs c as) :~: sameLenU rs as
sameLenUShift _ [] [] = Refl
sameLenUShift _ [] (_ : _) = Refl
sameLenUShift _ (_ : _) [] = Refl
sameLenUShift c (_ : rs) (_ : as) = sameLenUShift c rs as

-- | Substitution preserves 'sameLenU'.
sameLenUSubst :: foreach (c :: Nat) (s :: U) (rs :: List Role) (as :: List U) -> sameLenU rs (substUs c s as) :~: sameLenU rs as
sameLenUSubst _ _ [] [] = Refl
sameLenUSubst _ _ [] (_ : _) = Refl
sameLenUSubst _ _ (_ : _) [] = Refl
sameLenUSubst c s (_ : rs) (_ : as) = sameLenUSubst c s rs as

-- | Result of splitting a role list along @appendUs as0 [a]@.
data PrefixSplitSnoc (rs :: List Role) (as0 :: List U) where
    PrefixSplitSnoc ::
        Is r ->
        Is drsUsed ->
        Is drsRest ->
        rs :~: appendRoles drsUsed (r : drsRest) ->
        sameLenU drsUsed as0 :~: True ->
        PrefixSplitSnoc rs as0

-- | Split @prefixLenU rs (appendUs as0 [a]) :~: True@ into prefix roles, last role, and suffix.
prefixLenSplitSnoc ::
    foreach (rs :: List Role) (as0 :: List U) (a :: U) ->
    prefixLenU rs (appendUs as0 [a]) :~: True ->
    PrefixSplitSnoc rs as0
prefixLenSplitSnoc (r : drsRest) [] _ Refl = PrefixSplitSnoc (Is r) (Is []) (Is drsRest) Refl Refl
prefixLenSplitSnoc [] [] _ eq = case eq of {}
prefixLenSplitSnoc (rx : rs) (_ : xs) a eq = case prefixLenSplitSnoc rs xs a eq of
    PrefixSplitSnoc ir (Is drsU) idrsR Refl sl -> PrefixSplitSnoc ir (Is (rx : drsU)) idrsR Refl sl
prefixLenSplitSnoc [] (_ : _) _ eq = case eq of {}

-- | Right-snoc view of a list of erased terms.
data ViewSnocU (as :: List U) where
    VSNil :: ViewSnocU []
    VSSnoc :: Is as0 -> Is a -> as :~: appendUs as0 [a] -> ViewSnocU as

-- | Decompose a list of erased terms from the right.
viewSnocU :: foreach (as :: List U) -> ViewSnocU as
viewSnocU [] = VSNil
viewSnocU (x : xs) = case viewSnocU xs of
    VSNil -> VSSnoc (Is []) (Is x) Refl
    VSSnoc (Is xs0) (Is y) Refl -> VSSnoc (Is (x : xs0)) (Is y) Refl

-- | Witness that an erased term is an expression head (not a variable, node, type application, binder, or 'UNom').
type ExprHead :: U -> Type
data ExprHead u where
    EHLam :: ExprHead (ULam b)
    EHApp :: ExprHead (UApp f a)
    EHPack :: ExprHead (UPack f a)
    EHOpen :: ExprHead (UOpen f a)
    EHCon :: ExprHead (UCon d i as)
    EHCase :: ExprHead (UCase s alts)
    EHIntAdd :: ExprHead (UIntAdd w a b)
    EHPrimOp1 :: ExprHead (UPrimOp1 w op a)
    EHPrimOp2 :: ExprHead (UPrimOp2 w op a b)
    EHUSum :: ExprHead (UUSum tag a)
    EHCaseUSum :: ExprHead (UCaseUSum s alts)
    EHCaseLit :: ExprHead (UCaseLit e keys as def)
    EHCaseR :: ExprHead (UCaseR s alts)
    EHFamily :: ExprHead (UFam f args)
    EHFix :: ExprHead (UFix b)

-- | Shifting preserves 'ExprHead'.
exprHeadShift :: forall (c :: Nat) u. ExprHead u -> ExprHead (shiftU c u)
exprHeadShift EHLam = EHLam
exprHeadShift EHApp = EHApp
exprHeadShift EHPack = EHPack
exprHeadShift EHOpen = EHOpen
exprHeadShift EHCon = EHCon
exprHeadShift EHCase = EHCase
exprHeadShift EHIntAdd = EHIntAdd
exprHeadShift EHPrimOp1 = EHPrimOp1
exprHeadShift EHPrimOp2 = EHPrimOp2
exprHeadShift EHUSum = EHUSum
exprHeadShift EHCaseUSum = EHCaseUSum
exprHeadShift EHCaseLit = EHCaseLit
exprHeadShift EHCaseR = EHCaseR
exprHeadShift EHFamily = EHFamily
exprHeadShift EHFix = EHFix

-- | Substitution preserves 'ExprHead'.
exprHeadSubst :: forall (c :: Nat) (s :: U) u. ExprHead u -> ExprHead (substU c s u)
exprHeadSubst EHLam = EHLam
exprHeadSubst EHApp = EHApp
exprHeadSubst EHPack = EHPack
exprHeadSubst EHOpen = EHOpen
exprHeadSubst EHCon = EHCon
exprHeadSubst EHCase = EHCase
exprHeadSubst EHIntAdd = EHIntAdd
exprHeadSubst EHPrimOp1 = EHPrimOp1
exprHeadSubst EHPrimOp2 = EHPrimOp2
exprHeadSubst EHUSum = EHUSum
exprHeadSubst EHCaseUSum = EHCaseUSum
exprHeadSubst EHCaseLit = EHCaseLit
exprHeadSubst EHCaseR = EHCaseR
exprHeadSubst EHFamily = EHFamily
exprHeadSubst EHFix = EHFix

-- | Role-indexed parallel step for one argument of a type constructor.
type ParRole :: Sig -> RoleTable -> Role -> U -> U -> Type
data ParRole sig rt r a b where
    PRoleNom :: ParNom sig a b -> ParRole sig rt RNom a b
    PRoleRep :: ParRep sig rt a b -> ParRole sig rt RRep a b
    PRolePhant :: Is b -> ParRole sig rt RPhant a b

-- | Role-indexed parallel steps on a prefix of arguments of a type constructor.
type ParRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U -> Type
data ParRoleArgs sig rt rs as bs where
    PRANil :: ParRoleArgs sig rt rs [] []
    PRACons :: ParRole sig rt r a b -> ParRoleArgs sig rt rs as bs -> ParRoleArgs sig rt (r : rs) (a : as) (b : bs)

-- | 'ParRoleArgs' implies 'prefixLenU' on its source arguments.
parRoleArgsPrefixLen :: ParRoleArgs sig rt rs as bs -> prefixLenU rs as :~: True
parRoleArgsPrefixLen PRANil = Refl
parRoleArgsPrefixLen (PRACons _ rest) = parRoleArgsPrefixLen rest

-- | 'ParRoleArgs' implies 'prefixLenU' on its target arguments.
parRoleArgsPrefixLenR :: ParRoleArgs sig rt rs as bs -> prefixLenU rs bs :~: True
parRoleArgsPrefixLenR PRANil = Refl
parRoleArgsPrefixLenR (PRACons _ rest) = parRoleArgsPrefixLenR rest

-- | Widen the unused role suffix of a prefix 'ParRoleArgs'.
parRoleArgsAppend :: forall rs2 sig rt rs1 as bs. ParRoleArgs sig rt rs1 as bs -> ParRoleArgs sig rt (appendRoles rs1 rs2) as bs
parRoleArgsAppend PRANil = PRANil
parRoleArgsAppend (PRACons p rest) = PRACons p (parRoleArgsAppend @rs2 rest)

-- | Snoc one role-indexed step onto a saturated 'ParRoleArgs'.
parRoleArgsSnoc ::
    foreach (rs :: List Role) (as :: List U) ->
    sameLenU rs as :~: True ->
    ParRoleArgs sig rt rs as bs ->
    ParRole sig rt r a b ->
    ParRoleArgs sig rt (appendRoles rs [r]) (appendUs as [a]) (appendUs bs [b])
parRoleArgsSnoc [] [] Refl PRANil pr = PRACons pr PRANil
parRoleArgsSnoc (_ : rs) (_ : as) eq (PRACons p rest) pr = PRACons p (parRoleArgsSnoc rs as eq rest pr)
parRoleArgsSnoc [] (_ : _) eq _ _ = case eq of {}
parRoleArgsSnoc (_ : _) [] eq _ _ = case eq of {}

-- | Reverse-append two 'ParRoleArgs' lists when the first is saturated.
parRoleArgsRevAppend ::
    foreach (rs1 :: List Role) ->
    sameLenU rs1 as1 :~: True ->
    ParRoleArgs sig rt rs1 as1 bs1 ->
    ParRoleArgs sig rt rs2 as2 bs2 ->
    ParRoleArgs sig rt (revAppendRoles rs1 rs2) (revAppendUs as1 as2) (revAppendUs bs1 bs2)
parRoleArgsRevAppend [] Refl PRANil acc = acc
parRoleArgsRevAppend (_ : _) eq PRANil _ = case eq of {}
parRoleArgsRevAppend (_ : rs1) eq (PRACons p rest) acc = parRoleArgsRevAppend rs1 eq rest (PRACons p acc)

-- | Reverse a saturated 'ParRoleArgs' list.
parRoleArgsRev ::
    foreach (rs :: List Role) ->
    sameLenU rs as :~: True ->
    ParRoleArgs sig rt rs as bs ->
    ParRoleArgs sig rt (revRoles rs) (revUs as) (revUs bs)
parRoleArgsRev rs eq p = parRoleArgsRevAppend rs eq p (PRANil @_ @_ @[])

-- | Result of splitting 'ParRoleArgs' on a snoc list @appendUs as0 [a]@.
data ParRoleArgsSplitSnoc (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as0 :: List U) (a :: U) (bs :: List U) where
    ParRoleArgsSplitSnoc ::
        Is r ->
        Is drsUsed ->
        Is drsRest ->
        Is bs0 ->
        Is b ->
        rs :~: appendRoles drsUsed (r : drsRest) ->
        bs :~: appendUs bs0 [b] ->
        sameLenU drsUsed as0 :~: True ->
        ParRoleArgs sig rt drsUsed as0 bs0 ->
        ParRole sig rt r a b ->
        ParRoleArgsSplitSnoc sig rt rs as0 a bs

-- | Split @ParRoleArgs sig rt rs (appendUs as0 [a]) bs@ into its prefix and final step.
parRoleArgsSplitSnoc ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as0 :: List U) (a :: U) ->
    ParRoleArgs sig rt rs (appendUs as0 [a]) bs ->
    ParRoleArgsSplitSnoc sig rt rs as0 a bs
parRoleArgsSplitSnoc sig rt (r : drsRest) [] a (PRACons p PRANil) =
    ParRoleArgsSplitSnoc (Is r) (Is []) (Is drsRest) (Is []) (parRoleTarget sig rt r a p) Refl Refl Refl PRANil p
parRoleArgsSplitSnoc sig rt (rx : rs) (x : xs) a (PRACons px rest) = case parRoleTarget sig rt rx x px of
    Is bx -> case parRoleArgsSplitSnoc sig rt rs xs a rest of
        ParRoleArgsSplitSnoc ir (Is drsU) idrsR (Is bs0) ib Refl Refl sl pras0 pa ->
            ParRoleArgsSplitSnoc ir (Is (rx : drsU)) idrsR (Is (bx : bs0)) ib Refl Refl sl (PRACons px pras0) pa
parRoleArgsSplitSnoc _ _ [] [] _ p = case p of {}
parRoleArgsSplitSnoc _ _ [] (_ : _) _ p = case p of {}

-- | Representational parallel reduction. See Note [Two-polarity parallel reduction].
type ParRep :: Sig -> RoleTable -> U -> U -> Type
data ParRep sig rt a b where
    PRVisibility :: Is target -> ParRep sig rt (UVisibility source) (UVisibility target)
    PRLit :: ParRep sig rt (ULit l) (ULit l)
    PRVar :: ParRep sig rt (UVar x) (UVar x)
    PRCon ::
        uConSpine u :~: IsUConSpine d as ->
        ParRoleArgs sig rt (rolesOf rt d) as bs ->
        ParRep sig rt u (uConApp d bs)
    PRNew ::
        uConSpine u :~: IsUConSpine d as ->
        Lookup sig d (MkNewDecl ks rep) ->
        sameLenU (rolesOf rt d) as :~: True ->
        ParRoleArgs sig rt (rolesOf rt d) as bs ->
        ParRep sig rt u (substParamsU (revUs bs) (eraseTy rep))
    PRApp ::
        ParRep sig rt f1 f2 ->
        ParNom sig a1 a2 ->
        ParRep sig rt (UTyApp f1 a1) (UTyApp f2 a2)
    PRNodeZeroBad ::
        ParsNom sig (a : as) bs ->
        ParRep sig rt (UNode Zero d (a : as)) (UNode Zero d bs)
    PRNodeSucc :: ParsRep sig rt as bs -> ParRep sig rt (UNode (Succ t) d as) (UNode (Succ t) d bs)
    PRBind :: ParRep sig rt b b' -> ParRep sig rt (UBind b) (UBind b')
    PRNom :: ParNom sig a b -> ParRep sig rt (UNom a) (UNom b)
    PRHead :: ExprHead a -> ParNom sig a b -> ParRep sig rt a b

-- | 'ParRep' on each term of a list.
type ParsRep :: Sig -> RoleTable -> List U -> List U -> Type
data ParsRep sig rt as bs where
    PRNil :: ParsRep sig rt [] []
    PRCons :: ParRep sig rt a b -> ParsRep sig rt as bs -> ParsRep sig rt (a : as) (b : bs)

-- | Target of a role-indexed step.
parRoleTarget :: foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) -> ParRole sig rt r a b -> Is b
parRoleTarget _ _ RNom a (PRoleNom p) = parNomTarget a p
parRoleTarget sig rt RRep a (PRoleRep p) = parRepTarget sig rt a p
parRoleTarget _ _ RPhant _ (PRolePhant ib) = ib

-- | Targets of role-indexed argument steps.
parRoleArgsTarget :: foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) -> ParRoleArgs sig rt rs as bs -> Is bs
parRoleArgsTarget _ _ _ [] PRANil = Is []
parRoleArgsTarget sig rt (r : rs) (a : as) (PRACons p rest) = case parRoleTarget sig rt r a p of
    Is b -> case parRoleArgsTarget sig rt rs as rest of
        Is bs -> Is (b : bs)
parRoleArgsTarget _ _ [] (_ : _) p = case p of {}

-- | Target of a representational parallel reduction.
parRepTarget :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRep sig rt a b -> Is b
parRepTarget sig rt a p = case p of
    PRVisibility (Is target) -> Is (UVisibility target)
    PRLit -> case a of
        ULit l -> Is (ULit l)
    PRVar -> case a of
        UVar x -> Is (UVar x)
    PRCon eqU pras -> case uConSpineVal a eqU of
        Is2 d as -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
            Is bs -> Is (uConApp d bs)
    PRNew eqU ld _ pras -> case uConSpineVal a eqU of
        Is2 d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                    Is bs -> Is (substParamsU (revUs bs) (eraseTy rep))
    PRApp pf pa -> case a of
        UTyApp f x -> case parRepTarget sig rt f pf of
            Is f' -> case parNomTarget x pa of
                Is x' -> Is (UTyApp f' x')
    PRNodeZeroBad ps -> case a of
        UNode Zero d as -> case parNomTargets as ps of
            Is bs -> Is (UNode Zero d bs)
    PRNodeSucc ps -> case a of
        UNode (Succ t) d as -> case parsRepTarget sig rt as ps of
            Is bs -> Is (UNode (Succ t) d bs)
    PRBind pb -> case a of
        UBind b -> case parRepTarget sig rt b pb of
            Is b' -> Is (UBind b')
    PRNom pn -> case a of
        UNom u -> case parNomTarget u pn of
            Is u' -> Is (UNom u')
    PRHead _ pn -> parNomTarget a pn

-- | 'parRepTarget' on a list.
parsRepTarget :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParsRep sig rt as bs -> Is bs
parsRepTarget _ _ [] PRNil = Is []
parsRepTarget sig rt (a : as) (PRCons p ps) = case parRepTarget sig rt a p of
    Is b -> case parsRepTarget sig rt as ps of
        Is bs -> Is (b : bs)

-- | Reflexivity of 'ParRole'.
parRoleRefl :: foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) -> ParRole sig rt r a a
parRoleRefl _ _ RNom a = PRoleNom (parNomRefl a)
parRoleRefl sig rt RRep a = PRoleRep (parRepRefl sig rt a)
parRoleRefl _ _ RPhant a = PRolePhant (Is a)

-- | Reflexivity of 'ParRoleArgs' for any argument prefix of a role list.
parRoleArgsRefl ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) ->
    prefixLenU rs as :~: True ->
    ParRoleArgs sig rt rs as as
parRoleArgsRefl _ _ _ [] Refl = PRANil
parRoleArgsRefl sig rt (r : rs) (a : as) eq = PRACons (parRoleRefl sig rt r a) (parRoleArgsRefl sig rt rs as eq)
parRoleArgsRefl _ _ [] (_ : _) eq = case eq of {}

-- | Reflexivity of 'ParRep'.
parRepRefl :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRep sig rt a a
parRepRefl _ _ (UVisibility v) = PRVisibility (Is v)
parRepRefl _ _ (ULit _) = PRLit
parRepRefl _ _ (UVar _) = PRVar
parRepRefl _ _ (UNode Zero _ []) = PRCon Refl PRANil
parRepRefl _ _ (UNode Zero _ (a : as)) = PRNodeZeroBad (parNomRefls (a : as))
parRepRefl sig rt (UNode (Succ _) _ as) = PRNodeSucc (parsRepRefl sig rt as)
parRepRefl sig rt (UTyApp f a) = PRApp (parRepRefl sig rt f) (parNomRefl a)
parRepRefl sig rt (UBind b) = PRBind (parRepRefl sig rt b)
parRepRefl _ _ (UNom u) = PRNom (parNomRefl u)
parRepRefl _ _ (ULam b) = PRHead EHLam (parNomRefl (ULam b))
parRepRefl _ _ (UApp f a) = PRHead EHApp (parNomRefl (UApp f a))
parRepRefl _ _ (UPack f a) = PRHead EHPack (parNomRefl (UPack f a))
parRepRefl _ _ (UOpen f a) = PRHead EHOpen (parNomRefl (UOpen f a))
parRepRefl _ _ (UCon d i as) = PRHead EHCon (parNomRefl (UCon d i as))
parRepRefl _ _ (UCase s alts) = PRHead EHCase (parNomRefl (UCase s alts))
parRepRefl _ _ (UIntAdd w a b) = PRHead EHIntAdd (parNomRefl (UIntAdd w a b))
parRepRefl _ _ (UPrimOp1 w op a) = PRHead EHPrimOp1 (parNomRefl (UPrimOp1 w op a))
parRepRefl _ _ (UPrimOp2 w op a b) = PRHead EHPrimOp2 (parNomRefl (UPrimOp2 w op a b))
parRepRefl _ _ (UUSum tag a) = PRHead EHUSum (parNomRefl (UUSum tag a))
parRepRefl _ _ (UCaseUSum s alts) = PRHead EHCaseUSum (parNomRefl (UCaseUSum s alts))
parRepRefl _ _ (UCaseLit s ks alts def) = PRHead EHCaseLit (parNomRefl (UCaseLit s ks alts def))
parRepRefl _ _ (UCaseR s alts) = PRHead EHCaseR (parNomRefl (UCaseR s alts))
parRepRefl _ _ (UFam f args) = PRHead EHFamily (parNomRefl (UFam f args))
parRepRefl _ _ (UFix b) = PRHead EHFix (parNomRefl (UFix b))

-- | 'parRepRefl' on a list.
parsRepRefl :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParsRep sig rt as as
parsRepRefl _ _ [] = PRNil
parsRepRefl sig rt (a : as) = PRCons (parRepRefl sig rt a) (parsRepRefl sig rt as)

-- | Lift a 'ParNom' step to 'ParRep'.
parNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParNom sig a b -> ParRep sig rt a b
parNomToRep sig rt a p = case p of
    PNVisibility -> case a of UVisibility v -> PRVisibility (Is v)
    PNLit -> PRLit
    PNVar -> PRVar
    PNLam pb -> PRHead EHLam (PNLam pb)
    PNApp pf pa -> PRHead EHApp (PNApp pf pa)
    PNPack pf pa -> PRHead EHPack (PNPack pf pa)
    PNOpen pf pa -> PRHead EHOpen (PNOpen pf pa)
    PNCon ps -> PRHead EHCon (PNCon ps)
    PNNode ps -> case a of
        UNode Zero _ [] -> case ps of
            PNNil -> PRCon Refl PRANil
        UNode Zero _ (_ : _) -> PRNodeZeroBad ps
        UNode (Succ _) _ as -> PRNodeSucc (parsNomToRep sig rt as ps)
    PNTyApp pf pa -> case a of
        UTyApp f _ -> PRApp (parNomToRep sig rt f pf) pa
    PNBind pb -> case a of
        UBind b -> PRBind (parNomToRep sig rt b pb)
    PNNom pu -> PRNom pu
    PNCase ps palts -> PRHead EHCase (PNCase ps palts)
    PNIntAdd pa pb -> PRHead EHIntAdd (PNIntAdd pa pb)
    PNIntAddValues -> PRHead EHIntAdd PNIntAddValues
    PNPrimOp1 pa -> PRHead EHPrimOp1 (PNPrimOp1 pa)
    PNPrimOp1Val eq -> PRHead EHPrimOp1 (PNPrimOp1Val eq)
    PNPrimOp2 pa pb -> PRHead EHPrimOp2 (PNPrimOp2 pa pb)
    PNPrimOp2Val eq -> PRHead EHPrimOp2 (PNPrimOp2Val eq)
    PNUSum pa -> PRHead EHUSum (PNUSum pa)
    PNCaseUSum ps palts -> PRHead EHCaseUSum (PNCaseUSum ps palts)
    PNMatchUSum pa palts -> PRHead EHCaseUSum (PNMatchUSum pa palts)
    PNCaseLit ps pa pd -> PRHead EHCaseLit (PNCaseLit ps pa pd)
    PNMatchLit pa pd -> PRHead EHCaseLit (PNMatchLit pa pd)
    PNCaseR ps palts -> PRHead EHCaseR (PNCaseR ps palts)
    PNFamily steps -> PRHead EHFamily (PNFamily steps)
    PNFamilyBeta rules rhs env chosen steps chosen2 -> PRHead EHFamily (PNFamilyBeta rules rhs env chosen steps chosen2)
    PNFix pb -> PRHead EHFix (PNFix pb)
    PNUnpack pw px pb -> PRHead EHOpen (PNUnpack pw px pb)
    PNBeta pb pa -> PRHead EHApp (PNBeta pb pa)
    PNMatch pas palts -> PRHead EHCase (PNMatch pas palts)
    PNMatchR pas palts -> PRHead EHCaseR (PNMatchR pas palts)
    PNUnroll pb -> PRHead EHFix (PNUnroll pb)

-- | Lift 'ParsNom' to 'ParsRep'.
parsNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParsNom sig as bs -> ParsRep sig rt as bs
parsNomToRep _ _ [] PNNil = PRNil
parsNomToRep sig rt (a : as) (PNCons p ps) = PRCons (parNomToRep sig rt a p) (parsNomToRep sig rt as ps)

-- | Lift a 'ParNom' step to 'ParRole' at any role.
parNomToRole :: foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) -> ParNom sig a b -> ParRole sig rt r a b
parNomToRole _ _ RNom _ p = PRoleNom p
parNomToRole sig rt RRep a p = PRoleRep (parNomToRep sig rt a p)
parNomToRole _ _ RPhant a p = PRolePhant (parNomTarget a p)

-- | Shifting preserves 'ParRole'.
parRoleShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (r :: Role) (a :: U) -> ParRole sig rt r a b -> ParRole sig rt r (shiftU c a) (shiftU c b)
parRoleShift _ _ c RNom a (PRoleNom p) = PRoleNom (parNomShift c a p)
parRoleShift sig rt c RRep a (PRoleRep p) = PRoleRep (parRepShift sig rt c a p)
parRoleShift _ _ c RPhant _ (PRolePhant (Is b)) = PRolePhant (Is (shiftU c b))

-- | Shifting preserves 'ParRoleArgs'.
parRoleArgsShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (rs :: List Role) (as :: List U) -> ParRoleArgs sig rt rs as bs -> ParRoleArgs sig rt rs (shiftUs c as) (shiftUs c bs)
parRoleArgsShift _ _ _ _ [] PRANil = PRANil
parRoleArgsShift sig rt c (r : rs) (a : as) (PRACons p rest) = PRACons (parRoleShift sig rt c r a p) (parRoleArgsShift sig rt c rs as rest)
parRoleArgsShift _ _ _ [] (_ : _) p = case p of {}

-- | Shifting preserves 'ParRep'.
parRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (a :: U) -> ParRep sig rt a b -> ParRep sig rt (shiftU c a) (shiftU c b)
parRepShift sig rt c a p = case p of
    PRVisibility target -> PRVisibility target
    PRLit -> case a of
        ULit _ -> PRLit
    PRVar -> case a of
        UVar _ -> PRVar
    PRCon eqU pras -> case uConSpineVal a eqU of
        Is2 d as -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
            Is bs -> case shiftApplyTyU c (UNode Zero d []) bs of
                Refl -> PRCon (shiftUConSpine c a eqU) (parRoleArgsShift sig rt c (rolesOf rt d) as pras)
    PRNew eqU ld sl pras -> case uConSpineVal a eqU of
        Is2 d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                    Is bs -> case shiftParamsU c (revUs bs) (eraseTy rep) of
                        Refl -> case shiftRevUs c bs of
                            Refl -> case sameLenUShift c (rolesOf rt d) as of
                                Refl -> PRNew (shiftUConSpine c a eqU) ld sl (parRoleArgsShift sig rt c (rolesOf rt d) as pras)
    PRApp pf pa -> case a of
        UTyApp f x -> PRApp (parRepShift sig rt c f pf) (parNomShift c x pa)
    PRNodeZeroBad ps -> case a of
        UNode Zero _ (x : xs) -> PRNodeZeroBad (parNomShifts c (x : xs) ps)
    PRNodeSucc ps -> case a of
        UNode (Succ _) _ as -> PRNodeSucc (parsRepShift sig rt c as ps)
    PRBind pb -> case a of
        UBind b -> PRBind (parRepShift sig rt (Succ c) b pb)
    PRNom pn -> case a of
        UNom u -> PRNom (parNomShift c u pn)
    PRHead eh pn -> PRHead (exprHeadShift @c eh) (parNomShift c a pn)

-- | 'parRepShift' on a list.
parsRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (as :: List U) -> ParsRep sig rt as bs -> ParsRep sig rt (shiftUs c as) (shiftUs c bs)
parsRepShift _ _ _ [] PRNil = PRNil
parsRepShift sig rt c (a : as) (PRCons p ps) = PRCons (parRepShift sig rt c a p) (parsRepShift sig rt c as ps)

-- | Substitution of a 'ParNom'-stepping replacement preserves 'ParRole'.
parRoleSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom sig s s' ->
    foreach (r :: Role) (a :: U) ->
    ParRole sig rt r a b ->
    ParRole sig rt r (substU c s a) (substU c s' b)
parRoleSubst _ _ c s ps RNom a (PRoleNom p) = PRoleNom (parNomSubst c s ps a p)
parRoleSubst sig rt c s ps RRep a (PRoleRep p) = PRoleRep (parRepSubst sig rt c s ps a p)
parRoleSubst _ _ c s ps RPhant _ (PRolePhant (Is b)) = case parNomTarget s ps of
    Is s' -> PRolePhant (Is (substU c s' b))

-- | Substitution of a 'ParNom'-stepping replacement preserves 'ParRoleArgs'.
parRoleArgsSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom sig s s' ->
    foreach (rs :: List Role) (as :: List U) ->
    ParRoleArgs sig rt rs as bs ->
    ParRoleArgs sig rt rs (substUs c s as) (substUs c s' bs)
parRoleArgsSubst _ _ _ _ _ _ [] PRANil = PRANil
parRoleArgsSubst sig rt c s ps (r : rs) (a : as) (PRACons p rest) =
    PRACons (parRoleSubst sig rt c s ps r a p) (parRoleArgsSubst sig rt c s ps rs as rest)
parRoleArgsSubst _ _ _ _ _ [] (_ : _) p = case p of {}

-- | Substitution of a 'ParNom'-stepping replacement preserves 'ParRep'.
parRepSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom sig s s' ->
    foreach (a :: U) ->
    ParRep sig rt a b ->
    ParRep sig rt (substU c s a) (substU c s' b)
parRepSubst sig rt c s ps a p = case p of
    PRVisibility target -> PRVisibility target
    PRLit -> case a of
        ULit _ -> PRLit
    PRVar -> case a of
        UVar x -> parRepVar sig rt s ps (thick c x)
    PRCon eqU pras -> case uConSpineVal a eqU of
        Is2 d as -> case parNomTarget s ps of
            Is s' -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                Is bs -> case substApplyTyU c s' (UNode Zero d []) bs of
                    Refl -> PRCon (substUConSpine c s a eqU) (parRoleArgsSubst sig rt c s ps (rolesOf rt d) as pras)
    PRNew eqU ld sl pras -> case uConSpineVal a eqU of
        Is2 d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parNomTarget s ps of
                    Is s' -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                        Is bs -> case substSubstParamsU c s' (revUs bs) (eraseTy rep) of
                            Refl -> case substRevUs c s' bs of
                                Refl -> case sameLenUSubst c s (rolesOf rt d) as of
                                    Refl -> PRNew (substUConSpine c s a eqU) ld sl (parRoleArgsSubst sig rt c s ps (rolesOf rt d) as pras)
    PRApp pf pa -> case a of
        UTyApp f x -> PRApp (parRepSubst sig rt c s ps f pf) (parNomSubst c s ps x pa)
    PRNodeZeroBad ps' -> case a of
        UNode Zero _ (x : xs) -> PRNodeZeroBad (parNomSubsts c s ps (x : xs) ps')
    PRNodeSucc ps' -> case a of
        UNode (Succ _) _ as -> PRNodeSucc (parsRepSubst sig rt c s ps as ps')
    PRBind pb -> case a of
        UBind b -> PRBind (parRepSubst sig rt (Succ c) (shiftU Zero s) (parNomShift Zero s ps) b pb)
    PRNom pn -> case a of
        UNom u -> PRNom (parNomSubst c s ps u pn)
    PRHead eh pn -> PRHead (exprHeadSubst @c @s eh) (parNomSubst c s ps a pn)

-- | Variable case of 'parRepSubst'.
parRepVar :: foreach (sig :: Sig) (rt :: RoleTable) (s :: U) -> ParNom sig s s' -> foreach (m :: Maybe Nat) -> ParRep sig rt (substVarU s m) (substVarU s' m)
parRepVar sig rt s ps Nothing = parNomToRep sig rt s ps
parRepVar _ _ _ _ (Just _) = PRVar

-- | 'parRepSubst' on a list.
parsRepSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) ->
    ParNom sig s s' ->
    foreach (as :: List U) ->
    ParsRep sig rt as bs ->
    ParsRep sig rt (substUs c s as) (substUs c s' bs)
parsRepSubst _ _ _ _ _ [] PRNil = PRNil
parsRepSubst sig rt c s ps (a : as) (PRCons p rest) = PRCons (parRepSubst sig rt c s ps a p) (parsRepSubst sig rt c s ps as rest)

-- | Weaken a 'ParRole' step along 'RoleGe'.
parRoleGe ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (req :: Role) (a :: U) ->
    RoleGe r req ->
    ParRole sig rt r a b ->
    ParRole sig rt req a b
parRoleGe sig rt r RPhant a _ pr = PRolePhant (parRoleTarget sig rt r a pr)
parRoleGe _ _ RRep RRep _ RGRep pr = pr
parRoleGe _ _ RNom RNom _ RGNom pr = pr
parRoleGe sig rt RNom RRep a RGNom (PRoleNom pn) = PRoleRep (parNomToRep sig rt a pn)

-- | Look up a role-indexed parameter step in a saturated 'ParRoleArgs'.
parRoleArgsNth ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) (p :: Nat) (req :: Role) ->
    sameLenU rs bs :~: True ->
    Lookup rs p r ->
    RoleGe r req ->
    ParRoleArgs sig rt rs bs cs ->
    ParRole sig rt req (nthU bs p) (nthU cs p)
parRoleArgsNth _ _ [] [] _ _ _ l _ PRANil = case l of {}
parRoleArgsNth _ _ (_ : _) [] _ _ sl _ _ PRANil = case sl of {}
parRoleArgsNth sig rt (r : _) (b : _) Zero req _ LHere ge (PRACons pr _) = parRoleGe sig rt r req b ge pr
parRoleArgsNth sig rt (_ : rs) (_ : bs) (Succ p) req sl (LThere l) ge (PRACons _ rest) = parRoleArgsNth sig rt rs bs p req sl l ge rest
parRoleArgsNth _ _ [] (_ : _) _ _ sl _ _ _ = case sl of {}

-- | Extract 'ParNom' from 'ParRole' at 'RNom'.
unPRoleNom :: ParRole sig rt RNom a b -> ParNom sig a b
unPRoleNom (PRoleNom p) = p

-- | Extract 'ParRep' from 'ParRole' at 'RRep'.
unPRoleRep :: ParRole sig rt RRep a b -> ParRep sig rt a b
unPRoleRep (PRoleRep p) = p

-- | Peel curried 'TApp' arguments matching a 'RoleArgs' derivation.
conPartsRoleArgsAcc ::
    forall f us rt rs drs req.
    Is (applyTyArgs f us) ->
    RoleArgs rt rs us drs req ->
    Is2 f us
conPartsRoleArgsAcc (Is f) RANil = Is2 f []
conPartsRoleArgsAcc it (RACons (_ :: RoleTy rt rs u r0) (rest :: RoleArgs rt rs us' drs' req)) =
    case conPartsRoleArgsAcc @(TApp f u) @us' it rest of
        Is2 (TApp f' u') us'' -> Is2 f' (u' : us'')

-- | Recover retained head and arguments from @Is (tConApp d us)@ and 'RoleArgs'.
conPartsRoleArgs ::
    forall d drs us rt rs req.
    Lookup rt d drs ->
    Is (tConApp d us) ->
    RoleArgs rt rs us drs req ->
    Is2 d us
conPartsRoleArgs _ it rargs = case conPartsRoleArgsAcc @(TCon d) @us it rargs of
    Is2 (TCon d') us -> Is2 d' us

{- | Lift role-checked parameter steps through 'substParamsU' on a role-checked
type. Used by 'triangleRep' when 'PRNew' unfolds a newtype body.
-}
parRoleSubstParams ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (t :: Ty) (req :: Role) ->
    RoleTy rt rs t req ->
    ParRoleArgs sig rt rs bs cs ->
    ParRole sig rt req (substParamsU bs (eraseTy t)) (substParamsU cs (eraseTy t))
parRoleSubstParams sig rt rs bs _ t RPhant _ pras = case parRoleArgsTarget sig rt rs bs pras of
    Is cs -> PRolePhant (Is (substParamsU cs (eraseTy t)))
parRoleSubstParams sig rt rs bs sl t RNom rty pras = case rty of
    RTSort -> PRoleNom (PNNode PNNil)
    RTTypeHead rr -> case t of
        TTypeHead _ r -> PRoleNom (PNNode (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl r RNom rr pras))) PNNil))
    RTLevity -> PRoleNom (PNNode PNNil)
    RTLevVal -> PRoleNom (PNNode PNNil)
    RTRuntimeRep -> PRoleNom (PNNode PNNil)
    RTRepBoxed rl -> case t of
        TRepBoxed l -> PRoleNom (PNNode (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl l RNom rl pras))) PNNil))
    RTRepScalar -> PRoleNom (PNNode PNNil)
    RTRepTuple rrs -> case t of
        TRepTuple reps -> PRoleNom (PNNode (parRoleSubstParamsNomWrapped sig rt rs bs sl reps rrs pras))
    RTRepSum rrs -> case t of
        TRepSum reps -> PRoleNom (PNNode (parRoleSubstParamsNomWrapped sig rt rs bs sl reps rrs pras))
    RTStatePrim rs' -> case t of
        TStatePrim s -> PRoleNom (PNNode (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl s RNom rs' pras))) PNNil))
    RTUTuple rrs rts -> case t of
        TUnboxedTuple reps ts ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (PNNode (parRoleSubstParamsNomTys sig rt rs bs sl reps rrs pras)))
                        (PNCons (PNNode (parRoleSubstParamsNomTys sig rt rs bs sl ts rts pras)) PNNil)
                    )
                )
    RTUSum rrs rts -> case t of
        TUnboxedSum reps ts ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (PNNode (parRoleSubstParamsNomTys sig rt rs bs sl reps rrs pras)))
                        (PNCons (PNNode (parRoleSubstParamsNomTys sig rt rs bs sl ts rts pras)) PNNil)
                    )
                )
    RTMatchability -> PRoleNom (PNNode PNNil)
    RTMultiplicity -> PRoleNom (PNNode PNNil)
    RTMultOne -> PRoleNom (PNNode PNNil)
    RTMultMany -> PRoleNom (PNNode PNNil)
    RTMultMul rp rq -> case t of
        TMultMul p q ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl p RNom rp pras)))
                        (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl q RNom rq pras))) PNNil)
                    )
                )
    RTSize -> PRoleNom (PNNode PNNil)
    RTExtSize -> PRoleNom (PNNode PNNil)
    RTSize0 -> PRoleNom (PNNode PNNil)
    RTSolo ra -> case t of
        TSolo a -> PRoleNom (PNNode (PNCons (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras)) PNNil))
    RTSizeUp ri -> case t of
        TSizeUp i -> PRoleNom (PNNode (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras))) PNNil))
    RTSizeMax ri rj -> case t of
        TSizeMax i j ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                        (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl j RNom rj pras))) PNNil)
                    )
                )
    RTSizeFin ri -> case t of
        TSizeFin i -> PRoleNom (PNNode (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras))) PNNil))
    RTSizeInfty -> PRoleNom (PNNode PNNil)
    RTSizeLt ri rj -> case t of
        TSizeLt _ i j ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                        (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl j RNom rj pras))) PNNil)
                    )
                )
    RTSizeLe ri rj -> case t of
        TSizeLe _ i j ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                        (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl j RNom rj pras))) PNNil)
                    )
                )
    RTSizeSub ra rb -> case t of
        TSizeSub a b ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras)))
                        (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl b RNom rb pras))) PNNil)
                    )
                )
    RTDelayed rmf ri rf -> case t of
        TDelayed _ mf i f ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl mf RNom rmf pras)))
                        ( PNCons
                            (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                            (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl f RNom rf pras))) PNNil)
                        )
                    )
                )
    RTSizeArr rp rb -> case t of
        TSizeArr p b ->
            PRoleNom
                ( PNNode
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl p RNom rp pras)))
                        (PNCons (unPRoleNom (parRoleSubstParams sig rt rs bs sl b RNom rb pras)) PNNil)
                    )
                )
    RTVar l ge -> case t of
        TVar p -> parRoleArgsNth sig rt rs bs p RNom sl l ge pras
    RTArr rm rpi rh1 rh2 ra rb -> case t of
        TArr tm m mp h1 h2 a b -> case parRoleArgsTarget sig rt rs bs pras of
            Is cs -> case paramsWeakenU bs (eraseTy b) of
                Refl -> case paramsWeakenU cs (eraseTy b) of
                    Refl ->
                        PRoleNom
                            ( parNomFun
                                tm
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl m RNom rm pras))
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl mp RNom rpi pras))
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl h1 RNom rh1 pras))
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl h2 RNom rh2 pras))
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))
                                (parNomShift Zero (substParamsU bs (eraseTy b)) (unPRoleNom (parRoleSubstParams sig rt rs bs sl b RNom rb pras)))
                            )
    RTAll rm rk rb -> case t of
        TAll _ m k b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleNom
                        ( PNNode
                            ( PNCons
                                (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl m RNom rm pras)))
                                ( PNCons
                                    (parRoleSubstParamsKindNom sig rt rs bs sl k rk pras)
                                    ( PNCons
                                        (PNBind (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RNom rb pras')))
                                        PNNil
                                    )
                                )
                            )
                        )
    RTExists rk rb -> case t of
        TExists _ k b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleNom
                        ( PNNode
                            ( PNCons
                                (parRoleSubstParamsKindNom sig rt rs bs sl k rk pras)
                                ( PNCons
                                    (PNBind (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RNom rb pras')))
                                    PNNil
                                )
                            )
                        )
    RTPi rpi ra rb -> case t of
        TPi tm vis mp a b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                    pLifted = PNNode (PNCons (PNNom (PNNode (PNCons (PNNom (PNNode PNNil)) PNNil))) PNNil)
                 in PRoleNom
                        ( parNomFun
                            tm
                            (PNCon PNNil)
                            (unPRoleNom (parRoleSubstParams sig rt rs bs sl mp RNom rpi pras))
                            pLifted
                            pLifted
                            (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))
                            (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RNom rb pras'))
                        )
    RTCoArr rk1 rk2 r1 r2 rb -> case t of
        TCoArr k1 k2 t1 t2 b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleNom
                        ( PNNode
                            ( PNCons
                                (PNNom (parRoleSubstParamsKindNom sig rt rs bs sl k1 rk1 pras))
                                ( PNCons
                                    (PNNom (parRoleSubstParamsKindNom sig rt rs bs sl k2 rk2 pras))
                                    ( PNCons
                                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t1 RNom r1 pras)))
                                        ( PNCons
                                            (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t2 RNom r2 pras)))
                                            (PNCons (PNBind (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RNom rb pras'))) PNNil)
                                        )
                                    )
                                )
                            )
                        )
    RTCoArrR r1 r2 rb -> case t of
        TCoArrR t1 t2 b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleNom
                        ( PNNode
                            ( PNCons
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl t1 RNom r1 pras))
                                ( PNCons
                                    (unPRoleNom (parRoleSubstParams sig rt rs bs sl t2 RNom r2 pras))
                                    (PNCons (PNBind (unPRoleNom (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RNom rb pras'))) PNNil)
                                )
                            )
                        )
    RTPrim -> case t of
        TPrim _ -> PRoleNom (PNNode PNNil)
    RTCon -> case t of
        TCon _ -> PRoleNom (PNNode PNNil)
    RTApp rf ra -> case t of
        TApp f a ->
            PRoleNom
                ( PNTyApp
                    (unPRoleNom (parRoleSubstParams sig rt rs bs sl f RNom rf pras))
                    (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))
                )
    RTDApp l rargs -> case conPartsRoleArgs l (Is t) rargs of
        Is2 d us -> case eraseTConApp d us of
            Refl -> case parRoleArgsTarget sig rt rs bs pras of
                Is cs -> case substParamsApplyTyU bs (UNode Zero d []) (eraseTys us) of
                    Refl -> case substParamsApplyTyU cs (UNode Zero d []) (eraseTys us) of
                        Refl ->
                            PRoleNom
                                ( parNomApplyTy
                                    (PNNode PNNil :: ParNom sig (UNode Zero d []) (UNode Zero d []))
                                    (parRoleSubstParamsNomArgs sig rt rs bs sl us rargs pras)
                                )
    RTCApp rf -> case t of
        TCApp f _ ->
            PRoleNom
                ( PNTyApp
                    (unPRoleNom (parRoleSubstParams sig rt rs bs sl f RNom rf pras))
                    parNomReflBullet
                )
    RTCast rt0 -> case t of
        TCast u _ -> parRoleSubstParams sig rt rs bs sl u RNom rt0 pras
    RTFamily ra -> case t of
        TFam _ args -> PRoleNom (PNFamily (parRoleSubstParamsNomTys sig rt rs bs sl args ra pras))
    RTPro _ rfs -> case t of
        TPro _ _ _ fs -> PRoleNom (PNCon (parRoleSubstParamsNomTys sig rt rs bs sl fs rfs pras))
    RTHidden rp -> case t of
        THidden p -> PRoleNom (PNOpen (parRoleSubstParamsE sig rt rs bs sl p rp pras) PNVar)
    RTTm re -> case t of
        TTm e -> PRoleNom (parRoleSubstParamsE sig rt rs bs sl e re pras)
parRoleSubstParams sig rt rs bs sl t RRep rty pras = case rty of
    RTSort -> PRoleRep (PRNodeSucc PRNil)
    RTTypeHead rr -> case t of
        TTypeHead _ r -> PRoleRep (PRNodeSucc (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl r RNom rr pras))) PRNil))
    RTLevity -> PRoleRep (PRNodeSucc PRNil)
    RTLevVal -> PRoleRep (PRNodeSucc PRNil)
    RTRuntimeRep -> PRoleRep (PRNodeSucc PRNil)
    RTRepBoxed rl -> case t of
        TRepBoxed l -> PRoleRep (PRNodeSucc (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl l RNom rl pras))) PRNil))
    RTRepScalar -> PRoleRep (PRNodeSucc PRNil)
    RTRepTuple rrs -> case t of
        TRepTuple reps -> PRoleRep (PRNodeSucc (parRoleSubstParamsRepNomWrapped sig rt rs bs sl reps rrs pras))
    RTRepSum rrs -> case t of
        TRepSum reps -> PRoleRep (PRNodeSucc (parRoleSubstParamsRepNomWrapped sig rt rs bs sl reps rrs pras))
    RTStatePrim rs' -> case t of
        TStatePrim s -> PRoleRep (PRNodeSucc (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl s RNom rs' pras))) PRNil))
    RTUTuple rrs rts -> case t of
        TUnboxedTuple reps ts ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (PNNode (parRoleSubstParamsNomTys sig rt rs bs sl reps rrs pras)))
                        (PRCons (PRNodeSucc (parRoleSubstParamsRepTys sig rt rs bs sl ts rts pras)) PRNil)
                    )
                )
    RTUSum rrs rts -> case t of
        TUnboxedSum reps ts ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (PNNode (parRoleSubstParamsNomTys sig rt rs bs sl reps rrs pras)))
                        (PRCons (PRNodeSucc (parRoleSubstParamsRepTys sig rt rs bs sl ts rts pras)) PRNil)
                    )
                )
    RTMatchability -> PRoleRep (PRNodeSucc PRNil)
    RTMultiplicity -> PRoleRep (PRNodeSucc PRNil)
    RTMultOne -> PRoleRep (PRNodeSucc PRNil)
    RTMultMany -> PRoleRep (PRNodeSucc PRNil)
    RTMultMul rp rq -> case t of
        TMultMul p q ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl p RNom rp pras)))
                        (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl q RNom rq pras))) PRNil)
                    )
                )
    RTSize -> PRoleRep (PRNodeSucc PRNil)
    RTExtSize -> PRoleRep (PRNodeSucc PRNil)
    RTSize0 -> PRoleRep (PRNodeSucc PRNil)
    RTSolo ra -> case t of
        TSolo a -> PRoleRep (PRNodeSucc (PRCons (unPRoleRep (parRoleSubstParams sig rt rs bs sl a RRep ra pras)) PRNil))
    RTSizeUp ri -> case t of
        TSizeUp i -> PRoleRep (PRNodeSucc (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras))) PRNil))
    RTSizeMax ri rj -> case t of
        TSizeMax i j ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                        (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl j RNom rj pras))) PRNil)
                    )
                )
    RTSizeFin ri -> case t of
        TSizeFin i -> PRoleRep (PRNodeSucc (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras))) PRNil))
    RTSizeInfty -> PRoleRep (PRNodeSucc PRNil)
    RTSizeLt ri rj -> case t of
        TSizeLt _ i j ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                        (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl j RNom rj pras))) PRNil)
                    )
                )
    RTSizeLe ri rj -> case t of
        TSizeLe _ i j ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                        (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl j RNom rj pras))) PRNil)
                    )
                )
    RTSizeSub ra rb -> case t of
        TSizeSub a b ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras)))
                        (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl b RNom rb pras))) PRNil)
                    )
                )
    RTDelayed rmf ri rf -> case t of
        TDelayed _ mf i f ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl mf RNom rmf pras)))
                        ( PRCons
                            (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl i RNom ri pras)))
                            (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl f RNom rf pras))) PRNil)
                        )
                    )
                )
    RTSizeArr rp rb -> case t of
        TSizeArr p b ->
            PRoleRep
                ( PRNodeSucc
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl p RNom rp pras)))
                        (PRCons (unPRoleRep (parRoleSubstParams sig rt rs bs sl b RRep rb pras)) PRNil)
                    )
                )
    RTVar l ge -> case t of
        TVar p -> parRoleArgsNth sig rt rs bs p RRep sl l ge pras
    RTArr rm rpi rh1 rh2 ra rb -> case t of
        TArr tm m mp h1 h2 a b -> case parRoleArgsTarget sig rt rs bs pras of
            Is cs -> case paramsWeakenU bs (eraseTy b) of
                Refl -> case paramsWeakenU cs (eraseTy b) of
                    Refl ->
                        PRoleRep
                            ( parRepFun
                                tm
                                VisibleClass
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl m RNom rm pras))
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl mp RNom rpi pras))
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl h1 RNom rh1 pras))
                                (unPRoleNom (parRoleSubstParams sig rt rs bs sl h2 RNom rh2 pras))
                                (unPRoleRep (parRoleSubstParams sig rt rs bs sl a RRep ra pras))
                                (parRepShift sig rt Zero (substParamsU bs (eraseTy b)) (unPRoleRep (parRoleSubstParams sig rt rs bs sl b RRep rb pras)))
                            )
    RTAll rm rk rb -> case t of
        TAll _ m k b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleRep
                        ( PRNodeSucc
                            ( PRCons
                                (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl m RNom rm pras)))
                                ( PRCons
                                    (parRoleSubstParamsKindRep sig rt rs bs sl k rk pras)
                                    ( PRCons
                                        (PRBind (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RRep rb pras')))
                                        PRNil
                                    )
                                )
                            )
                        )
    RTExists rk rb -> case t of
        TExists _ k b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleRep
                        ( PRNodeSucc
                            ( PRCons
                                (parRoleSubstParamsKindRep sig rt rs bs sl k rk pras)
                                ( PRCons
                                    (PRBind (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RRep rb pras')))
                                    PRNil
                                )
                            )
                        )
    RTPi rpi ra rb -> case t of
        TPi tm vis mp a b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                    pLifted = PNNode (PNCons (PNNom (PNNode (PNCons (PNNom (PNNode PNNil)) PNNil))) PNNil)
                 in PRoleRep
                        ( parRepFun
                            tm
                            (retClass vis)
                            (PNCon PNNil)
                            (unPRoleNom (parRoleSubstParams sig rt rs bs sl mp RNom rpi pras))
                            pLifted
                            pLifted
                            (parNomToRep sig rt (substParamsU bs (eraseTy a)) (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras)))
                            (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RRep rb pras'))
                        )
    RTCoArr rk1 rk2 r1 r2 rb -> case t of
        TCoArr k1 k2 t1 t2 b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleRep
                        ( PRNodeSucc
                            ( PRCons
                                (PRNom (parRoleSubstParamsKindNom sig rt rs bs sl k1 rk1 pras))
                                ( PRCons
                                    (PRNom (parRoleSubstParamsKindNom sig rt rs bs sl k2 rk2 pras))
                                    ( PRCons
                                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t1 RNom r1 pras)))
                                        ( PRCons
                                            (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t2 RNom r2 pras)))
                                            (PRCons (PRBind (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RRep rb pras'))) PRNil)
                                        )
                                    )
                                )
                            )
                        )
    RTCoArrR r1 r2 rb -> case t of
        TCoArrR t1 t2 b -> case sameLenUShift Zero rs bs of
            Refl ->
                let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in PRoleRep
                        ( PRNodeSucc
                            ( PRCons
                                (unPRoleRep (parRoleSubstParams sig rt rs bs sl t1 RRep r1 pras))
                                ( PRCons
                                    (unPRoleRep (parRoleSubstParams sig rt rs bs sl t2 RRep r2 pras))
                                    (PRCons (PRBind (unPRoleRep (parRoleSubstParams sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b RRep rb pras'))) PRNil)
                                )
                            )
                        )
    RTPrim -> case t of
        TPrim _ -> PRoleRep (PRNodeSucc PRNil)
    RTCon -> case t of
        TCon _ -> PRoleRep (PRCon Refl PRANil)
    RTApp rf ra -> case t of
        TApp f a ->
            PRoleRep
                ( PRApp
                    (unPRoleRep (parRoleSubstParams sig rt rs bs sl f RRep rf pras))
                    (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))
                )
    RTDApp l rargs -> case conPartsRoleArgs l (Is t) rargs of
        Is2 d us -> case eraseTConApp d us of
            Refl -> case parRoleArgsTarget sig rt rs bs pras of
                Is cs -> case substParamsApplyTyU bs (UNode Zero d []) (eraseTys us) of
                    Refl -> case substParamsApplyTyU cs (UNode Zero d []) (eraseTys us) of
                        Refl -> case rolesOfLookup rt l of
                            Refl ->
                                PRoleRep
                                    ( PRCon
                                        (uConSpineConApp d (substParamsUs bs (eraseTys us)))
                                        (parRoleSubstParamsRepArgs sig rt rs bs sl us (rolesOf rt d) rargs pras)
                                    )
    RTCApp rf -> case t of
        TCApp f _ ->
            PRoleRep
                ( PRApp
                    (unPRoleRep (parRoleSubstParams sig rt rs bs sl f RRep rf pras))
                    parNomReflBullet
                )
    RTCast rt0 -> case t of
        TCast u _ -> parRoleSubstParams sig rt rs bs sl u RRep rt0 pras
    RTFamily ra -> case t of
        TFam _ args -> PRoleRep (PRHead EHFamily (PNFamily (parRoleSubstParamsNomTys sig rt rs bs sl args ra pras)))
    RTPro _ rfs -> case t of
        TPro _ _ _ fs -> PRoleRep (PRHead EHCon (PNCon (parRoleSubstParamsNomTys sig rt rs bs sl fs rfs pras)))
    RTHidden rp -> case t of
        THidden p ->
            PRoleRep
                ( parNomToRep
                    sig
                    rt
                    (UOpen (substParamsU bs (eraseE p)) (UVar (Succ Zero)))
                    (PNOpen (parRoleSubstParamsE sig rt rs bs sl p rp pras) PNVar)
                )
    RTTm re -> case t of
        TTm e ->
            PRoleRep
                ( parNomToRep
                    sig
                    rt
                    (substParamsU bs (eraseE e))
                    (parRoleSubstParamsE sig rt rs bs sl e re pras)
                )

-- | 'parRoleSubstParams' on a kind at nominal polarity.
parRoleSubstParamsKindNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (k :: Kind) ->
    RoleKind rt rs k ->
    ParRoleArgs sig rt rs bs cs ->
    ParNom sig (substParamsU bs (eraseKind k)) (substParamsU cs (eraseKind k))
parRoleSubstParamsKindNom sig rt rs bs sl (KTy KClassSort a) (RKTySort ra) pras =
    PNNode (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))) PNNil)
parRoleSubstParamsKindNom sig rt rs bs sl (KTy (KClassVal h) a) (RKTyVal rh ra) pras =
    PNNode
        ( PNCons
            (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl h RNom rh pras)))
            (PNCons (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))) PNNil)
        )
parRoleSubstParamsKindNom sig rt rs bs sl (KFun m k1 k2) (RKFun rm rk1 rk2) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNNode
                ( PNCons
                    (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl m RNom rm pras)))
                    ( PNCons
                        (parRoleSubstParamsKindNom sig rt rs bs sl k1 rk1 pras)
                        (PNCons (PNBind (parRoleSubstParamsKindNom sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl k2 rk2 pras')) PNNil)
                    )
                )
parRoleSubstParamsKindNom sig rt rs bs sl (KCoFun t1 t2 k) (RKCoFun r1 r2 rk) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNNode
                ( PNCons
                    (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t1 RNom r1 pras)))
                    ( PNCons
                        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t2 RNom r2 pras)))
                        (PNCons (PNBind (parRoleSubstParamsKindNom sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl k rk pras')) PNNil)
                    )
                )

-- | 'parRoleSubstParams' on a kind at representational polarity.
parRoleSubstParamsKindRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (k :: Kind) ->
    RoleKind rt rs k ->
    ParRoleArgs sig rt rs bs cs ->
    ParRep sig rt (substParamsU bs (eraseKind k)) (substParamsU cs (eraseKind k))
parRoleSubstParamsKindRep sig rt rs bs sl (KTy KClassSort a) (RKTySort ra) pras =
    PRNodeSucc (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))) PRNil)
parRoleSubstParamsKindRep sig rt rs bs sl (KTy (KClassVal h) a) (RKTyVal rh ra) pras =
    PRNodeSucc
        ( PRCons
            (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl h RNom rh pras)))
            (PRCons (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl a RNom ra pras))) PRNil)
        )
parRoleSubstParamsKindRep sig rt rs bs sl (KFun m k1 k2) (RKFun rm rk1 rk2) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PRNodeSucc
                ( PRCons
                    (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl m RNom rm pras)))
                    ( PRCons
                        (parRoleSubstParamsKindRep sig rt rs bs sl k1 rk1 pras)
                        (PRCons (PRBind (parRoleSubstParamsKindRep sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl k2 rk2 pras')) PRNil)
                    )
                )
parRoleSubstParamsKindRep sig rt rs bs sl (KCoFun t1 t2 k) (RKCoFun r1 r2 rk) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PRNodeSucc
                ( PRCons
                    (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t1 RNom r1 pras)))
                    ( PRCons
                        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl t2 RNom r2 pras)))
                        (PRCons (PRBind (parRoleSubstParamsKindRep sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl k rk pras')) PRNil)
                    )
                )

-- | 'parRoleSubstParams' on 'RoleArgs' at 'RNom' demand.
parRoleSubstParamsNomArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (us :: List Ty) ->
    RoleArgs rt rs us drs RNom ->
    ParRoleArgs sig rt rs bs cs ->
    ParsNom sig (substParamsUs bs (eraseTys us)) (substParamsUs cs (eraseTys us))
parRoleSubstParamsNomArgs _ _ _ _ _ [] RANil _ = PNNil
parRoleSubstParamsNomArgs sig rt rs bs sl (u : us) (RACons ru rest) pras =
    PNCons
        (unPRoleNom (parRoleSubstParams sig rt rs bs sl u RNom ru pras))
        (parRoleSubstParamsNomArgs sig rt rs bs sl us rest pras)

-- | 'parRoleSubstParams' on 'RoleArgs' at 'RRep' demand.
parRoleSubstParamsRepArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (us :: List Ty) (drs :: List Role) ->
    RoleArgs rt rs us drs RRep ->
    ParRoleArgs sig rt rs bs cs ->
    ParRoleArgs sig rt drs (substParamsUs bs (eraseTys us)) (substParamsUs cs (eraseTys us))
parRoleSubstParamsRepArgs _ _ _ _ _ [] _ RANil _ = PRANil
parRoleSubstParamsRepArgs sig rt rs bs sl (u : us) (r : drs) (RACons ru rest) pras =
    PRACons
        (parRoleSubstParams sig rt rs bs sl u r ru pras)
        (parRoleSubstParamsRepArgs sig rt rs bs sl us drs rest pras)
parRoleSubstParamsRepArgs _ _ _ _ _ (_ : _) [] r _ = case r of {}

-- | 'parRoleSubstParams' on 'RoleTys' at 'RNom' demand.
parRoleSubstParamsNomTys ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (us :: List Ty) ->
    RoleTys rt rs us RNom ->
    ParRoleArgs sig rt rs bs cs ->
    ParsNom sig (substParamsUs bs (eraseTys us)) (substParamsUs cs (eraseTys us))
parRoleSubstParamsNomTys _ _ _ _ _ [] RTysNil _ = PNNil
parRoleSubstParamsNomTys sig rt rs bs sl (u : us) (RTysCons ru rest) pras =
    PNCons
        (unPRoleNom (parRoleSubstParams sig rt rs bs sl u RNom ru pras))
        (parRoleSubstParamsNomTys sig rt rs bs sl us rest pras)

-- | 'parRoleSubstParams' on 'RoleTys' at 'RNom' demand, wrapped in 'UNom'.
parRoleSubstParamsNomWrapped ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (us :: List Ty) ->
    RoleTys rt rs us RNom ->
    ParRoleArgs sig rt rs bs cs ->
    ParsNom sig (substParamsUs bs (eraseNomTys us)) (substParamsUs cs (eraseNomTys us))
parRoleSubstParamsNomWrapped _ _ _ _ _ [] RTysNil _ = PNNil
parRoleSubstParamsNomWrapped sig rt rs bs sl (u : us) (RTysCons ru rest) pras =
    PNCons
        (PNNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl u RNom ru pras)))
        (parRoleSubstParamsNomWrapped sig rt rs bs sl us rest pras)

-- | 'parRoleSubstParams' on 'RoleTys' at 'RNom' demand, wrapped in 'UNom', lifted to 'ParsRep'.
parRoleSubstParamsRepNomWrapped ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (us :: List Ty) ->
    RoleTys rt rs us RNom ->
    ParRoleArgs sig rt rs bs cs ->
    ParsRep sig rt (substParamsUs bs (eraseNomTys us)) (substParamsUs cs (eraseNomTys us))
parRoleSubstParamsRepNomWrapped _ _ _ _ _ [] RTysNil _ = PRNil
parRoleSubstParamsRepNomWrapped sig rt rs bs sl (u : us) (RTysCons ru rest) pras =
    PRCons
        (PRNom (unPRoleNom (parRoleSubstParams sig rt rs bs sl u RNom ru pras)))
        (parRoleSubstParamsRepNomWrapped sig rt rs bs sl us rest pras)

-- | 'parRoleSubstParams' on 'RoleTys' at 'RRep' demand.
parRoleSubstParamsRepTys ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (us :: List Ty) ->
    RoleTys rt rs us RRep ->
    ParRoleArgs sig rt rs bs cs ->
    ParsRep sig rt (substParamsUs bs (eraseTys us)) (substParamsUs cs (eraseTys us))
parRoleSubstParamsRepTys _ _ _ _ _ [] RTysNil _ = PRNil
parRoleSubstParamsRepTys sig rt rs bs sl (u : us) (RTysCons ru rest) pras =
    PRCons
        (unPRoleRep (parRoleSubstParams sig rt rs bs sl u RRep ru pras))
        (parRoleSubstParamsRepTys sig rt rs bs sl us rest pras)

-- | Casting every element of an unboxed tuple leaves its erased element list unchanged.
eraseCastUTupleElems ::
    foreach (i :: Nat) (rco :: RCo) (es :: List Expr) ->
    eraseEs (castUTupleElems i rco es) :~: eraseEs es
eraseCastUTupleElems _ _ [] = Refl
eraseCastUTupleElems i rco (_ : es) = case eraseCastUTupleElems (Succ i) rco es of Refl -> Refl

-- | 'parRoleSubstParams' on an expression at nominal polarity.
parRoleSubstParamsE ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (e :: Expr) ->
    RoleExpr rt rs e ->
    ParRoleArgs sig rt rs bs cs ->
    ParNom sig (substParamsU bs (eraseE e)) (substParamsU cs (eraseE e))
parRoleSubstParamsE _ _ _ _ _ (EMatch _) REMatch _ = PNCon PNNil
parRoleSubstParamsE _ _ _ _ _ EMultOne REMultOne _ = PNNode PNNil
parRoleSubstParamsE _ _ _ _ _ EMultMany REMultMany _ = PNNode PNNil
parRoleSubstParamsE sig rt rs bs sl (EMultMul p q) (REMultMul rp rq) pras =
    PNNode
        ( PNCons
            (PNNom (parRoleSubstParamsE sig rt rs bs sl p rp pras))
            (PNCons (PNNom (parRoleSubstParamsE sig rt rs bs sl q rq pras)) PNNil)
        )
parRoleSubstParamsE _ _ _ _ _ ESize0 RESize0 _ = PNNode PNNil
parRoleSubstParamsE sig rt rs bs sl (ESizeUp i) (RESizeUp ri) pras =
    PNNode (PNCons (PNNom (parRoleSubstParamsE sig rt rs bs sl i ri pras)) PNNil)
parRoleSubstParamsE sig rt rs bs sl (ESizeMax i j) (RESizeMax ri rj) pras =
    PNNode
        ( PNCons
            (PNNom (parRoleSubstParamsE sig rt rs bs sl i ri pras))
            (PNCons (PNNom (parRoleSubstParamsE sig rt rs bs sl j rj pras)) PNNil)
        )
parRoleSubstParamsE sig rt rs bs sl (ESizeFin i) (RESizeFin ri) pras =
    PNNode (PNCons (PNNom (parRoleSubstParamsE sig rt rs bs sl i ri pras)) PNNil)
parRoleSubstParamsE _ _ _ _ _ ESizeInfty RESizeInfty _ = PNNode PNNil
parRoleSubstParamsE _ _ _ _ _ (ELit _) RELit _ = PNLit
parRoleSubstParamsE sig rt rs bs sl (EVar p) (REVar l ge) pras =
    unPRoleNom (parRoleArgsNth sig rt rs bs p RNom sl l ge pras)
parRoleSubstParamsE sig rt rs bs sl (ELam _ _ _ b) (RELam _ _ rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras')
parRoleSubstParamsE sig rt rs bs sl (ELamR _ _ _ _ b) (RELamR _ _ rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras')
parRoleSubstParamsE sig rt rs bs sl (ESolo e) (RESolo re) pras = case parRoleArgsTarget sig rt rs bs pras of
    Is cs -> case paramsWeakenU bs (eraseE e) of
        Refl -> case paramsWeakenU cs (eraseE e) of
            Refl -> PNLam (PNApp PNVar (parNomShift Zero (substParamsU bs (eraseE e)) (parRoleSubstParamsE sig rt rs bs sl e re pras)))
parRoleSubstParamsE sig rt rs bs sl (ECaseSolo producer arm) (RECaseSolo rp ra) pras =
    PNApp
        (parRoleSubstParamsE sig rt rs bs sl producer rp pras)
        (parRoleSubstParamsE sig rt rs bs sl arm ra pras)
parRoleSubstParamsE sig rt rs bs sl (EIntAdd _ f a) (REIntAdd rf ra) pras =
    PNIntAdd
        (parRoleSubstParamsE sig rt rs bs sl f rf pras)
        (parRoleSubstParamsE sig rt rs bs sl a ra pras)
parRoleSubstParamsE sig rt rs bs sl (EPrimOp1 _ _ a) (REPrimOp1 ra) pras =
    PNPrimOp1 (parRoleSubstParamsE sig rt rs bs sl a ra pras)
parRoleSubstParamsE sig rt rs bs sl (EPrimOp2 _ _ a b) (REPrimOp2 ra rb) pras =
    PNPrimOp2
        (parRoleSubstParamsE sig rt rs bs sl a ra pras)
        (parRoleSubstParamsE sig rt rs bs sl b rb pras)
parRoleSubstParamsE sig rt rs bs sl (EUTuple _ _ es) (REUTuple _ _ res) pras = case parRoleArgsTarget sig rt rs bs pras of
    Is cs -> case substParamsApplyU (UVar Zero : shiftUs Zero bs) (UVar Zero) (shiftUs Zero (eraseEs es)) of
        Refl -> case substParamsApplyU (UVar Zero : shiftUs Zero cs) (UVar Zero) (shiftUs Zero (eraseEs es)) of
            Refl -> case paramsWeakenUs bs (eraseEs es) of
                Refl -> case paramsWeakenUs cs (eraseEs es) of
                    Refl ->
                        PNLam
                            ( parNomApply
                                (parNomRefl (UVar Zero))
                                (parNomShifts Zero (substParamsUs bs (eraseEs es)) (parRoleSubstParamsEs sig rt rs bs sl es res pras))
                            )
parRoleSubstParamsE sig rt rs bs sl (ECaseUTuple e _ arm) (RECaseUTuple re _ rarm) pras =
    PNApp
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        (parRoleSubstParamsE sig rt rs bs sl arm rarm pras)
parRoleSubstParamsE sig rt rs bs sl (EUSum _ _ _ e) (REUSum _ _ re) pras =
    PNUSum (parRoleSubstParamsE sig rt rs bs sl e re pras)
parRoleSubstParamsE sig rt rs bs sl (ECaseUSum e _ arms) (RECaseUSum re _ rarms) pras =
    PNCaseUSum
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        (parRoleSubstParamsEs sig rt rs bs sl arms rarms pras)
parRoleSubstParamsE sig rt rs bs sl (EApp f a) (REApp rf ra) pras =
    PNApp
        (parRoleSubstParamsE sig rt rs bs sl f rf pras)
        (parRoleSubstParamsE sig rt rs bs sl a ra pras)
parRoleSubstParamsE sig rt rs bs sl (ETLam _ _ b) (RETLam _ rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras')
parRoleSubstParamsE sig rt rs bs sl (ETApp e t) (RETApp re rt0) pras =
    PNApp
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        (unPRoleNom (parRoleSubstParams sig rt rs bs sl t RNom rt0 pras))
parRoleSubstParamsE sig rt rs bs sl (ECoLam _ _ b) (RECoLam _ _ rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras')
parRoleSubstParamsE sig rt rs bs sl (ECoLamR _ _ b) (RECoLamR _ _ rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras')
parRoleSubstParamsE sig rt rs bs sl (ECoApp f _) (RECoApp rf) pras =
    PNApp
        (parRoleSubstParamsE sig rt rs bs sl f rf pras)
        parNomReflBullet
parRoleSubstParamsE sig rt rs bs sl (ECoAppR f _) (RECoAppR rf) pras =
    PNApp
        (parRoleSubstParamsE sig rt rs bs sl f rf pras)
        parNomReflBullet
parRoleSubstParamsE sig rt rs bs sl (ECast e _) (RECast re) pras =
    parRoleSubstParamsE sig rt rs bs sl e re pras
parRoleSubstParamsE sig rt rs bs sl (ECastR e _) (RECastR re _) pras =
    parRoleSubstParamsE sig rt rs bs sl e re pras
parRoleSubstParamsE sig rt rs bs sl (ESubMult e _) (RESubMult re _) pras =
    parRoleSubstParamsE sig rt rs bs sl e re pras
parRoleSubstParamsE sig rt rs bs sl (EPack _ w e) (REPack _ rw re) pras =
    PNPack
        (unPRoleNom (parRoleSubstParams sig rt rs bs sl w RNom rw pras))
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
parRoleSubstParamsE sig rt rs bs sl (EObservedField _ cur _) (REObservedField rq _) pras = PNOpen (parRoleSubstParamsE sig rt rs bs sl cur rq pras) PNVar
parRoleSubstParamsE sig rt rs bs sl (EObservedCase _ p q _ arms) (REObservedCase _ rp rq _ ra) pras =
    let w = UOpen (eraseE q) (UVar (Succ Zero))
        x = UOpen (eraseE p) (UVar Zero)
        pq = parRoleSubstParamsE sig rt rs bs sl q rq pras
        px = PNOpen (parRoleSubstParamsE sig rt rs bs sl p rp pras) PNVar
        pw = PNOpen pq PNVar
        bs2 = substParamsU bs x : substParamsU bs w : bs
     in case parRoleArgsTarget sig rt rs bs pras of
            Is cs -> case paramsObservedArms bs w x (eraseEs arms) of
                Refl -> case paramsObservedArms cs w x (eraseEs arms) of
                    Refl ->
                        PNCase
                            (PNOpen pq PNVar)
                            (parRoleSubstParamsEs sig rt (RNom : RNom : rs) bs2 sl arms ra (PRACons (PRoleNom px) (PRACons (PRoleNom pw) pras)))
parRoleSubstParamsE sig rt rs bs sl (EPrivateField _ _ cur) (REPrivateField _ _ rp) pras = PNOpen (parRoleSubstParamsE sig rt rs bs sl cur rp pras) PNVar
parRoleSubstParamsE sig rt rs bs sl (EUnpack _ _ pkg _ body) (REUnpack _ _ rp rb) pras =
    case parRoleArgsTarget sig rt rs bs pras of
        Is cs -> case paramsOpenU bs (UOpen (eraseE pkg) (UVar (Succ Zero))) (eraseE body) of
            Refl -> case paramsOpenU cs (UOpen (eraseE pkg) (UVar (Succ Zero))) (eraseE body) of
                Refl -> case sameLenUShift Zero rs bs of
                    Refl ->
                        let w1 = substParamsU bs (UOpen (eraseE pkg) (UVar (Succ Zero)))
                            pw = PNOpen (parRoleSubstParamsE sig rt rs bs sl pkg rp pras) PNVar
                            as = UVar Zero : shiftU Zero w1 : shiftUs Zero bs
                            ps = PRACons (PRoleNom PNVar) (PRACons (PRoleNom (parNomShift Zero w1 pw)) (parRoleArgsShift sig rt Zero rs bs pras))
                         in PNApp
                                (PNLam (parRoleSubstParamsE sig rt (RNom : RNom : rs) as sl body rb ps))
                                (PNOpen (parRoleSubstParamsE sig rt rs bs sl pkg rp pras) PNVar)
parRoleSubstParamsE sig rt rs bs sl (EUnpackNested _ pkg _ arms) (REUnpackNested _ rp _ ra) pras =
    case parRoleArgsTarget sig rt rs bs pras of
        Is cs ->
            let bs1 = UVar Zero : shiftUs Zero bs
                cs1 = UVar Zero : shiftUs Zero cs
                bs2 = UVar Zero : shiftUs Zero bs1
                cs2 = UVar Zero : shiftUs Zero cs1
                es = eraseEs arms
                ps1 = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                ps2 = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero (RNom : rs) bs1 ps1)
             in case sameLenUShift Zero rs bs of
                    Refl -> case sameLenUShift Zero (RNom : rs) bs1 of
                        Refl -> case paramsWeakenUs (UVar Zero : shiftUs Zero bs2) (shiftUs (Succ Zero) es) of
                            Refl -> case paramsWeakenUs (UVar Zero : shiftUs Zero cs2) (shiftUs (Succ Zero) es) of
                                Refl -> case paramsWeakenInnerArms bs1 es of
                                    Refl -> case paramsWeakenInnerArms cs1 es of
                                        Refl ->
                                            let ps = parRoleSubstParamsEs sig rt (RNom : RNom : rs) bs2 sl arms ra ps2
                                                fields = substParamsUs bs2 es
                                             in PNOpen
                                                    (parRoleSubstParamsE sig rt rs bs sl pkg rp pras)
                                                    (PNOpen PNVar (PNCase PNVar (parNomShifts Zero (shiftUs (Succ Zero) fields) (parNomShifts (Succ Zero) fields ps))))
parRoleSubstParamsE sig rt rs bs sl (EUnpackCase _ pkg _ arms) (REUnpackCase _ rp _ ra) pras =
    case parRoleArgsTarget sig rt rs bs pras of
        Is cs -> case sameLenUShift Zero rs bs of
            Refl ->
                let ws = UVar Zero : shiftUs Zero bs
                    ws2 = UVar Zero : shiftUs Zero cs
                    ps = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                 in case paramsWeakenUs ws (eraseEs arms) of
                        Refl -> case paramsWeakenUs ws2 (eraseEs arms) of
                            Refl ->
                                PNOpen
                                    (parRoleSubstParamsE sig rt rs bs sl pkg rp pras)
                                    (PNCase PNVar (parNomShifts Zero (substParamsUs ws (eraseEs arms)) (parRoleSubstParamsEs sig rt (RNom : rs) ws sl arms ra ps)))
parRoleSubstParamsE sig rt rs bs sl (EUnpackPack _ _ w payload body) (REUnpackPack _ _ rw re rb) pras =
    case parRoleArgsTarget sig rt rs bs pras of
        Is cs -> case paramsOpenU bs (eraseTy w) (eraseE body) of
            Refl -> case paramsOpenU cs (eraseTy w) (eraseE body) of
                Refl -> case sameLenUShift Zero rs bs of
                    Refl ->
                        let w1 = substParamsU bs (eraseTy w)
                            pw = unPRoleNom (parRoleSubstParams sig rt rs bs sl w RNom rw pras)
                            as = UVar Zero : shiftU Zero w1 : shiftUs Zero bs
                            ps = PRACons (PRoleNom PNVar) (PRACons (PRoleNom (parNomShift Zero w1 pw)) (parRoleArgsShift sig rt Zero rs bs pras))
                         in PNApp
                                (PNLam (parRoleSubstParamsE sig rt (RNom : RNom : rs) as sl body rb ps))
                                (parRoleSubstParamsE sig rt rs bs sl payload re pras)
parRoleSubstParamsE sig rt rs bs sl (ECon _ _ _ ord xs kos es) (RECon _ rxs res) pras =
    PNCon (parRoleSubstParamsConArgs sig rt rs bs sl ord xs kos es rxs res pras)
parRoleSubstParamsE sig rt rs bs sl (ECaseMatch e _ m u) (RECaseMatch re _ rm ru) pras =
    PNCase
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        ( PNCons
            (parRoleSubstParamsE sig rt rs bs sl m rm pras)
            (PNCons (parRoleSubstParamsE sig rt rs bs sl u ru pras) PNNil)
        )
parRoleSubstParamsE sig rt rs bs sl (ECase _ e _ alts) (RECase _ re _ ralts) pras =
    PNCase
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        (parRoleSubstParamsEs sig rt rs bs sl alts ralts pras)
parRoleSubstParamsE sig rt rs bs sl (ECaseLit e _ _ arms def) (RECaseLit re _ ra rd) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let bs' = UVar Zero : shiftUs Zero bs
            ps' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNCaseLit
                (parRoleSubstParamsE sig rt rs bs sl e re pras)
                (parRoleSubstParamsEs sig rt (RNom : rs) bs' sl arms ra ps')
                (parRoleSubstParamsE sig rt (RNom : rs) bs' sl def rd ps')
parRoleSubstParamsE sig rt rs bs sl (ECaseR _ _ e _ _ alts) (RECaseR _ _ re _ ralts) pras =
    PNCaseR
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        (parRoleSubstParamsEs sig rt rs bs sl alts ralts pras)
parRoleSubstParamsE sig rt rs bs sl (ELet _ _ a b) (RELet _ _ ra rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNApp
                (PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras'))
                (parRoleSubstParamsE sig rt rs bs sl a ra pras)
parRoleSubstParamsE sig rt rs bs sl (EFix _ e) (REFix _ re) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNFix (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl e re pras')
parRoleSubstParamsE sig rt rs bs sl (ETy t) (RETy rt0) pras =
    unPRoleNom (parRoleSubstParams sig rt rs bs sl t RNom rt0 pras)
parRoleSubstParamsE _ _ _ _ _ (EAbsurd _ _) (REAbsurd _) _ = PNNode PNNil
parRoleSubstParamsE sig rt rs bs sl (ESizeOrdLam _ b) (RESizeOrdLam _ rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras')
parRoleSubstParamsE sig rt rs bs sl (ESizeSubLam _ _ b) (RESizeSubLam _ _ rb) pras = case sameLenUShift Zero rs bs of
    Refl ->
        let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
         in PNLam (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl b rb pras')
parRoleSubstParamsE sig rt rs bs sl (ESizeOrdApp f _) (RESizeOrdApp rf) pras =
    PNApp (parRoleSubstParamsE sig rt rs bs sl f rf pras) parNomReflBullet
parRoleSubstParamsE sig rt rs bs sl (ESizeSubApp f _) (RESizeSubApp rf) pras =
    PNApp (parRoleSubstParamsE sig rt rs bs sl f rf pras) parNomReflBullet
parRoleSubstParamsE sig rt rs bs sl (EDelay _ _ _ g) (REDelay _ _ rg) pras =
    parRoleSubstParamsE sig rt rs bs sl g rg pras
parRoleSubstParamsE sig rt rs bs sl (EForce j _ d) (REForce rj rd) pras =
    PNApp (PNApp (parRoleSubstParamsE sig rt rs bs sl d rd pras) (unPRoleNom (parRoleSubstParams sig rt rs bs sl j RNom rj pras))) parNomReflBullet
parRoleSubstParamsE sig rt rs bs sl (ECoerceSize e _) (RECoerceSize re _) pras =
    parRoleSubstParamsE sig rt rs bs sl e re pras
parRoleSubstParamsE sig rt rs bs sl (ECloseCo tgt body) (RECloseCo _ rb) pras = case sameLenUShift Zero rs bs of
    Refl -> case parRoleArgsTarget sig rt rs bs pras of
        Is cs -> case paramsEraseCloseCoU bs tgt (eraseE body) of
            Refl -> case paramsEraseCloseCoU cs tgt (eraseE body) of
                Refl ->
                    let pras' = PRACons (PRoleNom PNVar) (parRoleArgsShift sig rt Zero rs bs pras)
                     in parNomCloseCoU
                            tgt
                            (substParamsU (UVar Zero : shiftUs Zero bs) (eraseE body))
                            (parRoleSubstParamsE sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs) sl body rb pras')

-- | 'parRoleSubstParamsE' on a list of expressions.
parRoleSubstParamsEs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (es :: List Expr) ->
    RoleExprs rt rs es ->
    ParRoleArgs sig rt rs bs cs ->
    ParsNom sig (substParamsUs bs (eraseEs es)) (substParamsUs cs (eraseEs es))
parRoleSubstParamsEs _ _ _ _ _ [] REsNil _ = PNNil
parRoleSubstParamsEs sig rt rs bs sl (e : es) (REsCons re rest) pras =
    PNCons
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        (parRoleSubstParamsEs sig rt rs bs sl es rest pras)

-- | 'parRoleSubstParams' on constructor arguments in telescope order.
parRoleSubstParamsConArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs :: List U) ->
    sameLenU rs bs :~: True ->
    foreach (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    RoleTys rt rs xs RNom ->
    RoleExprs rt rs es ->
    ParRoleArgs sig rt rs bs cs ->
    ParsNom sig (substParamsUs bs (conArgsUOrd ord xs kos es)) (substParamsUs cs (conArgsUOrd ord xs kos es))
parRoleSubstParamsConArgs _ _ _ _ _ [] _ _ _ _ _ _ = PNNil
parRoleSubstParamsConArgs sig rt rs bs sl (TagTy : ord) (x : xs) kos es (RTysCons rx rxs) res pras =
    PNCons
        (unPRoleNom (parRoleSubstParams sig rt rs bs sl x RNom rx pras))
        (parRoleSubstParamsConArgs sig rt rs bs sl ord xs kos es rxs res pras)
parRoleSubstParamsConArgs _ _ _ _ _ (TagTy : _) [] _ _ _ _ _ = PNNil
parRoleSubstParamsConArgs sig rt rs bs sl (TagTyK : ord) (x : xs) kos es (RTysCons rx rxs) res pras =
    PNCons
        (unPRoleNom (parRoleSubstParams sig rt rs bs sl x RNom rx pras))
        (parRoleSubstParamsConArgs sig rt rs bs sl ord xs kos es rxs res pras)
parRoleSubstParamsConArgs _ _ _ _ _ (TagTyK : _) [] _ _ _ _ _ = PNNil
parRoleSubstParamsConArgs sig rt rs bs sl (TagTyArr : ord) (x : xs) kos es (RTysCons rx rxs) res pras =
    PNCons
        (unPRoleNom (parRoleSubstParams sig rt rs bs sl x RNom rx pras))
        (parRoleSubstParamsConArgs sig rt rs bs sl ord xs kos es rxs res pras)
parRoleSubstParamsConArgs _ _ _ _ _ (TagTyArr : _) [] _ _ _ _ _ = PNNil
parRoleSubstParamsConArgs sig rt rs bs sl (TagCo : ord) xs (_ : kos) es rxs res pras =
    PNCons
        parNomReflBullet
        (parRoleSubstParamsConArgs sig rt rs bs sl ord xs kos es rxs res pras)
parRoleSubstParamsConArgs _ _ _ _ _ (TagCo : _) _ [] _ _ _ _ = PNNil
parRoleSubstParamsConArgs sig rt rs bs sl (TagTm : ord) xs kos (e : es) rxs (REsCons re res) pras =
    PNCons
        (parRoleSubstParamsE sig rt rs bs sl e re pras)
        (parRoleSubstParamsConArgs sig rt rs bs sl ord xs kos es rxs res pras)
parRoleSubstParamsConArgs sig rt rs bs sl (TagPrim : ord) xs kos (e : es) rxs (REsCons re res) pras = case parRoleArgsTarget sig rt rs bs pras of
    Is cs -> case paramsWeakenU bs (eraseE e) of
        Refl -> case paramsWeakenU cs (eraseE e) of
            Refl ->
                PNCons
                    (PNLam (parNomShift Zero (substParamsU bs (eraseE e)) (parRoleSubstParamsE sig rt rs bs sl e re pras)))
                    (parRoleSubstParamsConArgs sig rt rs bs sl ord xs kos es rxs res pras)
parRoleSubstParamsConArgs _ _ _ _ _ (TagTm : _) _ _ [] _ _ _ = PNNil
parRoleSubstParamsConArgs _ _ _ _ _ (TagPrim : _) _ _ [] _ _ _ = PNNil

-- | Intermediate spine state for structural complete development 'devRep'.
data DevSpineRes
    = DevSpineOther U
    | DevSpineCon Nat (List Role) (List U)
    deriving (Eq, Show)

-- | Complete development for one role-tagged argument.
devRole :: Sig -> RoleTable -> Role -> U -> U
devRole sig _ RNom u = devNom sig u
devRole sig rt RRep u = devRep sig rt u
devRole _ _ RPhant _ = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []

-- | Complete development for role-tagged arguments.
devRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U
devRoleArgs _ _ _ [] = []
devRoleArgs sig rt [] (a : as) = devNom sig a : devRoleArgs sig rt [] as
devRoleArgs sig rt (r : rs) (a : as) = devRole sig rt r a : devRoleArgs sig rt rs as

-- | Finalize a developed constructor spine by its remaining unapplied roles.
devRepFinishCon :: Sig -> Nat -> List Role -> List U -> U
devRepFinishCon sig d [] revArgs = devRepNode d revArgs (nthMay sig d)
devRepFinishCon _ d (_ : _) revArgs = uConApp d (revUs revArgs)

-- | Finalize a saturated constructor spine by its declaration in @sig@.
devRepNode :: Nat -> List U -> Maybe Decl -> U
devRepNode d revArgs Nothing = uConApp d (revUs revArgs)
devRepNode d revArgs (Just (MkDecl _ _)) = uConApp d (revUs revArgs)
devRepNode d revArgs (Just (MkCoDecl _ _)) = uConApp d (revUs revArgs)
devRepNode d revArgs (Just (MkFamilyDecl _ _ _)) = uConApp d (revUs revArgs)
devRepNode d revArgs (Just (MkIdxFamilyDecl _ _ _ _)) = uConApp d (revUs revArgs)
devRepNode _ revArgs (Just (MkNewDecl _ rep)) = substParamsU revArgs (eraseTy rep)

-- | Step a developed spine through one curried type application.
devRepSpineStep :: Sig -> RoleTable -> U -> DevSpineRes -> DevSpineRes
devRepSpineStep sig rt a (DevSpineCon d (r : drs) revArgs) =
    DevSpineCon d drs (devRole sig rt r a : revArgs)
devRepSpineStep sig _ a (DevSpineCon d [] revArgs) =
    DevSpineOther (UTyApp (devRepFinishCon sig d [] revArgs) (devNom sig a))
devRepSpineStep sig _ a (DevSpineOther f') =
    DevSpineOther (UTyApp f' (devNom sig a))

-- | Structural spine development for 'ParRep'.
devRepSpine :: Sig -> RoleTable -> U -> DevSpineRes
devRepSpine _ _ (UVisibility _) = DevSpineOther (UVisibility VisibleClass)
devRepSpine _ _ (ULit l) = DevSpineOther (ULit l)
devRepSpine _ _ (UVar x) = DevSpineOther (UVar x)
devRepSpine _ rt (UNode Zero d []) = DevSpineCon d (rolesOf rt d) []
devRepSpine sig _ (UNode Zero d (a : as)) = DevSpineOther (UNode Zero d (devsNom sig (a : as)))
devRepSpine sig rt (UNode (Succ t) d as) = DevSpineOther (UNode (Succ t) d (devsRep sig rt as))
devRepSpine sig rt (UTyApp f a) = devRepSpineStep sig rt a (devRepSpine sig rt f)
devRepSpine sig rt (UBind b) = DevSpineOther (UBind (devRep sig rt b))
devRepSpine sig _ (UNom u) = DevSpineOther (UNom (devNom sig u))
devRepSpine sig _ (ULam b) = DevSpineOther (devNom sig (ULam b))
devRepSpine sig _ (UApp f a) = DevSpineOther (devNom sig (UApp f a))
devRepSpine sig _ (UPack f a) = DevSpineOther (devNom sig (UPack f a))
devRepSpine sig _ (UOpen f a) = DevSpineOther (devNom sig (UOpen f a))
devRepSpine sig _ (UCon d i as) = DevSpineOther (devNom sig (UCon d i as))
devRepSpine sig _ (UCase s alts) = DevSpineOther (devNom sig (UCase s alts))
devRepSpine sig _ (UIntAdd w a b) = DevSpineOther (devNom sig (UIntAdd w a b))
devRepSpine sig _ (UPrimOp1 w op a) = DevSpineOther (devNom sig (UPrimOp1 w op a))
devRepSpine sig _ (UPrimOp2 w op a b) = DevSpineOther (devNom sig (UPrimOp2 w op a b))
devRepSpine sig _ (UUSum tag a) = DevSpineOther (devNom sig (UUSum tag a))
devRepSpine sig _ (UCaseUSum s alts) = DevSpineOther (devNom sig (UCaseUSum s alts))
devRepSpine sig _ (UCaseLit s ks alts def) = DevSpineOther (devNom sig (UCaseLit s ks alts def))
devRepSpine sig _ (UCaseR s alts) = DevSpineOther (devNom sig (UCaseR s alts))
devRepSpine sig _ (UFam f args) = DevSpineOther (devNom sig (UFam f args))
devRepSpine sig _ (UFix b) = DevSpineOther (devNom sig (UFix b))

-- | Convert a developed spine state back into a term.
devRepFinish :: Sig -> DevSpineRes -> U
devRepFinish sig (DevSpineCon d drs revArgs) = devRepFinishCon sig d drs revArgs
devRepFinish _ (DevSpineOther u) = u

-- | Complete development for 'ParRep'.
devRep :: Sig -> RoleTable -> U -> U
devRep sig rt u = devRepFinish sig (devRepSpine sig rt u)

-- | 'devRep' on a list.
devsRep :: Sig -> RoleTable -> List U -> List U
devsRep _ _ [] = []
devsRep sig rt (a : as) = devRep sig rt a : devsRep sig rt as

-- | Fold 'devRepSpineStep' over a list of arguments.
devRepSpineFold :: Sig -> RoleTable -> List U -> DevSpineRes -> DevSpineRes
devRepSpineFold _ _ [] res = res
devRepSpineFold sig rt (a : as) res = devRepSpineFold sig rt as (devRepSpineStep sig rt a res)

-- | 'devRepSpine' over an iterated curried type application.
devRepSpineApply ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: U) (as :: List U) ->
    devRepSpine sig rt (applyTyU f as) :~: devRepSpineFold sig rt as (devRepSpine sig rt f)
devRepSpineApply _ _ _ [] = Refl
devRepSpineApply sig rt f (a : as) = devRepSpineApply sig rt (UTyApp f a) as

-- | Folding 'devRepSpineStep' over a prefix of a constructor's roles accumulates 'devRoleArgs' in reverse.
devRepSpineOfConPrefix ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (drsUsed :: List Role) (drsRest :: List Role) (as :: List U) (revAcc :: List U) ->
    sameLenU drsUsed as :~: True ->
    devRepSpineFold sig rt as (DevSpineCon d (appendRoles drsUsed drsRest) revAcc)
        :~: DevSpineCon d drsRest (revAppendUs (devRoleArgs sig rt drsUsed as) revAcc)
devRepSpineOfConPrefix _ _ _ [] _ [] _ Refl = Refl
devRepSpineOfConPrefix sig rt d (r : drsUsed) drsRest (a : as) revAcc sl =
    devRepSpineOfConPrefix sig rt d drsUsed drsRest as (devRole sig rt r a : revAcc) sl
devRepSpineOfConPrefix _ _ _ [] _ (_ : _) _ sl = case sl of {}
devRepSpineOfConPrefix _ _ _ (_ : _) _ [] _ sl = case sl of {}

-- | Classification of declaration @d@ in @sig@.
type SigAt :: Sig -> Nat -> Type
data SigAt sig d where
    SigFamily :: nthMay sig d :~: Just (MkFamilyDecl ks mode rules) -> SigAt sig d
    SigIdxFamily :: nthMay sig d :~: Just (MkIdxFamilyDecl ks res mode rules) -> SigAt sig d
    SigNone :: nthMay sig d :~: Nothing -> SigAt sig d
    SigData :: Lookup sig d (MkDecl ks cs) -> nthMay sig d :~: Just (MkDecl ks cs) -> SigAt sig d
    SigCoData :: Lookup sig d (MkCoDecl ks cs) -> nthMay sig d :~: Just (MkCoDecl ks cs) -> SigAt sig d
    SigNew :: Is rep -> Lookup sig d (MkNewDecl ks rep) -> nthMay sig d :~: Just (MkNewDecl ks rep) -> SigAt sig d

-- | Classify declaration @d@ in @sig@.
sigAt :: foreach (sig :: Sig) (d :: Nat) -> SigAt sig d
sigAt [] _ = SigNone Refl
sigAt (MkFamilyDecl _ _ _ : _) Zero = SigFamily Refl
sigAt (MkIdxFamilyDecl _ _ _ _ : _) Zero = SigIdxFamily Refl
sigAt (MkDecl _ _ : _) Zero = SigData LHere Refl
sigAt (MkCoDecl _ _ : _) Zero = SigCoData LHere Refl
sigAt (MkNewDecl _ rep : _) Zero = SigNew (Is rep) LHere Refl
sigAt (_ : sig) (Succ d) = case sigAt sig d of
    SigNone eq -> SigNone eq
    SigFamily eq -> SigFamily eq
    SigIdxFamily eq -> SigIdxFamily eq
    SigData l eq -> SigData (LThere l) eq
    SigCoData l eq -> SigCoData (LThere l) eq
    SigNew irep l eq -> SigNew irep (LThere l) eq

-- | Spine-aware triangle witness returned by 'triangleRepSpine'.
data TriSpine (sig :: Sig) (rt :: RoleTable) (b :: U) (res :: DevSpineRes) where
    TSOther :: ParRep sig rt b u -> TriSpine sig rt b (DevSpineOther u)
    TSCon ::
        Is drsUsed ->
        Is bs ->
        uConSpine b :~: IsUConSpine d bs ->
        rolesOf rt d :~: appendRoles drsUsed drsRest ->
        ParRoleArgs sig rt drsUsed bs (revUs revArgs) ->
        sameLenU drsUsed bs :~: True ->
        TriSpine sig rt b (DevSpineCon d drsRest revArgs)
    TSNew ::
        ParRep sig rt b (devRepFinishCon sig d [] revArgs) ->
        TriSpine sig rt b (DevSpineCon d [] revArgs)

-- | Finish a 'TriSpine' witness into a 'ParRep' step to 'devRepFinish'.
triSpineFinish ::
    foreach (sig :: Sig) (rt :: RoleTable) (res :: DevSpineRes) ->
    TriSpine sig rt b res ->
    ParRep sig rt b (devRepFinish sig res)
triSpineFinish _ _ (DevSpineOther _) (TSOther p) = p
triSpineFinish _ _ (DevSpineCon _ [] _) (TSNew p) = p
triSpineFinish sig _ (DevSpineCon d drsRest revArgs) (TSCon (Is drsUsed) _ eqB eqRoles pras sl) = case drsRest of
    _ : _ -> case eqRoles of
        Refl -> PRCon eqB (parRoleArgsAppend @drsRest pras)
    [] -> case appendRolesNil drsUsed of
        Refl -> case eqRoles of
            Refl -> case sigAt sig d of
                SigNone Refl -> PRCon eqB pras
                SigFamily Refl -> PRCon eqB pras
                SigIdxFamily Refl -> PRCon eqB pras
                SigData _ Refl -> PRCon eqB pras
                SigCoData _ Refl -> PRCon eqB pras
                SigNew _ ld Refl -> case revUsRevUs revArgs of
                    Refl -> PRNew eqB ld sl pras

-- | Zero-argument 'PRNew' case of 'triangleRepSpine'.
triNewNil ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (drs :: List Role) ->
    rolesOf rt d :~: drs ->
    sameLenU drs [] :~: True ->
    Lookup sig d (MkNewDecl ks rep) ->
    TriSpine sig rt (substParamsU [] (eraseTy rep)) (DevSpineCon d drs [])
triNewNil sig rt _ [] Refl Refl ld = case lookupVal sig ld of
    Is (MkNewDecl _ rep) -> case lookupNthMay ld of
        Refl -> TSNew (parRepRefl sig rt (substParamsU [] (eraseTy rep)))
triNewNil _ _ _ (_ : _) _ sl _ = case sl of {}

-- | Finish a 'ParNom' triangle step lifted to any role using precomputed 'ParRep'.
finishRoleNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) ->
    ParNom sig a a' ->
    ParRep sig rt a' (devRep sig rt a) ->
    ParRole sig rt r a' (devRole sig rt r a)
finishRoleNom sig _ RNom a pa _ = PRoleNom (triangleNom sig a pa)
finishRoleNom _ _ RRep _ _ paRep = PRoleRep paRep
finishRoleNom _ _ RPhant _ _ _ = PRolePhant (Is (UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []))

-- | Dispatch the 'PRApp' case of 'triangleRepSpine' on the developed spine of @f@.
triangleRepAppStep ::
    foreach (sig :: Sig) (rt :: RoleTable) (a :: U) (f' :: U) (res :: DevSpineRes) ->
    TriSpine sig rt f' res ->
    ParNom sig a a' ->
    ParRep sig rt a' (devRep sig rt a) ->
    TriSpine sig rt (UTyApp f' a') (devRepSpineStep sig rt a res)
triangleRepAppStep sig _ a _ (DevSpineOther _) (TSOther pfDev) pa _ =
    TSOther (PRApp pfDev (triangleNom sig a pa))
triangleRepAppStep sig _ a _ (DevSpineCon _ [] _) (TSNew pfDev) pa _ =
    TSOther (PRApp pfDev (triangleNom sig a pa))
triangleRepAppStep sig rt a _ (DevSpineCon d [] revArgs) ts@(TSCon _ _ _ _ _ _) pa _ =
    TSOther (PRApp (triSpineFinish sig rt (DevSpineCon d [] revArgs) ts) (triangleNom sig a pa))
triangleRepAppStep sig rt a f' (DevSpineCon d (r : drs) revArgs) (TSCon (Is drsU) (Is bs) eqF' eqRoles pras sl) pa paRep =
    case parNomTarget a pa of
        Is a' -> case appendRolesAssoc drsU [r] drs of
            Refl -> case revUsCons (devRole sig rt r a) revArgs of
                Refl -> case uConSpineSound f' eqF' of
                    Refl ->
                        TSCon
                            (Is (appendRoles drsU [r]))
                            (Is (appendUs bs [a']))
                            (uConSpineSnoc (uConApp d bs) a' eqF')
                            eqRoles
                            (parRoleArgsSnoc drsU bs sl pras (finishRoleNom sig rt r a pa paRep))
                            (sameLenSnoc drsU bs r a' sl)

-- | Triangle property for 'ParRep'.
triangleRep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (a :: U) ->
    ParRep sig rt a b ->
    ParRep sig rt b (devRep sig rt a)
triangleRep sig rt rsig a p = triSpineFinish sig rt (devRepSpine sig rt a) (triangleRepSpine sig rt rsig a p)

-- | Spine-aware triangle property for 'ParRep', structural on @a :: U@.
triangleRepSpine ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (a :: U) ->
    ParRep sig rt a b ->
    TriSpine sig rt b (devRepSpine sig rt a)
triangleRepSpine _ _ _ (UVisibility _) (PRVisibility _) = TSOther (PRVisibility (Is VisibleClass))
triangleRepSpine _ _ _ (ULit _) PRLit = TSOther PRLit
triangleRepSpine _ _ _ (UVar _) PRVar = TSOther PRVar
triangleRepSpine _ _ _ (UVisibility _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (ULit _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UVar _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UVisibility _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (ULit _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UVar _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UVisibility _) (PRHead eh _) = case eh of {}
triangleRepSpine _ _ _ (ULit _) (PRHead eh _) = case eh of {}
triangleRepSpine _ _ _ (UVar _) (PRHead eh _) = case eh of {}
triangleRepSpine _ _ _ (UNode Zero _ []) (PRCon Refl PRANil) = TSCon (Is []) (Is []) Refl Refl PRANil Refl
triangleRepSpine sig rt _ (UNode Zero d []) (PRNew Refl ld sl PRANil) = triNewNil sig rt d (rolesOf rt d) Refl sl ld
triangleRepSpine _ _ _ (UNode Zero _ []) (PRHead eh _) = case eh of {}
triangleRepSpine sig _ _ (UNode Zero _ (a : as)) (PRNodeZeroBad (PNCons p0 ps0)) =
    TSOther (PRNodeZeroBad (PNCons (triangleNom sig a p0) (trianglesNom sig as ps0)))
triangleRepSpine _ _ _ (UNode Zero _ (_ : _)) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UNode Zero _ (_ : _)) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UNode Zero _ (_ : _)) (PRHead eh _) = case eh of {}
triangleRepSpine sig rt rsig (UNode (Succ _) _ as) (PRNodeSucc ps) = TSOther (PRNodeSucc (trianglesRep sig rt rsig as ps))
triangleRepSpine _ _ _ (UNode (Succ _) _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UNode (Succ _) _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UNode (Succ _) _ _) (PRHead eh _) = case eh of {}
triangleRepSpine sig rt rsig (UTyApp f a) (PRApp pf pa) = case parRepTarget sig rt f pf of
    Is f' ->
        triangleRepAppStep
            sig
            rt
            a
            f'
            (devRepSpine sig rt f)
            (triangleRepSpine sig rt rsig f pf)
            pa
            (triSpineFinish sig rt (devRepSpine sig rt a) (triangleRepSpine sig rt rsig a (parNomToRep sig rt a pa)))
triangleRepSpine sig rt rsig (UTyApp f a) (PRCon eqU pras) = case uConSpineAccSplit f [a] eqU of
    UConSpineAccSplit (Is as0) eqF Refl -> case uConSpineVal f eqF of
        Is2 d _ -> case parRoleArgsSplitSnoc sig rt (rolesOf rt d) as0 a pras of
            ParRoleArgsSplitSnoc (Is r) (Is drsUsed) (Is drsRest) (Is bs0) (Is bLast) eqRoles Refl sl0 pras0 pa ->
                case uConSpineSound f eqF of
                    Refl -> case devRepSpineApply sig rt (UNode Zero d []) as0 of
                        Refl -> case eqRoles of
                            Refl -> case devRepSpineOfConPrefix sig rt d drsUsed (r : drsRest) as0 [] sl0 of
                                Refl -> case triangleRepSpine sig rt rsig f (PRCon eqF (parRoleArgsAppend @(r : drsRest) pras0)) of
                                    TSCon (Is drsU') (Is bs0') eqF' eqRoles' pras0Dev sl0' ->
                                        case uConSpineConApp d bs0 of
                                            Refl -> case eqF' of
                                                Refl -> case appendRolesAssoc drsU' [r] drsRest of
                                                    Refl -> case revUsCons (devRole sig rt r a) (revUs (devRoleArgs sig rt drsUsed as0)) of
                                                        Refl ->
                                                            let paRole :: ParRole sig rt r bLast (devRole sig rt r a)
                                                                paRole = case pa of
                                                                    PRoleNom p -> PRoleNom (triangleNom sig a p)
                                                                    PRoleRep p -> PRoleRep (triSpineFinish sig rt (devRepSpine sig rt a) (triangleRepSpine sig rt rsig a p))
                                                                    PRolePhant _ -> PRolePhant (Is (UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []))
                                                             in TSCon
                                                                    (Is (appendRoles drsU' [r]))
                                                                    (Is (appendUs bs0 [bLast]))
                                                                    (uConSpineConApp d (appendUs bs0 [bLast]))
                                                                    eqRoles'
                                                                    (parRoleArgsSnoc drsU' bs0 sl0' pras0Dev paRole)
                                                                    (sameLenSnoc drsU' bs0 r bLast sl0')
triangleRepSpine sig rt rsig (UTyApp f a) (PRNew eqU ld sl pras) = case uConSpineAccSplit f [a] eqU of
    UConSpineAccSplit (Is as0) eqF Refl -> case uConSpineVal f eqF of
        Is2 d _ -> case parRoleArgsSplitSnoc sig rt (rolesOf rt d) as0 a pras of
            ParRoleArgsSplitSnoc (Is r) (Is drsUsed) (Is drsRest) (Is bs0) (Is bLast) eqRoles Refl sl0 pras0 pa ->
                case eqRoles of
                    Refl -> case appendRolesAssoc drsUsed [r] drsRest of
                        Refl -> case sameLenAppendTail (appendRoles drsUsed [r]) drsRest (appendUs as0 [a]) (sameLenSnoc drsUsed as0 r a sl0) sl of
                            Refl -> case uConSpineSound f eqF of
                                Refl -> case devRepSpineApply sig rt (UNode Zero d []) as0 of
                                    Refl -> case devRepSpineOfConPrefix sig rt d drsUsed [r] as0 [] sl0 of
                                        Refl -> case triangleRepSpine sig rt rsig f (PRCon eqF (parRoleArgsAppend @[r] pras0)) of
                                            TSCon (Is drsU') (Is bs0') eqF' eqRoles' pras0Dev sl0' ->
                                                case uConSpineConApp d bs0 of
                                                    Refl -> case eqF' of
                                                        Refl -> case appendRolesNil (appendRoles drsU' [r]) of
                                                            Refl -> case appendRolesAssoc drsU' [r] [] of
                                                                Refl -> case eqRoles' of
                                                                    Refl ->
                                                                        let revArgs1 = devRole sig rt r a : revUs (devRoleArgs sig rt drsUsed as0)
                                                                            bsFull = appendUs bs0 [bLast]
                                                                            slFull = sameLenSnoc drsU' bs0 r bLast sl0'
                                                                            slRev = sameLenURev (appendRoles drsU' [r]) bsFull slFull
                                                                            paRole :: ParRole sig rt r bLast (devRole sig rt r a)
                                                                            paRole = case pa of
                                                                                PRoleNom p -> PRoleNom (triangleNom sig a p)
                                                                                PRoleRep p -> PRoleRep (triSpineFinish sig rt (devRepSpine sig rt a) (triangleRepSpine sig rt rsig a p))
                                                                                PRolePhant _ -> PRolePhant (Is (UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []))
                                                                         in case revUsCons (devRole sig rt r a) (revUs (devRoleArgs sig rt drsUsed as0)) of
                                                                                Refl ->
                                                                                    let prasFull = parRoleArgsSnoc drsU' bs0 sl0' pras0Dev paRole
                                                                                     in case revUsRevUs revArgs1 of
                                                                                            Refl -> case lookupVal sig ld of
                                                                                                Is (MkNewDecl _ rep) -> case lookupNthMay ld of
                                                                                                    Refl -> case rolesNewAt rsig ld of
                                                                                                        RolesNewAt lrs _ rrep -> case rolesOfLookup rt lrs of
                                                                                                            Refl ->
                                                                                                                TSNew
                                                                                                                    ( unPRoleRep
                                                                                                                        ( parRoleSubstParams
                                                                                                                            sig
                                                                                                                            rt
                                                                                                                            (revRoles (appendRoles drsU' [r]))
                                                                                                                            (revUs bsFull)
                                                                                                                            slRev
                                                                                                                            rep
                                                                                                                            RRep
                                                                                                                            rrep
                                                                                                                            (parRoleArgsRev (appendRoles drsU' [r]) slFull prasFull)
                                                                                                                        )
                                                                                                                    )
triangleRepSpine _ _ _ (UTyApp _ _) (PRHead eh _) = case eh of {}
triangleRepSpine sig rt rsig (UBind b) (PRBind p) =
    TSOther (PRBind (triSpineFinish sig rt (devRepSpine sig rt b) (triangleRepSpine sig rt rsig b p)))
triangleRepSpine _ _ _ (UBind _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UBind _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UBind _) (PRHead eh _) = case eh of {}
triangleRepSpine sig _ _ (UNom u) (PRNom p) = TSOther (PRNom (triangleNom sig u p))
triangleRepSpine _ _ _ (UNom _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UNom _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UNom _) (PRHead eh _) = case eh of {}
triangleRepSpine sig rt _ (ULam b) (PRHead EHLam p) = case parNomTarget (ULam b) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (ULam b) p))
triangleRepSpine _ _ _ (ULam _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (ULam _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UApp f a) (PRHead EHApp p) = case parNomTarget (UApp f a) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UApp f a) p))
triangleRepSpine _ _ _ (UApp _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UApp _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UPack f a) (PRHead EHPack p) = case parNomTarget (UPack f a) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UPack f a) p))
triangleRepSpine _ _ _ (UPack _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UPack _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UOpen f a) (PRHead EHOpen p) = case parNomTarget (UOpen f a) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UOpen f a) p))
triangleRepSpine _ _ _ (UOpen _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UOpen _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UCon d i as) (PRHead EHCon p) = case parNomTarget (UCon d i as) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UCon d i as) p))
triangleRepSpine _ _ _ (UCon _ _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UCon _ _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UCase s alts) (PRHead EHCase p) = case parNomTarget (UCase s alts) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UCase s alts) p))
triangleRepSpine _ _ _ (UCase _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UCase _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UIntAdd w a b) (PRHead EHIntAdd p) = case parNomTarget (UIntAdd w a b) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UIntAdd w a b) p))
triangleRepSpine sig rt _ (UPrimOp1 w op a) (PRHead EHPrimOp1 p) = case parNomTarget (UPrimOp1 w op a) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UPrimOp1 w op a) p))
triangleRepSpine sig rt _ (UPrimOp2 w op a b) (PRHead EHPrimOp2 p) = case parNomTarget (UPrimOp2 w op a b) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UPrimOp2 w op a b) p))
triangleRepSpine sig rt _ (UUSum tag a) (PRHead EHUSum p) = case parNomTarget (UUSum tag a) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UUSum tag a) p))
triangleRepSpine sig rt _ (UCaseUSum s alts) (PRHead EHCaseUSum p) = case parNomTarget (UCaseUSum s alts) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UCaseUSum s alts) p))
triangleRepSpine sig rt _ (UCaseLit s ks alts def) (PRHead EHCaseLit p) = case parNomTarget (UCaseLit s ks alts def) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UCaseLit s ks alts def) p))
triangleRepSpine sig rt _ (UCaseR s alts) (PRHead EHCaseR p) = case parNomTarget (UCaseR s alts) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UCaseR s alts) p))
triangleRepSpine _ _ _ (UIntAdd _ _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UPrimOp1 _ _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UPrimOp2 _ _ _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UUSum _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UCaseUSum _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UCaseLit _ _ _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UCaseR _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UIntAdd _ _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UPrimOp1 _ _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UPrimOp2 _ _ _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UUSum _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UCaseUSum _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UCaseLit _ _ _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine _ _ _ (UCaseR _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UFam f args) (PRHead EHFamily p) = case parNomTarget (UFam f args) p of
    Is b -> TSOther (parNomToRep sig rt b (triangleNom sig (UFam f args) p))
triangleRepSpine _ _ _ (UFam _ _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UFam _ _) (PRNew eq _ _ _) = case eq of {}
triangleRepSpine sig rt _ (UFix b) (PRHead EHFix p) = case parNomTarget (UFix b) p of
    Is b' -> TSOther (parNomToRep sig rt b' (triangleNom sig (UFix b) p))
triangleRepSpine _ _ _ (UFix _) (PRCon eq _) = case eq of {}
triangleRepSpine _ _ _ (UFix _) (PRNew eq _ _ _) = case eq of {}

-- | 'triangleRep' on a list.
trianglesRep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (as :: List U) ->
    ParsRep sig rt as bs ->
    ParsRep sig rt bs (devsRep sig rt as)
trianglesRep _ _ _ [] PRNil = PRNil
trianglesRep sig rt rsig (a : as) (PRCons p ps) =
    PRCons (triSpineFinish sig rt (devRepSpine sig rt a) (triangleRepSpine sig rt rsig a p)) (trianglesRep sig rt rsig as ps)

-- | Many representational parallel steps.
type ParRepStar sig rt = Star (ParRep sig rt)

-- | Many representational steps on each term of a list.
type StarArgsRep sig rt = All2 (ParRepStar sig rt)

-- | Many role-indexed steps on one argument.
type StarRole :: Sig -> RoleTable -> Role -> U -> U -> Type
data StarRole sig rt r a b where
    SRNom :: ParNomStar sig a b -> StarRole sig rt RNom a b
    SRRep :: ParRepStar sig rt a b -> StarRole sig rt RRep a b
    SRPhant :: Is b -> StarRole sig rt RPhant a b

-- | Many role-indexed steps on a prefix of arguments of a type constructor.
type StarRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U -> Type
data StarRoleArgs sig rt rs as bs where
    SRANil :: StarRoleArgs sig rt rs [] []
    SRACons :: StarRole sig rt r a b -> StarRoleArgs sig rt rs as bs -> StarRoleArgs sig rt (r : rs) (a : as) (b : bs)

-- | 'StarRoleArgs' implies 'prefixLenU' on its source arguments.
starRoleArgsPrefixLen :: StarRoleArgs sig rt rs as bs -> prefixLenU rs as :~: True
starRoleArgsPrefixLen SRANil = Refl
starRoleArgsPrefixLen (SRACons _ rest) = starRoleArgsPrefixLen rest

-- | Two terms with a common reduct under 'ParRep'.
type JoinRep sig rt = Rew.Join (ParRep sig rt)

-- | Two lists with a common reduct under 'ParRep', term by term.
type JoinArgsRep sig rt = All2 (JoinRep sig rt)

-- | Role-indexed joinability.
type JoinRole :: Sig -> RoleTable -> Role -> U -> U -> Type
data JoinRole sig rt r a b where
    JRNom :: JoinNom sig a b -> JoinRole sig rt RNom a b
    JRRep :: JoinRep sig rt a b -> JoinRole sig rt RRep a b
    JRPhant :: JoinRole sig rt RPhant a b

-- | Role-indexed joinability on a prefix of arguments of a type constructor.
type JoinRoleArgs :: Sig -> RoleTable -> List Role -> List U -> List U -> Type
data JoinRoleArgs sig rt rs as bs where
    JRANil :: JoinRoleArgs sig rt rs [] []
    JRACons :: JoinRole sig rt r a b -> JoinRoleArgs sig rt rs as bs -> JoinRoleArgs sig rt (r : rs) (a : as) (b : bs)

-- | Reverse-append two 'JoinRoleArgs' lists when the first is saturated.
joinRoleArgsRevAppend ::
    foreach (rs1 :: List Role) ->
    sameLenU rs1 as1 :~: True ->
    JoinRoleArgs sig rt rs1 as1 bs1 ->
    JoinRoleArgs sig rt rs2 as2 bs2 ->
    JoinRoleArgs sig rt (revAppendRoles rs1 rs2) (revAppendUs as1 as2) (revAppendUs bs1 bs2)
joinRoleArgsRevAppend [] Refl JRANil acc = acc
joinRoleArgsRevAppend (_ : _) eq JRANil _ = case eq of {}
joinRoleArgsRevAppend (_ : rs1) eq (JRACons j rest) acc = joinRoleArgsRevAppend rs1 eq rest (JRACons j acc)

-- | Reverse a saturated 'JoinRoleArgs' list.
joinRoleArgsRev ::
    foreach (rs :: List Role) ->
    sameLenU rs as :~: True ->
    JoinRoleArgs sig rt rs as bs ->
    JoinRoleArgs sig rt (revRoles rs) (revUs as) (revUs bs)
joinRoleArgsRev rs eq ja = joinRoleArgsRevAppend rs eq ja (JRANil @_ @_ @[])

-- | Target of many representational steps.
starRepTarget :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRepStar sig rt a b -> Is b
starRepTarget _ _ a StarRefl = Is a
starRepTarget sig rt a (StarStep p rest) = case parRepTarget sig rt a p of
    Is b -> starRepTarget sig rt b rest

-- | Target recovery in 'Inspect' form for 'triangleToConfluentR'.
parRepTargetInspect :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRep sig rt a b -> Inspect b
parRepTargetInspect sig rt a p = case parRepTarget sig rt a p of
    Is b -> Reveal b Refl

-- | Confluence of 'ParRep'.
confluenceRep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (a :: U) ->
    ParRepStar sig rt a b ->
    ParRepStar sig rt a c ->
    JoinRep sig rt b c
confluenceRep sig rt rsig = triangleToConfluentR @(devRep sig rt) (parRepTargetInspect sig rt) (triangleRep sig rt rsig)

-- | Reflexivity of 'JoinRep'.
joinRepRefl :: JoinRep sig rt a a
joinRepRefl = Rew.joinRefl

-- | Symmetry of 'JoinRep'.
joinRepSym :: JoinRep sig rt a b -> JoinRep sig rt b a
joinRepSym = Rew.joinSym

-- | Transitivity of 'JoinRep'.
joinRepTrans ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (b :: U) ->
    JoinRep sig rt a b ->
    JoinRep sig rt b c ->
    JoinRep sig rt a c
joinRepTrans sig rt rsig = joinTransR (confluenceRep sig rt rsig)

-- | One 'ParRep' step gives 'JoinRep'.
joinRepStep :: ParRep sig rt a b -> JoinRep sig rt a b
joinRepStep p = Rew.MkJoin (starSingle p) StarRefl

-- | Lift 'ParNomStar' to 'ParRepStar'.
starNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParNomStar sig a b -> ParRepStar sig rt a b
starNomToRep sig rt = Rew.starMapR parNomTargetInspect (\u p -> parNomToRep sig rt u p)

-- | Lift 'JoinNom' to 'JoinRep'.
joinNomToRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) (b :: U) -> JoinNom sig a b -> JoinRep sig rt a b
joinNomToRep sig rt = Rew.joinMapR parNomTargetInspect (\u p -> parNomToRep sig rt u p)

-- | Many representational steps on a list.
type ParsRepStar sig rt = Star (ParsRep sig rt)

-- | Steps of the head of a list under 'ParRep'.
parsRepStarHead :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> ParRepStar sig rt a b -> ParsRepStar sig rt (a : as) (b : as)
parsRepStarHead _ _ _ StarRefl = StarRefl
parsRepStarHead sig rt as (StarStep p rest) = StarStep (PRCons p (parsRepRefl sig rt as)) (parsRepStarHead sig rt as rest)

-- | Steps of the tail of a list under 'ParRep'.
parsRepStarTail :: foreach (sig :: Sig) (rt :: RoleTable) (b :: U) -> ParsRepStar sig rt as bs -> ParsRepStar sig rt (b : as) (b : bs)
parsRepStarTail _ _ _ StarRefl = StarRefl
parsRepStarTail sig rt b (StarStep ps rest) = StarStep (PRCons (parRepRefl sig rt b) ps) (parsRepStarTail sig rt b rest)

-- | Combine element-wise representational reductions into a list reduction.
starArgsRepToPars :: foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) -> StarArgsRep sig rt as bs -> ParsRepStar sig rt as bs
starArgsRepToPars _ _ [] ANil2 = StarRefl
starArgsRepToPars sig rt (a : as) (ACons2 s ss) = case starRepTarget sig rt a s of
    Is b -> starTrans (parsRepStarHead sig rt as s) (parsRepStarTail sig rt b (starArgsRepToPars sig rt as ss))

-- | Split 'JoinArgsRep' into two 'StarArgsRep'.
data SplitJoinRep (sig :: Sig) (rt :: RoleTable) (as :: List U) (bs :: List U) where
    SplitJoinRep :: StarArgsRep sig rt as us -> StarArgsRep sig rt bs us -> SplitJoinRep sig rt as bs

-- | See 'SplitJoinRep'.
splitJoinRep :: foreach (as :: List U) (bs :: List U) -> JoinArgsRep sig rt as bs -> SplitJoinRep sig rt as bs
splitJoinRep [] [] ANil2 = SplitJoinRep ANil2 ANil2
splitJoinRep (_ : as) (_ : bs) (ACons2 (Rew.MkJoin x y) ja) = case splitJoinRep as bs ja of
    SplitJoinRep sa sb -> SplitJoinRep (ACons2 x sa) (ACons2 y sb)
splitJoinRep [] (_ : _) ja = case ja of {}
splitJoinRep (_ : _) [] ja = case ja of {}

-- | Lift a list reduction to a non-zero-tag former under 'ParRep'.
parsRepStarNodeSucc ::
    forall sig rt t d as bs.
    ParsRepStar sig rt as bs ->
    ParRepStar sig rt (UNode (Succ t) d as) (UNode (Succ t) d bs)
parsRepStarNodeSucc StarRefl = StarRefl
parsRepStarNodeSucc (StarStep ps rest) = StarStep (PRNodeSucc ps) (parsRepStarNodeSucc rest)

-- | Joinable arguments give a joinable non-zero-tag former under 'ParRep'.
joinRepNodeSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (t :: Nat) (d :: Nat) (as :: List U) (bs :: List U) ->
    JoinArgsRep sig rt as bs ->
    JoinRep sig rt (UNode (Succ t) d as) (UNode (Succ t) d bs)
joinRepNodeSucc sig rt _ _ as bs ja = case splitJoinRep as bs ja of
    SplitJoinRep sa sb ->
        Rew.MkJoin
            (parsRepStarNodeSucc (starArgsRepToPars sig rt as sa))
            (parsRepStarNodeSucc (starArgsRepToPars sig rt bs sb))

-- | Many role-indexed steps on a list.
type ParRoleArgsStar sig rt rs = Star (ParRoleArgs sig rt rs)

-- | Target of 'StarRole'.
starRoleTarget :: foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) -> StarRole sig rt r a b -> Is b
starRoleTarget _ _ RNom a (SRNom s) = starNomTarget a s
starRoleTarget sig rt RRep a (SRRep s) = starRepTarget sig rt a s
starRoleTarget _ _ RPhant _ (SRPhant ib) = ib

-- | Steps of the head of 'ParRoleArgs'.
parRoleArgsStarHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (rs :: List Role) (as :: List U) ->
    prefixLenU rs as :~: True ->
    StarRole sig rt r a b ->
    ParRoleArgsStar sig rt (r : rs) (a : as) (b : as)
parRoleArgsStarHead _ _ RNom _ _ _ (SRNom StarRefl) = StarRefl
parRoleArgsStarHead sig rt RNom rs as eq (SRNom (StarStep p rest)) =
    StarStep (PRACons (PRoleNom p) (parRoleArgsRefl sig rt rs as eq)) (parRoleArgsStarHead sig rt RNom rs as eq (SRNom rest))
parRoleArgsStarHead _ _ RRep _ _ _ (SRRep StarRefl) = StarRefl
parRoleArgsStarHead sig rt RRep rs as eq (SRRep (StarStep p rest)) =
    StarStep (PRACons (PRoleRep p) (parRoleArgsRefl sig rt rs as eq)) (parRoleArgsStarHead sig rt RRep rs as eq (SRRep rest))
parRoleArgsStarHead sig rt RPhant rs as eq (SRPhant ib) =
    starSingle (PRACons (PRolePhant ib) (parRoleArgsRefl sig rt rs as eq))

-- | Steps of the tail of 'ParRoleArgs'.
parRoleArgsStarTail ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (b :: U) ->
    ParRoleArgsStar sig rt rs as bs ->
    ParRoleArgsStar sig rt (r : rs) (b : as) (b : bs)
parRoleArgsStarTail _ _ _ _ StarRefl = StarRefl
parRoleArgsStarTail sig rt r b (StarStep ps rest) =
    StarStep (PRACons (parRoleRefl sig rt r b) ps) (parRoleArgsStarTail sig rt r b rest)

-- | Combine element-wise role-indexed reductions into a list reduction.
starRoleArgsToPars ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) ->
    StarRoleArgs sig rt rs as bs ->
    ParRoleArgsStar sig rt rs as bs
starRoleArgsToPars _ _ _ [] SRANil = StarRefl
starRoleArgsToPars sig rt (r : rs) (a : as) (SRACons s ss) = case starRoleTarget sig rt r a s of
    Is b -> starTrans (parRoleArgsStarHead sig rt r rs as (starRoleArgsPrefixLen ss) s) (parRoleArgsStarTail sig rt r b (starRoleArgsToPars sig rt rs as ss))
starRoleArgsToPars _ _ [] (_ : _) s = case s of {}

-- | Split 'JoinRole' into two 'StarRole'.
data SplitJoinRole (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) (b :: U) where
    SplitJoinRole :: StarRole sig rt r a u -> StarRole sig rt r b u -> SplitJoinRole sig rt r a b

-- | See 'SplitJoinRole'.
splitJoinRole :: JoinRole sig rt r a b -> SplitJoinRole sig rt r a b
splitJoinRole (JRNom (Rew.MkJoin x y)) = SplitJoinRole (SRNom x) (SRNom y)
splitJoinRole (JRRep (Rew.MkJoin x y)) = SplitJoinRole (SRRep x) (SRRep y)
splitJoinRole JRPhant = SplitJoinRole (SRPhant (Is uPhant)) (SRPhant (Is uPhant))

-- | Split 'JoinRoleArgs' into two 'StarRoleArgs'.
data SplitJoinRoleArgs (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) (bs :: List U) where
    SplitJoinRoleArgs :: StarRoleArgs sig rt rs as us -> StarRoleArgs sig rt rs bs us -> SplitJoinRoleArgs sig rt rs as bs

-- | See 'SplitJoinRoleArgs'.
splitJoinRoleArgs :: foreach (as :: List U) (bs :: List U) -> JoinRoleArgs sig rt rs as bs -> SplitJoinRoleArgs sig rt rs as bs
splitJoinRoleArgs [] [] JRANil = SplitJoinRoleArgs SRANil SRANil
splitJoinRoleArgs (_ : as) (_ : bs) (JRACons j rest) = case splitJoinRole j of
    SplitJoinRole sa sb -> case splitJoinRoleArgs as bs rest of
        SplitJoinRoleArgs sas sbs -> SplitJoinRoleArgs (SRACons sa sas) (SRACons sb sbs)
splitJoinRoleArgs [] (_ : _) ja = case ja of {}
splitJoinRoleArgs (_ : _) [] ja = case ja of {}

-- | Lift a role-indexed list reduction to a curried type-constructor application under 'ParRep'.
parsRepStarCon ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) ->
    ParRoleArgsStar sig rt (rolesOf rt d) as bs ->
    ParRepStar sig rt (uConApp d as) (uConApp d bs)
parsRepStarCon _ _ _ _ StarRefl = StarRefl
parsRepStarCon sig rt d as (StarStep ps rest) = case parRoleArgsTarget sig rt (rolesOf rt d) as ps of
    Is bs -> StarStep (PRCon (uConSpineConApp d as) ps) (parsRepStarCon sig rt d bs rest)

-- | Joinable role-indexed arguments give a joinable curried type-constructor application under 'ParRep'.
joinRepCon ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (bs :: List U) ->
    JoinRoleArgs sig rt (rolesOf rt d) as bs ->
    JoinRep sig rt (uConApp d as) (uConApp d bs)
joinRepCon sig rt d as bs ja = case splitJoinRoleArgs as bs ja of
    SplitJoinRoleArgs sa sb ->
        Rew.MkJoin
            (parsRepStarCon sig rt d as (starRoleArgsToPars sig rt (rolesOf rt d) as sa))
            (parsRepStarCon sig rt d bs (starRoleArgsToPars sig rt (rolesOf rt d) bs sb))

-- | Representational steps of the function of a curried type application.
tyAppRepLeft :: foreach (a :: U) -> ParRepStar sig rt f g -> ParRepStar sig rt (UTyApp f a) (UTyApp g a)
tyAppRepLeft _ StarRefl = StarRefl
tyAppRepLeft a (StarStep p rest) = StarStep (PRApp p (parNomRefl a)) (tyAppRepLeft a rest)

-- | Nominal steps of the argument of a curried type application under 'ParRep'.
tyAppRepRight :: foreach (sig :: Sig) (rt :: RoleTable) (f :: U) -> ParNomStar sig a b -> ParRepStar sig rt (UTyApp f a) (UTyApp f b)
tyAppRepRight _ _ _ StarRefl = StarRefl
tyAppRepRight sig rt f (StarStep p rest) = StarStep (PRApp (parRepRefl sig rt f) p) (tyAppRepRight sig rt f rest)

-- | Representational head and nominal argument give a representationally joinable curried type application.
joinRepTyApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (f1 :: U) (f2 :: U) (a1 :: U) (a2 :: U) ->
    JoinRep sig rt f1 f2 ->
    JoinNom sig a1 a2 ->
    JoinRep sig rt (UTyApp f1 a1) (UTyApp f2 a2)
joinRepTyApp sig rt f1 f2 a1 a2 (Rew.MkJoin sf1 sf2) (Rew.MkJoin sa1 sa2) = case starRepTarget sig rt f1 sf1 of
    Is fm ->
        Rew.MkJoin
            (starTrans (tyAppRepLeft a1 sf1) (tyAppRepRight sig rt fm sa1))
            (starTrans (tyAppRepLeft a2 sf2) (tyAppRepRight sig rt fm sa2))

-- | Joinable bodies give a joinable binder under 'ParRep'.
joinRepBind :: JoinRep sig rt a b -> JoinRep sig rt (UBind a) (UBind b)
joinRepBind = Rew.joinImage @UBind PRBind

-- | Nominally joinable payloads give a joinable 'UNom' under 'ParRep'.
joinRepNom :: JoinNom sig a b -> JoinRep sig rt (UNom a) (UNom b)
joinRepNom = Rew.joinImage @UNom PRNom

-- | Many representational steps under a shift.
starRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (a :: U) -> ParRepStar sig rt a b -> ParRepStar sig rt (shiftU c a) (shiftU c b)
starRepShift _ _ _ _ StarRefl = StarRefl
starRepShift sig rt c a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> StarStep (parRepShift sig rt c a p) (starRepShift sig rt c a1 rest)

-- | Shifting preserves 'JoinRep'.
joinRepShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (a :: U) (b :: U) -> JoinRep sig rt a b -> JoinRep sig rt (shiftU c a) (shiftU c b)
joinRepShift sig rt c a b (Rew.MkJoin x y) = Rew.MkJoin (starRepShift sig rt c a x) (starRepShift sig rt c b y)

-- | Shifting preserves 'JoinRole'.
joinRoleShift :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (r :: Role) (a :: U) (b :: U) -> JoinRole sig rt r a b -> JoinRole sig rt r (shiftU c a) (shiftU c b)
joinRoleShift _ _ c RNom a b (JRNom j) = JRNom (joinNomShift c a b j)
joinRoleShift sig rt c RRep a b (JRRep j) = JRRep (joinRepShift sig rt c a b j)
joinRoleShift _ _ _ RPhant _ _ JRPhant = JRPhant

-- | Shifting preserves 'JoinRoleArgs'.
joinRoleArgsShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (rs :: List Role) (as :: List U) (bs :: List U) ->
    JoinRoleArgs sig rt rs as bs ->
    JoinRoleArgs sig rt rs (shiftUs c as) (shiftUs c bs)
joinRoleArgsShift _ _ _ _ [] [] JRANil = JRANil
joinRoleArgsShift sig rt c (r : rs) (a : as) (b : bs) (JRACons j rest) =
    JRACons (joinRoleShift sig rt c r a b j) (joinRoleArgsShift sig rt c rs as bs rest)
joinRoleArgsShift _ _ _ _ [] (_ : _) ja = case ja of {}
joinRoleArgsShift _ _ _ _ (_ : _) [] ja = case ja of {}
joinRoleArgsShift _ _ _ [] (_ : _) (_ : _) ja = case ja of {}

-- | Many representational steps under a substitution.
starRepSubst :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) -> ParRepStar sig rt a b -> ParRepStar sig rt (substU c s a) (substU c s b)
starRepSubst _ _ _ _ _ StarRefl = StarRefl
starRepSubst sig rt c s a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> StarStep (parRepSubst sig rt c s (parNomRefl s) a p) (starRepSubst sig rt c s a1 rest)

-- | Substitution preserves 'JoinRep'.
joinRepSubst :: foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) (b :: U) -> JoinRep sig rt a b -> JoinRep sig rt (substU c s a) (substU c s b)
joinRepSubst sig rt c s a b (Rew.MkJoin x y) = Rew.MkJoin (starRepSubst sig rt c s a x) (starRepSubst sig rt c s b y)

-- | Reflexivity of 'JoinRole'.
joinRoleRefl :: foreach (r :: Role) -> JoinRole sig rt r a a
joinRoleRefl RNom = JRNom joinNomRefl
joinRoleRefl RRep = JRRep joinRepRefl
joinRoleRefl RPhant = JRPhant

-- | Weaken 'JoinRole' along 'RoleGe'.
joinRoleGe ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (req :: Role) (a :: U) (b :: U) ->
    RoleGe r req ->
    JoinRole sig rt r a b ->
    JoinRole sig rt req a b
joinRoleGe _ _ _ RPhant _ _ _ _ = JRPhant
joinRoleGe _ _ RRep RRep _ _ RGRep jr = jr
joinRoleGe _ _ RNom RNom _ _ RGNom jr = jr
joinRoleGe sig rt RNom RRep a b RGNom (JRNom j) = JRRep (joinNomToRep sig rt a b j)

-- | No representational steps of each term.
starArgsRepRefl :: foreach (as :: List U) -> StarArgsRep sig rt as as
starArgsRepRefl = all2Refl (\_ -> StarRefl)

-- | One representational step of each term, then more steps.
starArgsRepCons :: ParsRep sig rt as bs -> StarArgsRep sig rt bs cs -> StarArgsRep sig rt as cs
starArgsRepCons PRNil ANil2 = ANil2
starArgsRepCons (PRCons p ps) (ACons2 s ss) = ACons2 (StarStep p s) (starArgsRepCons ps ss)

-- | Meet two 'StarArgsRep'.
meetArgsRep :: StarArgsRep sig rt as us -> StarArgsRep sig rt bs us -> JoinArgsRep sig rt as bs
meetArgsRep ANil2 ANil2 = ANil2
meetArgsRep (ACons2 x sa) (ACons2 y sb) = ACons2 (Rew.MkJoin x y) (meetArgsRep sa sb)

-- | Reflexivity of 'StarRole'.
starRoleRefl :: foreach (r :: Role) (a :: U) -> StarRole sig rt r a a
starRoleRefl RNom _ = SRNom StarRefl
starRoleRefl RRep _ = SRRep StarRefl
starRoleRefl RPhant a = SRPhant (Is a)

-- | Reflexivity of 'StarRoleArgs' for any argument prefix of a role list.
starRoleArgsRefl ::
    foreach (rs :: List Role) (as :: List U) ->
    prefixLenU rs as :~: True ->
    StarRoleArgs sig rt rs as as
starRoleArgsRefl _ [] Refl = SRANil
starRoleArgsRefl (r : rs) (a : as) eq = SRACons (starRoleRefl r a) (starRoleArgsRefl rs as eq)
starRoleArgsRefl [] (_ : _) eq = case eq of {}

-- | Prepend one 'ParRole' step to 'StarRole'.
starRoleCons :: ParRole sig rt r a b -> StarRole sig rt r b c -> StarRole sig rt r a c
starRoleCons (PRoleNom p) (SRNom s) = SRNom (StarStep p s)
starRoleCons (PRoleRep p) (SRRep s) = SRRep (StarStep p s)
starRoleCons (PRolePhant _) (SRPhant c) = SRPhant c

-- | Prepend one 'ParRoleArgs' step to 'StarRoleArgs'.
starRoleArgsCons :: ParRoleArgs sig rt rs as bs -> StarRoleArgs sig rt rs bs cs -> StarRoleArgs sig rt rs as cs
starRoleArgsCons PRANil SRANil = SRANil
starRoleArgsCons (PRACons p ps) (SRACons s ss) = SRACons (starRoleCons p s) (starRoleArgsCons ps ss)

-- | Meet two 'StarRole'.
meetRole :: StarRole sig rt r a u -> StarRole sig rt r b u -> JoinRole sig rt r a b
meetRole (SRNom x) (SRNom y) = JRNom (Rew.MkJoin x y)
meetRole (SRRep x) (SRRep y) = JRRep (Rew.MkJoin x y)
meetRole (SRPhant _) (SRPhant _) = JRPhant

-- | Meet two 'StarRoleArgs'.
meetRoleArgs :: StarRoleArgs sig rt rs as us -> StarRoleArgs sig rt rs bs us -> JoinRoleArgs sig rt rs as bs
meetRoleArgs SRANil SRANil = JRANil
meetRoleArgs (SRACons x sa) (SRACons y sb) = JRACons (meetRole x y) (meetRoleArgs sa sb)

-- | Steps from a non-zero-tag former keep its head under 'ParRep'.
data FromNodeRepSucc (sig :: Sig) (rt :: RoleTable) (t :: Nat) (d :: Nat) (as :: List U) (u :: U) where
    FromNodeRepSucc :: StarArgsRep sig rt as bs -> FromNodeRepSucc sig rt t d as (UNode (Succ t) d bs)

-- | See 'FromNodeRepSucc'.
fromNodeRepSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) ->
    ParRepStar sig rt (UNode (Succ t) d as) u ->
    FromNodeRepSucc sig rt t d as u
fromNodeRepSucc _ _ as StarRefl = FromNodeRepSucc (starArgsRepRefl as)
fromNodeRepSucc sig rt as (StarStep (PRNodeSucc ps) rest) = case parsRepTarget sig rt as ps of
    Is bs -> case fromNodeRepSucc sig rt bs rest of
        FromNodeRepSucc ss -> FromNodeRepSucc (starArgsRepCons ps ss)
fromNodeRepSucc _ _ _ (StarStep (PRCon eq _) _) = case eq of {}
fromNodeRepSucc _ _ _ (StarStep (PRNew eq _ _ _) _) = case eq of {}
fromNodeRepSucc _ _ _ (StarStep (PRHead eh _) _) = case eh of {}

-- | Result of 'nodeJoinRepSucc'.
data NodeJoinRepSucc (sig :: Sig) (rt :: RoleTable) (t1 :: Nat) (d1 :: Nat) (as :: List U) (b :: U) where
    NodeJoinRepSucc :: JoinArgsRep sig rt as bs -> NodeJoinRepSucc sig rt t d as (UNode (Succ t) d bs)

-- | Two 'ParRep'-joinable non-zero-tag formers have the same tag and datum.
nodeJoinRepSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (as :: List U) (bs :: List U) ->
    JoinRep sig rt (UNode (Succ t1) d1 as) (UNode (Succ t2) d2 bs) ->
    NodeJoinRepSucc sig rt t1 d1 as (UNode (Succ t2) d2 bs)
nodeJoinRepSucc sig rt as bs (Rew.MkJoin x y) = case fromNodeRepSucc sig rt as x of
    FromNodeRepSucc sa -> case fromNodeRepSucc sig rt bs y of
        FromNodeRepSucc sb -> NodeJoinRepSucc (meetArgsRep sa sb)

-- | Result of one 'ParRep' step from an algebraic datatype (any arity).
data ParRepDataStep (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (u :: U) where
    ParRepDataStep ::
        Is bs ->
        ParRoleArgs sig rt (rolesOf rt d) as bs ->
        ParRepDataStep sig rt d as (uConApp d bs)
    ParRepDataOver ::
        Is bs ->
        prefixLenU (rolesOf rt d) as :~: False ->
        prefixLenU (rolesOf rt d) bs :~: False ->
        ParRepDataStep sig rt d as (uConApp d bs)

-- | Extending an over-applied argument list stays over-applied.
prefixLenFalseSnoc ::
    foreach (rs :: List Role) (as :: List U) (a :: U) ->
    prefixLenU rs as :~: False ->
    prefixLenU rs (appendUs as [a]) :~: False
prefixLenFalseSnoc [] (_ : _) _ Refl = Refl
prefixLenFalseSnoc (_ : rs) (_ : as) a eq = prefixLenFalseSnoc rs as a eq
prefixLenFalseSnoc _ [] _ eq = case eq of {}

-- | If @as0@ fits in @rs@ and @as0 ++ [a]@ overflows @rs@, then @as0@ has exact length @rs@.
prefixLenOverStep ::
    foreach (rs :: List Role) (as0 :: List U) (a :: U) ->
    prefixLenU rs as0 :~: True ->
    prefixLenU rs (appendUs as0 [a]) :~: False ->
    sameLenU rs as0 :~: True
prefixLenOverStep [] [] _ Refl Refl = Refl
prefixLenOverStep (_ : _) [] _ Refl eqF = case eqF of {}
prefixLenOverStep (_ : rs) (_ : as0) a eqT eqF = prefixLenOverStep rs as0 a eqT eqF
prefixLenOverStep [] (_ : _) _ eqT _ = case eqT of {}

-- | 'ParRoleArgs' preserves exact length 'sameLenU'.
parRoleArgsSameLenR ::
    foreach (rs :: List Role) (as :: List U) ->
    sameLenU rs as :~: True ->
    ParRoleArgs sig rt rs as bs ->
    sameLenU rs bs :~: True
parRoleArgsSameLenR [] [] Refl PRANil = Refl
parRoleArgsSameLenR (_ : rs) (_ : as) eq (PRACons _ rest) = parRoleArgsSameLenR rs as eq rest
parRoleArgsSameLenR [] (_ : _) eq _ = case eq of {}
parRoleArgsSameLenR (_ : _) [] eq _ = case eq of {}

-- | 'StarRoleArgs' preserves 'prefixLenU' on its target arguments.
starRoleArgsPrefixLenR :: StarRoleArgs sig rt rs as bs -> prefixLenU rs bs :~: True
starRoleArgsPrefixLenR SRANil = Refl
starRoleArgsPrefixLenR (SRACons _ rest) = starRoleArgsPrefixLenR rest

-- | Snoc onto a saturated argument list overflows 'prefixLenU'.
sameLenOverSnoc ::
    foreach (rs :: List Role) (bs0 :: List U) (b :: U) ->
    sameLenU rs bs0 :~: True ->
    prefixLenU rs (appendUs bs0 [b]) :~: False
sameLenOverSnoc [] [] _ Refl = Refl
sameLenOverSnoc (_ : rs) (_ : bs0) b eq = sameLenOverSnoc rs bs0 b eq
sameLenOverSnoc [] (_ : _) _ eq = case eq of {}
sameLenOverSnoc (_ : _) [] _ eq = case eq of {}

-- | A 'ParRep' step from a prefix-applied algebraic datatype keeps the datatype head and respects its roles.
parRepDataStepPrefix ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) ->
    LookupAlg sig d ks cs ->
    prefixLenU (rolesOf rt d) as :~: True ->
    ParRep sig rt (uConApp d as) u ->
    ParRepDataStep sig rt d as u
parRepDataStepPrefix sig rt d as ld@(LookupAlg l alg) pref p = case viewSnocU as of
    VSNil -> case p of
        PRCon eq pras -> case eq of
            Refl -> case pras of
                PRANil -> ParRepDataStep (Is []) PRANil
        PRNew eq ld' _ _ -> case eq of
            Refl -> case lookupUnique l ld' of
                Refl -> case alg of {}
        PRHead eh _ -> case eh of {}
    VSSnoc (Is as0) (Is a) Refl -> case applyTyUAppend (UNode Zero d []) as0 [a] of
        Refl -> case p of
            PRCon eq pras -> case uConSpineConApp d (appendUs as0 [a]) of
                Refl -> case eq of
                    Refl -> case parRoleArgsTarget sig rt (rolesOf rt d) (appendUs as0 [a]) pras of
                        Is bs -> ParRepDataStep (Is bs) pras
            PRNew eq ld' _ _ -> case uConSpineConApp d (appendUs as0 [a]) of
                Refl -> case eq of
                    Refl -> case lookupUnique l ld' of
                        Refl -> case alg of {}
            PRApp pf pa -> case prefixLenSplitSnoc (rolesOf rt d) as0 a pref of
                PrefixSplitSnoc (Is r) (Is drsU) (Is drsR) eqRoles sl0 -> case eqRoles of
                    Refl -> case parRepDataStepPrefix sig rt d as0 ld (prefixLenAppend drsU (r : drsR) as0 (sameLenToPrefix drsU as0 sl0)) pf of
                        ParRepDataStep (Is bs0) pras0 -> case parNomTarget a pa of
                            Is b -> case parRoleArgsPrefixTake drsU (r : drsR) as0 sl0 pras0 of
                                prasU -> case appendRolesAssoc drsU [r] drsR of
                                    Refl -> case applyTyUAppend (UNode Zero d []) bs0 [b] of
                                        Refl ->
                                            ParRepDataStep
                                                (Is (appendUs bs0 [b]))
                                                (parRoleArgsAppend @drsR (parRoleArgsSnoc drsU as0 sl0 prasU (parNomToRole sig rt r a pa)))
                        ParRepDataOver _ eqFalse _ -> case prefixLenAppend drsU (r : drsR) as0 (sameLenToPrefix drsU as0 sl0) of
                            Refl -> case eqFalse of {}
            PRHead eh _ -> case eh of {}

-- | Dispatch 'parRepDataStep' by whether @as@ fits within @rolesOf rt d@.
parRepDataStepBy ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (flag :: Bool) ->
    LookupAlg sig d ks cs ->
    prefixLenU (rolesOf rt d) as :~: flag ->
    ParRep sig rt (uConApp d as) u ->
    ParRepDataStep sig rt d as u
parRepDataStepBy sig rt d as True ld eq p = parRepDataStepPrefix sig rt d as ld eq p
parRepDataStepBy sig rt d as False ld@(LookupAlg l alg) eq p = case viewSnocU as of
    VSNil -> case eq of {}
    VSSnoc (Is as0) (Is a) Refl -> case applyTyUAppend (UNode Zero d []) as0 [a] of
        Refl -> case p of
            PRCon eqU pras -> case uConSpineConApp d (appendUs as0 [a]) of
                Refl -> case eqU of
                    Refl -> case parRoleArgsPrefixLen pras of
                        Refl -> case eq of {}
            PRNew eqU ld' _ _ -> case uConSpineConApp d (appendUs as0 [a]) of
                Refl -> case eqU of
                    Refl -> case lookupUnique l ld' of
                        Refl -> case alg of {}
            PRApp pf pa -> case parNomTarget a pa of
                Is b -> case parRepDataStepBy sig rt d as0 (prefixLenU (rolesOf rt d) as0) ld Refl pf of
                    ParRepDataStep (Is bs0) pras0 ->
                        let sl0 = prefixLenOverStep (rolesOf rt d) as0 a (parRoleArgsPrefixLen pras0) eq
                            slB0 = parRoleArgsSameLenR (rolesOf rt d) as0 sl0 pras0
                            eqFB = sameLenOverSnoc (rolesOf rt d) bs0 b slB0
                         in case applyTyUAppend (UNode Zero d []) bs0 [b] of
                                Refl -> ParRepDataOver (Is (appendUs bs0 [b])) eq eqFB
                    ParRepDataOver (Is bs0) _ eqFB0 -> case applyTyUAppend (UNode Zero d []) bs0 [b] of
                        Refl -> ParRepDataOver (Is (appendUs bs0 [b])) eq (prefixLenFalseSnoc (rolesOf rt d) bs0 b eqFB0)
            PRHead eh _ -> case eh of {}

-- | Extending a role list on the right preserves 'prefixLenU'.
prefixLenAppend ::
    foreach (rs1 :: List Role) (rs2 :: List Role) (as :: List U) ->
    prefixLenU rs1 as :~: True ->
    prefixLenU (appendRoles rs1 rs2) as :~: True
prefixLenAppend _ _ [] Refl = Refl
prefixLenAppend (_ : rs1) rs2 (_ : as) eq = prefixLenAppend rs1 rs2 as eq
prefixLenAppend [] _ (_ : _) eq = case eq of {}

-- | Restrict a prefix 'ParRoleArgs' to the exact prefix roles matching @as@.
parRoleArgsPrefixTake ::
    foreach (rs1 :: List Role) (rs2 :: List Role) (as :: List U) ->
    sameLenU rs1 as :~: True ->
    ParRoleArgs sig rt (appendRoles rs1 rs2) as bs ->
    ParRoleArgs sig rt rs1 as bs
parRoleArgsPrefixTake [] _ [] Refl PRANil = PRANil
parRoleArgsPrefixTake (_ : rs1) rs2 (_ : as) eq (PRACons p rest) = PRACons p (parRoleArgsPrefixTake rs1 rs2 as eq rest)
parRoleArgsPrefixTake [] _ (_ : _) eq _ = case eq of {}
parRoleArgsPrefixTake (_ : _) _ [] eq _ = case eq of {}

-- | Steps from an algebraic datatype former keep its head under 'ParRep'.
data FromNodeRepData (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (u :: U) where
    FromNodeRepData ::
        Is bs ->
        StarRoleArgs sig rt (rolesOf rt d) as bs ->
        FromNodeRepData sig rt d as (uConApp d bs)
    FromNodeRepDataOver ::
        Is bs ->
        prefixLenU (rolesOf rt d) as :~: False ->
        prefixLenU (rolesOf rt d) bs :~: False ->
        FromNodeRepData sig rt d as (uConApp d bs)

-- | Dispatch 'StarRefl' in 'fromNodeRepData' by 'prefixLenU'.
fromNodeRepDataRefl ::
    foreach (rt :: RoleTable) (d :: Nat) (as :: List U) (flag :: Bool) ->
    prefixLenU (rolesOf rt d) as :~: flag ->
    FromNodeRepData sig rt d as (uConApp d as)
fromNodeRepDataRefl rt d as True eq = FromNodeRepData (Is as) (starRoleArgsRefl (rolesOf rt d) as eq)
fromNodeRepDataRefl _ _ as False eq = FromNodeRepDataOver (Is as) eq eq

-- | See 'FromNodeRepData'.
fromNodeRepData ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) ->
    LookupAlg sig d ks cs ->
    ParRepStar sig rt (uConApp d as) u ->
    FromNodeRepData sig rt d as u
fromNodeRepData _ rt d as _ StarRefl = fromNodeRepDataRefl rt d as (prefixLenU (rolesOf rt d) as) Refl
fromNodeRepData sig rt d as ld (StarStep p rest) =
    case parRepDataStepBy sig rt d as (prefixLenU (rolesOf rt d) as) ld Refl p of
        ParRepDataStep (Is bs) pras -> case fromNodeRepData sig rt d bs ld rest of
            FromNodeRepData ibs' ss -> FromNodeRepData ibs' (starRoleArgsCons pras ss)
            FromNodeRepDataOver _ eqF _ -> case parRoleArgsPrefixLenR pras of
                Refl -> case eqF of {}
        ParRepDataOver (Is bs) eqF eqFB -> case fromNodeRepData sig rt d bs ld rest of
            FromNodeRepData _ ss -> case starRoleArgsPrefixLen ss of
                Refl -> case eqFB of {}
            FromNodeRepDataOver ibs' _ eqFB' -> FromNodeRepDataOver ibs' eqF eqFB'

-- | Result of 'nodeJoinRepData'.
data NodeJoinRepData (sig :: Sig) (rt :: RoleTable) (d1 :: Nat) (as :: List U) (d2 :: Nat) (bs :: List U) where
    NodeJoinRepData :: JoinRoleArgs sig rt (rolesOf rt d) as bs -> NodeJoinRepData sig rt d as d bs
    NodeJoinRepDataOver ::
        prefixLenU (rolesOf rt d) as :~: False ->
        prefixLenU (rolesOf rt d) bs :~: False ->
        NodeJoinRepData sig rt d as d bs

-- | Two 'ParRep'-joinable algebraic datatypes are the same datatype with role-joinable arguments (or both over-applied).
nodeJoinRepData ::
    foreach (sig :: Sig) (rt :: RoleTable) (d1 :: Nat) (d2 :: Nat) (as :: List U) (bs :: List U) ->
    LookupAlg sig d1 ks1 cs1 ->
    LookupAlg sig d2 ks2 cs2 ->
    JoinRep sig rt (uConApp d1 as) (uConApp d2 bs) ->
    NodeJoinRepData sig rt d1 as d2 bs
nodeJoinRepData sig rt d1 d2 as bs l1 l2 (Rew.MkJoin x y) = case fromNodeRepData sig rt d1 as l1 x of
    FromNodeRepData (Is us1) sa -> case fromNodeRepData sig rt d2 bs l2 y of
        FromNodeRepData (Is us2) sb -> case uConSpineConApp d1 us1 of
            Refl -> case uConSpineConApp d2 us2 of
                Refl -> NodeJoinRepData (meetRoleArgs sa sb)
        FromNodeRepDataOver (Is us2) _ eqF2 -> case uConSpineConApp d1 us1 of
            Refl -> case uConSpineConApp d2 us2 of
                Refl -> case starRoleArgsPrefixLenR sa of
                    Refl -> case eqF2 of {}
    FromNodeRepDataOver (Is us1) eqF1 eqFU1 -> case fromNodeRepData sig rt d2 bs l2 y of
        FromNodeRepData (Is us2) sb -> case uConSpineConApp d1 us1 of
            Refl -> case uConSpineConApp d2 us2 of
                Refl -> case starRoleArgsPrefixLenR sb of
                    Refl -> case eqFU1 of {}
        FromNodeRepDataOver (Is us2) eqF2 _ -> case uConSpineConApp d1 us1 of
            Refl -> case uConSpineConApp d2 us2 of
                Refl -> NodeJoinRepDataOver eqF1 eqF2

-- | An algebraic datatype former cannot join a non-zero-tag former under 'ParRep'.
nodeJoinRepDataSucc ::
    foreach (sig :: Sig) (rt :: RoleTable) (d1 :: Nat) (as :: List U) (bs :: List U) ->
    LookupAlg sig d1 ks cs ->
    JoinRep sig rt (uConApp d1 as) (UNode (Succ t2) d2 bs) ->
    r
nodeJoinRepDataSucc sig rt d1 as bs l1 (Rew.MkJoin x y) = case fromNodeRepData sig rt d1 as l1 x of
    FromNodeRepData (Is us1) _ -> case fromNodeRepSucc sig rt bs y of
        FromNodeRepSucc _ -> absurdSpine (uConSpineConApp d1 us1)
    FromNodeRepDataOver (Is us1) _ _ -> case fromNodeRepSucc sig rt bs y of
        FromNodeRepSucc _ -> absurdSpine (uConSpineConApp d1 us1)

-- | Steps from a variable-headed curried type application keep the variable head under 'ParRep'.
data FromApplyVarRep (sig :: Sig) (rt :: RoleTable) (x :: Nat) (u :: U) where
    FromApplyVarRep :: Is bs -> FromApplyVarRep sig rt x (applyTyU (UVar x) bs)

-- | One 'ParRep' step from a variable-headed type application keeps the variable head.
parRepApplyVarStep ::
    foreach (sig :: Sig) (rt :: RoleTable) (x :: Nat) (bs :: List U) ->
    ParRep sig rt (applyTyU (UVar x) bs) u ->
    FromApplyVarRep sig rt x u
parRepApplyVarStep sig rt x bs p = case viewSnocU bs of
    VSNil -> case p of
        PRVar -> FromApplyVarRep (Is [])
        PRCon eq _ -> case eq of {}
        PRNew eq _ _ _ -> case eq of {}
        PRHead eh _ -> case eh of {}
    VSSnoc (Is bs0) (Is b) Refl -> case applyTyUAppend (UVar x) bs0 [b] of
        Refl -> case p of
            PRCon eq _ -> case uConSpineApplyVar x (appendUs bs0 [b]) of
                Refl -> case eq of {}
            PRNew eq _ _ _ -> case uConSpineApplyVar x (appendUs bs0 [b]) of
                Refl -> case eq of {}
            PRApp pf pa -> case parRepApplyVarStep sig rt x bs0 pf of
                FromApplyVarRep (Is bs0') -> case parNomTarget b pa of
                    Is b' -> case applyTyUAppend (UVar x) bs0' [b'] of
                        Refl -> FromApplyVarRep (Is (appendUs bs0' [b']))
            PRHead eh _ -> case eh of {}

-- | Multi-step 'ParRep' reduction from a variable-headed type application keeps the variable head.
fromApplyVarRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (x :: Nat) (bs :: List U) ->
    ParRepStar sig rt (applyTyU (UVar x) bs) u ->
    FromApplyVarRep sig rt x u
fromApplyVarRep _ _ _ bs StarRefl = FromApplyVarRep (Is bs)
fromApplyVarRep sig rt x bs (StarStep p rest) = case parRepApplyVarStep sig rt x bs p of
    FromApplyVarRep (Is bs') -> fromApplyVarRep sig rt x bs' rest

-- | An algebraic datatype former cannot join a variable-headed type application under 'ParRep'.
nodeJoinRepDataNotVarApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (x :: Nat) (bs :: List U) ->
    LookupAlg sig d ks cs ->
    JoinRep sig rt (uConApp d as) (applyTyU (UVar x) bs) ->
    r
nodeJoinRepDataNotVarApp sig rt d as x bs ld (Rew.MkJoin p1 p2) = case fromNodeRepData sig rt d as ld p1 of
    FromNodeRepData (Is us1) _ -> case fromApplyVarRep sig rt x bs p2 of
        FromApplyVarRep (Is us2) -> case uConSpineApplyVar x us2 of
            Refl -> absurdSpine (uConSpineConApp d us1)
    FromNodeRepDataOver (Is us1) _ _ -> case fromApplyVarRep sig rt x bs p2 of
        FromApplyVarRep (Is us2) -> case uConSpineApplyVar x us2 of
            Refl -> absurdSpine (uConSpineConApp d us1)

-- | Steps from a binder keep the binder under 'ParRep'.
data FromBindRep (sig :: Sig) (rt :: RoleTable) (a :: U) (u :: U) where
    FromBindRep :: ParRepStar sig rt a b -> FromBindRep sig rt a (UBind b)

-- | See 'FromBindRep'.
fromBindRep :: ParRepStar sig rt (UBind a) u -> FromBindRep sig rt a u
fromBindRep StarRefl = FromBindRep StarRefl
fromBindRep (StarStep (PRBind p) rest) = case fromBindRep rest of
    FromBindRep s -> FromBindRep (StarStep p s)
fromBindRep (StarStep (PRCon eq _) _) = case eq of {}
fromBindRep (StarStep (PRNew eq _ _ _) _) = case eq of {}
fromBindRep (StarStep (PRHead eh _) _) = case eh of {}

-- | Two 'ParRep'-joinable binders have 'ParRep'-joinable bodies.
bindJoinRep :: JoinRep sig rt (UBind a) (UBind b) -> JoinRep sig rt a b
bindJoinRep (Rew.MkJoin x y) = case fromBindRep x of
    FromBindRep sa -> case fromBindRep y of
        FromBindRep sb -> Rew.MkJoin sa sb

-- | Steps from 'UNom' under 'ParRep' stay 'UNom' and step strictly by 'ParNom'.
data FromNomRep (sig :: Sig) (a :: U) (u :: U) where
    FromNomRep :: ParNomStar sig a b -> FromNomRep sig a (UNom b)

-- | See 'FromNomRep'.
fromNomRep :: ParRepStar sig rt (UNom a) u -> FromNomRep sig a u
fromNomRep StarRefl = FromNomRep StarRefl
fromNomRep (StarStep (PRNom p) rest) = case fromNomRep rest of
    FromNomRep s -> FromNomRep (StarStep p s)
fromNomRep (StarStep (PRCon eq _) _) = case eq of {}
fromNomRep (StarStep (PRNew eq _ _ _) _) = case eq of {}
fromNomRep (StarStep (PRHead eh _) _) = case eh of {}

-- | The 'UNom' barrier: 'ParRep'-joinable 'UNom' terms are 'ParNom'-joinable.
nomJoinFromRep :: JoinRep sig rt (UNom a) (UNom b) -> JoinNom sig a b
nomJoinFromRep (Rew.MkJoin x y) = case fromNomRep x of
    FromNomRep sa -> case fromNomRep y of
        FromNomRep sb -> Rew.MkJoin sa sb

-- | In every arm, substitute the fresh field occurrence after the weakened witness.
stepObservedArms ::
    foreach (p :: U) (sw :: U) (arms :: List U) ->
    ParNom sig p p' ->
    ParNom sig sw sw' ->
    ParsNom sig (substUs Zero p (substUs (Succ Zero) sw arms)) (substUs Zero p' (substUs (Succ Zero) sw' arms))
stepObservedArms _ _ [] _ _ = PNNil
stepObservedArms p sw (a : as) sp swp =
    PNCons (parNomSubst Zero p sp (substU (Succ Zero) sw a) (parNomSubst (Succ Zero) sw swp a (parNomRefl a))) (stepObservedArms p sw as sp swp)

-- | A package step advances its field and every occurrence of its projected witness.
advanceObservation ::
    foreach (orig :: U) (cur :: U) (arms :: List U) ->
    ParNom sig cur next ->
    ParNom
        sig
        (UCase (UOpen cur (UVar Zero)) (substUs Zero (UOpen orig (UVar Zero)) (substUs (Succ Zero) (shiftU Zero (UOpen cur (UVar (Succ Zero)))) arms)))
        (UCase (UOpen next (UVar Zero)) (substUs Zero (UOpen orig (UVar Zero)) (substUs (Succ Zero) (shiftU Zero (UOpen next (UVar (Succ Zero)))) arms)))
advanceObservation orig cur arms st =
    PNCase
        (PNOpen st PNVar)
        ( stepObservedArms
            (UOpen orig (UVar Zero))
            (shiftU Zero (UOpen cur (UVar (Succ Zero))))
            arms
            (PNOpen (parNomRefl orig) PNVar)
            (parNomShift Zero (UOpen cur (UVar (Succ Zero))) (PNOpen st PNVar))
        )

-- | Lift a sequence of package steps through an observed case.
advanceObservationStar ::
    foreach (orig :: U) (cur :: U) (arms :: List U) ->
    ParNomStar sig cur next ->
    ParNomStar
        sig
        (UCase (UOpen cur (UVar Zero)) (substUs Zero (UOpen orig (UVar Zero)) (substUs (Succ Zero) (shiftU Zero (UOpen cur (UVar (Succ Zero)))) arms)))
        (UCase (UOpen next (UVar Zero)) (substUs Zero (UOpen orig (UVar Zero)) (substUs (Succ Zero) (shiftU Zero (UOpen next (UVar (Succ Zero)))) arms)))
advanceObservationStar _ _ _ StarRefl = StarRefl
advanceObservationStar orig cur arms (StarStep st rest) = case parNomTarget cur st of
    Is mid -> StarStep (advanceObservation orig cur arms st) (advanceObservationStar orig mid arms rest)

-- | A package WHNF contracts both projections; the later field occurrences stay at orig.
releaseObservation ::
    foreach (orig :: U) (w :: U) (e :: U) (arms :: List U) ->
    ParNom
        sig
        (UCase (UOpen (UPack w e) (UVar Zero)) (substUs Zero (UOpen orig (UVar Zero)) (substUs (Succ Zero) (shiftU Zero (UOpen (UPack w e) (UVar (Succ Zero)))) arms)))
        (UCase e (substUs Zero (UOpen orig (UVar Zero)) (substUs (Succ Zero) (shiftU Zero w) arms)))
releaseObservation orig w e arms = case substShiftU Zero e w of
    Refl ->
        let payload = PNUnpack (parNomRefl w) (parNomRefl e) PNVar
            witness = PNUnpack (parNomRefl w) (parNomRefl e) PNVar
         in PNCase
                payload
                ( stepObservedArms
                    (UOpen orig (UVar Zero))
                    (shiftU Zero (UOpen (UPack w e) (UVar (Succ Zero))))
                    arms
                    (PNOpen (parNomRefl orig) PNVar)
                    (parNomShift Zero (UOpen (UPack w e) (UVar (Succ Zero))) witness)
                )
