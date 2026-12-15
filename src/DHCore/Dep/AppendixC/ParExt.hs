{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Parallel reduction substitution and inversion lemmas for Appendix C:

  * Lemma C.51 ('parNomSubstParams2', 'parNomSubstParamsUs2'): two-sided
    vector parallel reduction substitution through simultaneous 'substParamsU';
  * Lemma C.52 ('starNomSubst2', 'joinNomSubst2', 'starRepSubst2',
    'joinRepSubst2', 'starNomSubstParams2'): two-sided multi-step parallel
    reduction substitution and joinability;
  * Lemma C.57 ('FromLamNom', 'fromLamNom', 'lamJoinNom'): lambda-head
    preservation under multi-step 'ParNomStar'.
-}
module DHCore.Dep.AppendixC.ParExt (
    -- * Lemma C.51 (Two-sided vector parallel reduction substitution)
    parNomSubstParams2 (..),
    parNomSubstParamsUs2 (..),
    starNomSubstParams2 (..),

    -- * Lemma C.52 (Two-sided multi-step substitution and joinability)
    starNomSubst (..),
    starNomSubstL (..),
    starNomSubst2 (..),
    joinNomSubst2 (..),
    parRepSubstFixed (..),
    starRepSubst (..),
    starRepSubstL (..),
    starRepSubst2 (..),
    joinRepSubst2 (..),

    -- * Lemma C.57 (Lambda-head reduction)
    FromLamNom (..),
    fromLamNom (..),
    lamJoinNom (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Is (..), Is2 (..), lookupVal)
import DHCore.Dep.Erase (eraseTy (..), revAppendUs (..), revUs (..))
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Match (MatchGadtSlotsU (..), MatchU (..), MatchesU (..), MissGadtSlotsU (..), MissU (..), MissesU (..))
import DHCore.Dep.Family.Pattern (FamilyPat (..), GadtSlotPat (..))
import DHCore.Dep.Family.Select (OrderedMatch (..))
import DHCore.Dep.Par (
    ExprHead (..),
    JoinNom,
    JoinRep,
    ParNom (..),
    ParNomStar,
    ParRep (..),
    ParRepStar,
    ParRole (..),
    ParRoleArgs (..),
    ParsNom (..),
    ParsRep (..),
    joinNomSubst2 (..),
    parNomRefl,
    parNomRefls,
    parNomSubst,
    parNomTarget,
    parNomTargets,
    parNomToRep,
    parRepRefl,
    parRepTarget,
    sameLenU (..),
    shiftOrdered,
    uConSpineConApp,
    uConSpineSound,
    uConSpineVal,
 )
import DHCore.Dep.Prim (PrimLit (LInt))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Typing (Decl (..), Role (..), RoleTable, Sig, rolesOf (..))
import DHCore.Dep.Untyped (
    U (..),
    UConSpine (..),
    applyU (..),
    nthU (..),
    openU (..),
    shiftApplyU,
    shiftInstU,
    shiftNthU,
    shiftOpenU,
    shiftParamsU,
    shiftShiftU,
    shiftU (..),
    shiftUs (..),
    substApplyTyU,
    substParamsApplyTyU,
    substParamsU (..),
    substParamsUs (..),
    substShiftU,
    substSubstParamsU,
    substU (..),
    substUs (..),
    uConSpine (..),
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Multi-step nominal parallel reduction under a fixed substitution.
starNomSubst ::
    foreach (c :: Nat) (s :: U) (a :: U) ->
    ParNomStar sig a b ->
    ParNomStar sig (substU c s a) (substU c s b)
starNomSubst _ _ _ StarRefl = StarRefl
starNomSubst c s a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomSubst c s (parNomRefl s) a p) (starNomSubst c s a1 rest)

-- | Multi-step nominal parallel reduction of the substituted term in a fixed body.
starNomSubstL ::
    foreach (c :: Nat) (s :: U) (a :: U) ->
    ParNomStar sig s s' ->
    ParNomStar sig (substU c s a) (substU c s' a)
starNomSubstL _ _ _ StarRefl = StarRefl
starNomSubstL c s a (StarStep p rest) = case parNomTarget s p of
    Is s1 -> StarStep (parNomSubst c s p a (parNomRefl a)) (starNomSubstL c s1 a rest)

{- | Lemma C.52 (nominal): two-sided multi-step substitution for 'ParNomStar'.
If @s ~>* s'@ and @a ~>* b@, then @substU c s a ~>* substU c s' b@.
-}
starNomSubst2 ::
    foreach (c :: Nat) (s :: U) (a :: U) (b :: U) ->
    ParNomStar sig s s' ->
    ParNomStar sig a b ->
    ParNomStar sig (substU c s a) (substU c s' b)
starNomSubst2 c s a b ps pa =
    starTrans (starNomSubst c s a pa) (starNomSubstL c s b ps)

-- | Substitution commutes with 'revAppendUs'.
substRevAppendUs ::
    foreach (c :: Nat) (s :: U) (as :: List U) (acc :: List U) ->
    substUs c s (revAppendUs as acc) :~: revAppendUs (substUs c s as) (substUs c s acc)
substRevAppendUs _ _ [] _ = Refl
substRevAppendUs c s (a : as) acc = substRevAppendUs c s as (a : acc)

-- | Substitution commutes with 'revUs'.
substRevUs ::
    foreach (c :: Nat) (s :: U) (as :: List U) ->
    substUs c s (revUs as) :~: revUs (substUs c s as)
substRevUs c s as = substRevAppendUs c s as []

-- | Substitution preserves 'sameLenU'.
sameLenUSubst ::
    foreach (c :: Nat) (s :: U) (rs :: List Role) (as :: List U) ->
    sameLenU rs (substUs c s as) :~: sameLenU rs as
sameLenUSubst _ _ [] [] = Refl
sameLenUSubst _ _ [] (_ : _) = Refl
sameLenUSubst _ _ (_ : _) [] = Refl
sameLenUSubst c s (_ : rs) (_ : as) = sameLenUSubst c s rs as

-- | Substitution preserves expression heads.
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

-- | Substitution preserves 'uConSpine'.
substUConSpine ::
    foreach (c :: Nat) (s :: U) (u :: U) ->
    uConSpine u :~: IsUConSpine d as ->
    uConSpine (substU c s u) :~: IsUConSpine d (substUs c s as)
substUConSpine c s u eq = case uConSpineVal u eq of
    Is2 d as -> case uConSpineSound u eq of
        Refl -> case substApplyTyU c s (UNode Zero d []) as of
            Refl -> uConSpineConApp d (substUs c s as)

-- | Recover the retained target list of a 'ParRoleArgs' step.
parRoleArgsTarget ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (as :: List U) ->
    ParRoleArgs sig rt rs as bs ->
    Is bs
parRoleArgsTarget _ _ _ [] PRANil = Is []
parRoleArgsTarget sig rt (r : rs) (a : as) (PRACons p rest) = case parRoleTarget sig rt r a p of
    Is b -> case parRoleArgsTarget sig rt rs as rest of
        Is bs -> Is (b : bs)
parRoleArgsTarget _ _ [] (_ : _) p = case p of {}

-- | Recover the retained target of a 'ParRole' step.
parRoleTarget ::
    foreach (sig :: Sig) (rt :: RoleTable) (r :: Role) (a :: U) ->
    ParRole sig rt r a b ->
    Is b
parRoleTarget _ _ RNom a (PRoleNom p) = parNomTarget a p
parRoleTarget sig rt RRep a (PRoleRep p) = parRepTarget sig rt a p
parRoleTarget _ _ RPhant _ (PRolePhant ib) = ib

-- | Fixed-replacement nominal parallel substitution on lists.
parNomSubstsFixed ::
    foreach (c :: Nat) (s :: U) (as :: List U) ->
    ParsNom sig as bs ->
    ParsNom sig (substUs c s as) (substUs c s bs)
parNomSubstsFixed _ _ [] PNNil = PNNil
parNomSubstsFixed c s (a : as) (PNCons p ps) =
    PNCons (parNomSubst c s (parNomRefl s) a p) (parNomSubstsFixed c s as ps)

-- | Fixed-replacement representational parallel substitution on one role argument.
parRoleSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (r :: Role) (a :: U) ->
    ParRole sig rt r a b ->
    ParRole sig rt r (substU c s a) (substU c s b)
parRoleSubstFixed _ _ c s RNom a (PRoleNom p) = PRoleNom (parNomSubst c s (parNomRefl s) a p)
parRoleSubstFixed sig rt c s RRep a (PRoleRep p) = PRoleRep (parRepSubstFixed sig rt c s a p)
parRoleSubstFixed _ _ c s RPhant _ (PRolePhant (Is b)) = PRolePhant (Is (substU c s b))

-- | Fixed-replacement representational parallel substitution on role argument lists.
parRoleArgsSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (rs :: List Role) (as :: List U) ->
    ParRoleArgs sig rt rs as bs ->
    ParRoleArgs sig rt rs (substUs c s as) (substUs c s bs)
parRoleArgsSubstFixed _ _ _ _ _ [] PRANil = PRANil
parRoleArgsSubstFixed sig rt c s (r : rs) (a : as) (PRACons p rest) =
    PRACons (parRoleSubstFixed sig rt c s r a p) (parRoleArgsSubstFixed sig rt c s rs as rest)
parRoleArgsSubstFixed _ _ _ _ [] (_ : _) p = case p of {}

-- | Fixed-replacement representational parallel substitution on lists.
parsRepSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (as :: List U) ->
    ParsRep sig rt as bs ->
    ParsRep sig rt (substUs c s as) (substUs c s bs)
parsRepSubstFixed _ _ _ _ [] PRNil = PRNil
parsRepSubstFixed sig rt c s (a : as) (PRCons p rest) =
    PRCons (parRepSubstFixed sig rt c s a p) (parsRepSubstFixed sig rt c s as rest)

-- | Single-step representational parallel substitution with a fixed replacement.
parRepSubstFixed ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) ->
    ParRep sig rt a b ->
    ParRep sig rt (substU c s a) (substU c s b)
parRepSubstFixed sig rt c s a p = case p of
    PRVisibility target -> PRVisibility target
    PRLit -> case a of
        ULit _ -> PRLit
    PRVar -> case a of
        UVar x -> case thick c x of
            Nothing -> parRepRefl sig rt s
            Just _ -> PRVar
    PRCon eqU pras -> case uConSpineVal a eqU of
        Is2 d as -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
            Is bs -> case substApplyTyU c s (UNode Zero d []) bs of
                Refl -> PRCon (substUConSpine c s a eqU) (parRoleArgsSubstFixed sig rt c s (rolesOf rt d) as pras)
    PRNew eqU ld sl pras -> case uConSpineVal a eqU of
        Is2 d as -> case lookupVal sig ld of
            Is decl -> case decl of
                MkNewDecl _ rep -> case parRoleArgsTarget sig rt (rolesOf rt d) as pras of
                    Is bs -> case substSubstParamsU c s (revUs bs) (eraseTy rep) of
                        Refl -> case substRevUs c s bs of
                            Refl -> case sameLenUSubst c s (rolesOf rt d) as of
                                Refl -> PRNew (substUConSpine c s a eqU) ld sl (parRoleArgsSubstFixed sig rt c s (rolesOf rt d) as pras)
    PRApp pf pa -> case a of
        UTyApp f x -> PRApp (parRepSubstFixed sig rt c s f pf) (parNomSubst c s (parNomRefl s) x pa)
    PRNodeZeroBad ps' -> case a of
        UNode Zero _ (x : xs) -> PRNodeZeroBad (parNomSubstsFixed c s (x : xs) ps')
    PRNodeSucc ps' -> case a of
        UNode (Succ _) _ as -> PRNodeSucc (parsRepSubstFixed sig rt c s as ps')
    PRBind pb -> case a of
        UBind b -> PRBind (parRepSubstFixed sig rt (Succ c) (shiftU Zero s) b pb)
    PRNom pn -> case a of
        UNom u -> PRNom (parNomSubst c s (parNomRefl s) u pn)
    PRHead eh pn -> PRHead (exprHeadSubst @c @s eh) (parNomSubst c s (parNomRefl s) a pn)

-- | Multi-step representational parallel reduction under a fixed substitution.
starRepSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) ->
    ParRepStar sig rt a b ->
    ParRepStar sig rt (substU c s a) (substU c s b)
starRepSubst _ _ _ _ _ StarRefl = StarRefl
starRepSubst sig rt c s a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> StarStep (parRepSubstFixed sig rt c s a p) (starRepSubst sig rt c s a1 rest)

{- | Multi-step nominal reduction of the substituted term lifts to
representational reduction in an arbitrary body via 'parNomToRep'.
-}
starRepSubstL ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) ->
    ParNomStar sig s s' ->
    ParRepStar sig rt (substU c s a) (substU c s' a)
starRepSubstL _ _ _ _ _ StarRefl = StarRefl
starRepSubstL sig rt c s a (StarStep p rest) = case parNomTarget s p of
    Is s1 ->
        StarStep
            (parNomToRep sig rt (substU c s a) (parNomSubst c s p a (parNomRefl a)))
            (starRepSubstL sig rt c s1 a rest)

{- | Lemma C.52 (representational): two-sided multi-step substitution for
'ParRepStar'. If @s ~>*_N s'@ and @a ~>*_R b@, then
@substU c s a ~>*_R substU c s' b@. The replacement steps nominally because
variable occurrences can lie inside nominal ('UNom' or 'RNom') positions.
-}
starRepSubst2 ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (a :: U) (b :: U) ->
    ParNomStar sig s s' ->
    ParRepStar sig rt a b ->
    ParRepStar sig rt (substU c s a) (substU c s' b)
starRepSubst2 sig rt c s a b ps pa =
    starTrans (starRepSubst sig rt c s a pa) (starRepSubstL sig rt c s b ps)

-- | Recover the retained target of a 'ParRepStar' reduction sequence.
starTargetRep :: foreach (sig :: Sig) (rt :: RoleTable) (a :: U) -> ParRepStar sig rt a b -> Is b
starTargetRep _ _ a StarRefl = Is a
starTargetRep sig rt a (StarStep p rest) = case parRepTarget sig rt a p of
    Is a1 -> starTargetRep sig rt a1 rest

-- | Two-sided substitution preserves representational joinability 'JoinRep'.
joinRepSubst2 ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) (s :: U) (s' :: U) (a :: U) (b :: U) ->
    JoinNom sig s s' ->
    JoinRep sig rt a b ->
    JoinRep sig rt (substU c s a) (substU c s' b)
joinRepSubst2 sig rt c s s' a b (MkJoin ps1 ps2) (MkJoin pa1 pa2) =
    case starTargetRep sig rt a pa1 of
        Is a0 -> case starTargetRep sig rt b pa2 of
            Is _ -> MkJoin (starRepSubst2 sig rt c s a a0 ps1 pa1) (starRepSubst2 sig rt c s' b a0 ps2 pa2)

--------------------------------------------------------------------------------
-- Lemma C.51: Two-sided vector parallel reduction substitution
--------------------------------------------------------------------------------

-- | Lift a simultaneous parameter environment under @c@ bound variables.
liftParamsU :: Nat -> List U -> List U
liftParamsU Zero us = us
liftParamsU (Succ c) us = UVar Zero : shiftUs Zero (liftParamsU c us)

-- | Shifting commutes with 'nthU'.
nthUShift :: foreach (c :: Nat) (us :: List U) (x :: Nat) -> nthU (shiftUs c us) x :~: shiftU c (nthU us x)
nthUShift _ [] _ = Refl
nthUShift _ (_ : _) Zero = Refl
nthUShift c (_ : us) (Succ x) = nthUShift c us x

-- | 'liftParamsU' keeps index @c@ fixed at @UVar c@.
nthULiftSelf :: foreach (c :: Nat) (us :: List U) -> nthU (liftParamsU (Succ c) us) c :~: UVar c
nthULiftSelf Zero _ = Refl
nthULiftSelf (Succ c) us = case nthUShift Zero (liftParamsU (Succ c) us) c of
    Refl -> case nthULiftSelf c us of
        Refl -> Refl

-- | Simultaneous substitution under @Succ c@ binders commutes with @shiftU c@.
substParamsLiftShift ::
    foreach (c :: Nat) (us :: List U) (t :: U) ->
    substParamsU (liftParamsU (Succ c) us) (shiftU c t) :~: shiftU c (substParamsU (liftParamsU c us) t)
substParamsLiftShift _ _ (UVisibility _) = Refl
substParamsLiftShift _ _ (ULit _) = Refl
substParamsLiftShift Zero us (UVar x) = nthUShift Zero us x
substParamsLiftShift (Succ _) _ (UVar Zero) = Refl
substParamsLiftShift (Succ c) us (UVar (Succ x)) =
    case nthUShift Zero (liftParamsU (Succ c) us) (shiftVar c x) of
        Refl -> case substParamsLiftShift c us (UVar x) of
            Refl -> case shiftShiftU (LEZero :: LE Zero c) (nthU (liftParamsU c us) x) of
                Refl -> case nthUShift Zero (liftParamsU c us) x of
                    Refl -> Refl
substParamsLiftShift c us (ULam b) = case substParamsLiftShift (Succ c) us b of
    Refl -> Refl
substParamsLiftShift c us (UPack w x) = case substParamsLiftShift c us w of
    Refl -> case substParamsLiftShift c us x of
        Refl -> Refl
substParamsLiftShift c us (UOpen p b) = case substParamsLiftShift c us p of
    Refl -> case substParamsLiftShift (Succ (Succ c)) us b of
        Refl -> Refl
substParamsLiftShift c us (UIntAdd _ f a) = case substParamsLiftShift c us f of
    Refl -> case substParamsLiftShift c us a of
        Refl -> Refl
substParamsLiftShift c us (UPrimOp1 _ _ a) = case substParamsLiftShift c us a of Refl -> Refl
substParamsLiftShift c us (UPrimOp2 _ _ f a) = case substParamsLiftShift c us f of
    Refl -> case substParamsLiftShift c us a of
        Refl -> Refl
substParamsLiftShift c us (UUSum _ a) = case substParamsLiftShift c us a of Refl -> Refl
substParamsLiftShift c us (UCaseUSum s alts) = case substParamsLiftShift c us s of
    Refl -> case substParamsLiftShifts c us alts of
        Refl -> Refl
substParamsLiftShift c us (UApp f a) = case substParamsLiftShift c us f of
    Refl -> case substParamsLiftShift c us a of
        Refl -> Refl
substParamsLiftShift c us (UCon _ _ as) = case substParamsLiftShifts c us as of
    Refl -> Refl
substParamsLiftShift c us (UNode _ _ as) = case substParamsLiftShifts c us as of
    Refl -> Refl
substParamsLiftShift c us (UTyApp f a) = case substParamsLiftShift c us f of
    Refl -> case substParamsLiftShift c us a of
        Refl -> Refl
substParamsLiftShift c us (UBind b) = case substParamsLiftShift (Succ c) us b of
    Refl -> Refl
substParamsLiftShift c us (UNom u) = case substParamsLiftShift c us u of
    Refl -> Refl
substParamsLiftShift c us (UCase s alts) = case substParamsLiftShift c us s of
    Refl -> case substParamsLiftShifts c us alts of
        Refl -> Refl
substParamsLiftShift c us (UCaseLit s _ arms def) = case substParamsLiftShift c us s of
    Refl -> case substParamsLiftShifts (Succ c) us arms of
        Refl -> case substParamsLiftShift (Succ c) us def of
            Refl -> Refl
substParamsLiftShift c us (UCaseR s alts) = case substParamsLiftShift c us s of
    Refl -> case substParamsLiftShifts c us alts of
        Refl -> Refl
substParamsLiftShift c us (UFam _ args) = case substParamsLiftShifts c us args of
    Refl -> Refl
substParamsLiftShift c us (UFix b) = case substParamsLiftShift (Succ c) us b of
    Refl -> Refl

-- | 'substParamsLiftShift' on lists.
substParamsLiftShifts ::
    foreach (c :: Nat) (us :: List U) (as :: List U) ->
    substParamsUs (liftParamsU (Succ c) us) (shiftUs c as) :~: shiftUs c (substParamsUs (liftParamsU c us) as)
substParamsLiftShifts _ _ [] = Refl
substParamsLiftShifts c us (a : as) = case substParamsLiftShift c us a of
    Refl -> case substParamsLiftShifts c us as of
        Refl -> Refl

-- | Relating @thick c x@ back to @shiftVar c@.
thickToShiftVar :: foreach (c :: Nat) (x :: Nat) -> thick c x :~: Just z -> x :~: shiftVar c z
thickToShiftVar Zero Zero eq = case eq of {}
thickToShiftVar Zero (Succ _) Refl = Refl
thickToShiftVar (Succ _) Zero Refl = Refl
thickToShiftVar (Succ c) (Succ x) eq = case thick c x of
    Nothing -> case eq of {}
    Just z' -> case eq of
        Refl -> case thickToShiftVar c x Refl of
            Refl -> Refl

-- | Relating @thick c x == Nothing@ back to @x == c@.
thickNothingEq :: foreach (c :: Nat) (x :: Nat) -> thick c x :~: Nothing -> x :~: c
thickNothingEq Zero Zero _ = Refl
thickNothingEq Zero (Succ _) eq = case eq of {}
thickNothingEq (Succ _) Zero eq = case eq of {}
thickNothingEq (Succ c) (Succ x) eq = case thick c x of
    Nothing -> case thickNothingEq c x Refl of
        Refl -> Refl
    Just _ -> case eq of {}

-- | Simultaneous substitution commutes with single-variable substitution at cutoff @c@.
substParamsSubstAtU ::
    foreach (c :: Nat) (us :: List U) (a :: U) (b :: U) ->
    substParamsU (liftParamsU c us) (substU c a b)
        :~: substU c (substParamsU (liftParamsU c us) a) (substParamsU (liftParamsU (Succ c) us) b)
substParamsSubstAtU _ _ _ (UVisibility _) = Refl
substParamsSubstAtU _ _ _ (ULit _) = Refl
substParamsSubstAtU c us a (UVar x) = case thick c x of
    Nothing -> case thickNothingEq c x Refl of
        Refl -> case nthULiftSelf c us of
            Refl -> Refl
    Just z -> case thickToShiftVar c x Refl of
        Refl -> case substParamsLiftShift c us (UVar z) of
            Refl -> case substShiftU c (substParamsU (liftParamsU c us) a) (nthU (liftParamsU c us) z) of
                Refl -> Refl
substParamsSubstAtU c us a (ULam b) =
    case substParamsLiftShift Zero (liftParamsU c us) a of
        Refl -> case substParamsSubstAtU (Succ c) us (shiftU Zero a) b of
            Refl -> Refl
substParamsSubstAtU c us a (UPack w x) = case substParamsSubstAtU c us a w of
    Refl -> case substParamsSubstAtU c us a x of
        Refl -> Refl
substParamsSubstAtU c us a (UOpen p b) = case substParamsSubstAtU c us a p of
    Refl -> case substParamsLiftShift Zero (liftParamsU c us) a of
        Refl -> case substParamsLiftShift Zero (liftParamsU (Succ c) us) (shiftU Zero a) of
            Refl -> case substParamsSubstAtU (Succ (Succ c)) us (shiftU Zero (shiftU Zero a)) b of
                Refl -> Refl
substParamsSubstAtU c us a (UIntAdd _ f x) = case substParamsSubstAtU c us a f of
    Refl -> case substParamsSubstAtU c us a x of
        Refl -> Refl
substParamsSubstAtU c us a (UPrimOp1 _ _ x) = case substParamsSubstAtU c us a x of Refl -> Refl
substParamsSubstAtU c us a (UPrimOp2 _ _ f x) = case substParamsSubstAtU c us a f of
    Refl -> case substParamsSubstAtU c us a x of
        Refl -> Refl
substParamsSubstAtU c us a (UUSum _ x) = case substParamsSubstAtU c us a x of Refl -> Refl
substParamsSubstAtU c us a (UCaseUSum s alts) = case substParamsSubstAtU c us a s of
    Refl -> case substParamsSubstAtUs c us a alts of
        Refl -> Refl
substParamsSubstAtU c us a (UApp f x) = case substParamsSubstAtU c us a f of
    Refl -> case substParamsSubstAtU c us a x of
        Refl -> Refl
substParamsSubstAtU c us a (UCon _ _ as) = case substParamsSubstAtUs c us a as of
    Refl -> Refl
substParamsSubstAtU c us a (UNode _ _ as) = case substParamsSubstAtUs c us a as of
    Refl -> Refl
substParamsSubstAtU c us a (UTyApp f x) = case substParamsSubstAtU c us a f of
    Refl -> case substParamsSubstAtU c us a x of
        Refl -> Refl
substParamsSubstAtU c us a (UBind b) =
    case substParamsLiftShift Zero (liftParamsU c us) a of
        Refl -> case substParamsSubstAtU (Succ c) us (shiftU Zero a) b of
            Refl -> Refl
substParamsSubstAtU c us a (UNom u) = case substParamsSubstAtU c us a u of
    Refl -> Refl
substParamsSubstAtU c us a (UCase s alts) = case substParamsSubstAtU c us a s of
    Refl -> case substParamsSubstAtUs c us a alts of
        Refl -> Refl
substParamsSubstAtU c us a (UCaseLit s _ arms def) = case substParamsSubstAtU c us a s of
    Refl -> case substParamsLiftShift Zero (liftParamsU c us) a of
        Refl -> case substParamsSubstAtUs (Succ c) us (shiftU Zero a) arms of
            Refl -> case substParamsSubstAtU (Succ c) us (shiftU Zero a) def of
                Refl -> Refl
substParamsSubstAtU c us a (UCaseR s alts) = case substParamsSubstAtU c us a s of
    Refl -> case substParamsSubstAtUs c us a alts of
        Refl -> Refl
substParamsSubstAtU c us a (UFam _ args) = case substParamsSubstAtUs c us a args of
    Refl -> Refl
substParamsSubstAtU c us a (UFix b) =
    case substParamsLiftShift Zero (liftParamsU c us) a of
        Refl -> case substParamsSubstAtU (Succ c) us (shiftU Zero a) b of
            Refl -> Refl

-- | 'substParamsSubstAtU' on lists.
substParamsSubstAtUs ::
    foreach (c :: Nat) (us :: List U) (a :: U) (as :: List U) ->
    substParamsUs (liftParamsU c us) (substUs c a as)
        :~: substUs c (substParamsU (liftParamsU c us) a) (substParamsUs (liftParamsU (Succ c) us) as)
substParamsSubstAtUs _ _ _ [] = Refl
substParamsSubstAtUs c us a (x : xs) = case substParamsSubstAtU c us a x of
    Refl -> case substParamsSubstAtUs c us a xs of
        Refl -> Refl

-- | Simultaneous substitution distributes over 'applyU'.
substParamsApplyU ::
    foreach (us :: List U) (f :: U) (as :: List U) ->
    substParamsU us (applyU f as) :~: applyU (substParamsU us f) (substParamsUs us as)
substParamsApplyU _ _ [] = Refl
substParamsApplyU us f (a : as) = substParamsApplyU us (UApp f a) as

-- | Simultaneous substitution distributes over 'nthU'.
substParamsNthU ::
    foreach (us :: List U) (as :: List U) (i :: Nat) ->
    substParamsU us (nthU as i) :~: nthU (substParamsUs us as) i
substParamsNthU _ [] _ = Refl
substParamsNthU _ (_ : _) Zero = Refl
substParamsNthU us (_ : as) (Succ i) = substParamsNthU us as i

-- | Simultaneous substitution distributes over 'branchAt'.
substParamsBranchAt ::
    foreach (us :: List U) (i :: Maybe Nat) (arms :: List U) (def :: U) ->
    substParamsU us (branchAt i arms def) :~: branchAt i (substParamsUs us arms) (substParamsU us def)
substParamsBranchAt _ Nothing _ _ = Refl
substParamsBranchAt _ (Just _) [] _ = Refl
substParamsBranchAt _ (Just Zero) (_ : _) _ = Refl
substParamsBranchAt us (Just (Succ i)) (_ : arms) def = substParamsBranchAt us (Just i) arms def

-- | Simultaneous substitution commutes with 'openU'.
substParamsOpenU ::
    foreach (us :: List U) (w :: U) (x :: U) (b :: U) ->
    substParamsU us (openU w x b)
        :~: openU (substParamsU us w) (substParamsU us x) (substParamsU (liftParamsU (Succ (Succ Zero)) us) b)
substParamsOpenU us w x b =
    case substParamsSubstAtU Zero us x (substU (Succ Zero) (shiftU Zero w) b) of
        Refl -> case substParamsSubstAtU (Succ Zero) us (shiftU Zero w) b of
            Refl -> case substParamsLiftShift Zero us w of
                Refl -> Refl

-- | Composition of two simultaneous parameter substitutions on erased terms.
substParamsComposeU ::
    foreach (us :: List U) (vs :: List U) (t :: U) ->
    substParamsU us (substParamsU vs t) :~: substParamsU (substParamsUs us vs) t
substParamsComposeU _ _ (UVisibility _) = Refl
substParamsComposeU _ _ (ULit _) = Refl
substParamsComposeU us vs (UVar x) = substParamsNthU us vs x
substParamsComposeU us vs (ULam b) =
    case substParamsComposeU (UVar Zero : shiftUs Zero us) (UVar Zero : shiftUs Zero vs) b of
        Refl -> case substParamsLiftShifts Zero us vs of
            Refl -> Refl
substParamsComposeU us vs (UPack w x) = case substParamsComposeU us vs w of
    Refl -> case substParamsComposeU us vs x of
        Refl -> Refl
substParamsComposeU us vs (UOpen p b) = case substParamsComposeU us vs p of
    Refl ->
        case substParamsComposeU (liftParamsU (Succ (Succ Zero)) us) (liftParamsU (Succ (Succ Zero)) vs) b of
            Refl -> case substParamsLiftShifts Zero us vs of
                Refl -> case substParamsLiftShifts Zero (liftParamsU (Succ Zero) us) (shiftUs Zero vs) of
                    Refl -> Refl
substParamsComposeU us vs (UIntAdd _ f a) = case substParamsComposeU us vs f of
    Refl -> case substParamsComposeU us vs a of
        Refl -> Refl
substParamsComposeU us vs (UPrimOp1 _ _ a) = case substParamsComposeU us vs a of Refl -> Refl
substParamsComposeU us vs (UPrimOp2 _ _ f a) = case substParamsComposeU us vs f of
    Refl -> case substParamsComposeU us vs a of
        Refl -> Refl
substParamsComposeU us vs (UUSum _ a) = case substParamsComposeU us vs a of Refl -> Refl
substParamsComposeU us vs (UCaseUSum s alts) = case substParamsComposeU us vs s of
    Refl -> case substParamsComposeUs us vs alts of
        Refl -> Refl
substParamsComposeU us vs (UApp f a) = case substParamsComposeU us vs f of
    Refl -> case substParamsComposeU us vs a of
        Refl -> Refl
substParamsComposeU us vs (UCon _ _ as) = case substParamsComposeUs us vs as of
    Refl -> Refl
substParamsComposeU us vs (UNode _ _ as) = case substParamsComposeUs us vs as of
    Refl -> Refl
substParamsComposeU us vs (UTyApp f a) = case substParamsComposeU us vs f of
    Refl -> case substParamsComposeU us vs a of
        Refl -> Refl
substParamsComposeU us vs (UBind b) =
    case substParamsComposeU (UVar Zero : shiftUs Zero us) (UVar Zero : shiftUs Zero vs) b of
        Refl -> case substParamsLiftShifts Zero us vs of
            Refl -> Refl
substParamsComposeU us vs (UNom u) = case substParamsComposeU us vs u of
    Refl -> Refl
substParamsComposeU us vs (UCase s alts) = case substParamsComposeU us vs s of
    Refl -> case substParamsComposeUs us vs alts of
        Refl -> Refl
substParamsComposeU us vs (UCaseLit s _ arms def) = case substParamsComposeU us vs s of
    Refl -> case substParamsLiftShifts Zero us vs of
        Refl -> case substParamsComposeUs (UVar Zero : shiftUs Zero us) (UVar Zero : shiftUs Zero vs) arms of
            Refl -> case substParamsComposeU (UVar Zero : shiftUs Zero us) (UVar Zero : shiftUs Zero vs) def of
                Refl -> Refl
substParamsComposeU us vs (UCaseR s alts) = case substParamsComposeU us vs s of
    Refl -> case substParamsComposeUs us vs alts of
        Refl -> Refl
substParamsComposeU us vs (UFam _ args) = case substParamsComposeUs us vs args of
    Refl -> Refl
substParamsComposeU us vs (UFix b) =
    case substParamsComposeU (UVar Zero : shiftUs Zero us) (UVar Zero : shiftUs Zero vs) b of
        Refl -> case substParamsLiftShifts Zero us vs of
            Refl -> Refl

-- | 'substParamsComposeU' on lists.
substParamsComposeUs ::
    foreach (us :: List U) (vs :: List U) (as :: List U) ->
    substParamsUs us (substParamsUs vs as) :~: substParamsUs (substParamsUs us vs) as
substParamsComposeUs _ _ [] = Refl
substParamsComposeUs us vs (a : as) = case substParamsComposeU us vs a of
    Refl -> case substParamsComposeUs us vs as of
        Refl -> Refl

-- | Simultaneous substitution preserves 'uConSpine'.
substParamsUConSpine ::
    foreach (us :: List U) (u :: U) ->
    uConSpine u :~: IsUConSpine d as ->
    uConSpine (substParamsU us u) :~: IsUConSpine d (substParamsUs us as)
substParamsUConSpine us u eq = case uConSpineVal u eq of
    Is2 d as -> case uConSpineSound u eq of
        Refl -> case substParamsApplyTyU us (UNode Zero d []) as of
            Refl -> uConSpineConApp d (substParamsUs us as)

-- | Simultaneous substitution preserves one family pattern match.
substParamsFamilyMatch ::
    foreach (us :: List U) (p :: FamilyPat) (u :: U) ->
    MatchU p u suf env ->
    MatchU p (substParamsU us u) (substParamsUs us suf) (substParamsUs us env)
substParamsFamilyMatch _ Capture _ MatchCapture = MatchCapture
substParamsFamilyMatch _ (Repeat _) _ MatchRepeat = MatchRepeat
substParamsFamilyMatch us (Constructor _ ps) u (MatchCon (Is as) eq mp) =
    MatchCon (Is (substParamsUs us as)) (substParamsUConSpine us u eq) (substParamsFamilyMatches us ps as mp)
substParamsFamilyMatch us (Promoted _ _ _ ps) (UCon (Succ _) _ args) (MatchPromoted ms) =
    MatchPromoted (substParamsFamilyMatches us ps args ms)
substParamsFamilyMatch us (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) (MatchPromotedGadt ms) =
    MatchPromotedGadt (substParamsGadtSlotsMatch us ss args ms)

-- | Simultaneous substitution preserves promoted GADT slot matches.
substParamsGadtSlotsMatch ::
    foreach (us :: List U) (ss :: List GadtSlotPat) (args :: List U) ->
    MatchGadtSlotsU ss args suf env ->
    MatchGadtSlotsU ss (substParamsUs us args) (substParamsUs us suf) (substParamsUs us env)
substParamsGadtSlotsMatch _ [] [] MatchGadtNil = MatchGadtNil
substParamsGadtSlotsMatch us (GSlotEx _ p : ss) (u : args) (MatchGadtEx (Is mid) m ms) =
    MatchGadtEx (Is (substParamsUs us mid)) (substParamsFamilyMatch us p u m) (substParamsGadtSlotsMatch us ss args ms)
substParamsGadtSlotsMatch us (GSlotEq _ : ss) (_ : args) (MatchGadtEq ms) =
    MatchGadtEq (substParamsGadtSlotsMatch us ss args ms)
substParamsGadtSlotsMatch us (GSlotField p : ss) (u : args) (MatchGadtField (Is mid) m ms) =
    MatchGadtField (Is (substParamsUs us mid)) (substParamsFamilyMatch us p u m) (substParamsGadtSlotsMatch us ss args ms)

-- | Simultaneous substitution preserves a vector of family pattern matches.
substParamsFamilyMatches ::
    foreach (us :: List U) (ps :: List FamilyPat) (args :: List U) ->
    MatchesU ps args suf env ->
    MatchesU ps (substParamsUs us args) (substParamsUs us suf) (substParamsUs us env)
substParamsFamilyMatches _ [] [] MatchNil = MatchNil
substParamsFamilyMatches us (p : ps) (u : args) (MatchCons (Is mid) m ms) =
    MatchCons (Is (substParamsUs us mid)) (substParamsFamilyMatch us p u m) (substParamsFamilyMatches us ps args ms)

-- | Simultaneous substitution preserves one rigid family mismatch.
substParamsFamilyMiss ::
    foreach (us :: List U) (p :: FamilyPat) (u :: U) ->
    MissU p u ->
    MissU p (substParamsU us u)
substParamsFamilyMiss us (Constructor _ _) u (MissHead (Is as) eq neq) =
    MissHead (Is (substParamsUs us as)) (substParamsUConSpine us u eq) neq
substParamsFamilyMiss us (Constructor _ ps) u (MissBelow (Is as) eq ms) =
    MissBelow (Is (substParamsUs us as)) (substParamsUConSpine us u eq) (substParamsFamilyMisses us ps as ms)
substParamsFamilyMiss _ (Promoted _ _ _ _) (UCon (Succ _) _ _) (MissPromotedDecl neq) = MissPromotedDecl neq
substParamsFamilyMiss _ (Promoted _ _ _ _) (UCon (Succ _) _ _) (MissPromotedTag neq) = MissPromotedTag neq
substParamsFamilyMiss us (Promoted _ _ _ ps) (UCon (Succ _) _ args) (MissPromotedBelow ms) =
    MissPromotedBelow (substParamsFamilyMisses us ps args ms)
substParamsFamilyMiss _ (PromotedGadt _ _ _ _) (UCon (Succ _) _ _) (MissPromotedGadtDecl neq) = MissPromotedGadtDecl neq
substParamsFamilyMiss _ (PromotedGadt _ _ _ _) (UCon (Succ _) _ _) (MissPromotedGadtTag neq) = MissPromotedGadtTag neq
substParamsFamilyMiss us (PromotedGadt _ _ _ ss) (UCon (Succ _) _ args) (MissPromotedGadtBelow ms) =
    MissPromotedGadtBelow (substParamsGadtSlotsMiss us ss args ms)

-- | Simultaneous substitution preserves a promoted GADT slot mismatch.
substParamsGadtSlotsMiss ::
    foreach (us :: List U) (ss :: List GadtSlotPat) (args :: List U) ->
    MissGadtSlotsU ss args ->
    MissGadtSlotsU ss (substParamsUs us args)
substParamsGadtSlotsMiss us (GSlotEx _ p : _) (u : _) (MissGadtExHere m) =
    MissGadtExHere (substParamsFamilyMiss us p u m)
substParamsGadtSlotsMiss us (GSlotField p : _) (u : _) (MissGadtFieldHere m) =
    MissGadtFieldHere (substParamsFamilyMiss us p u m)
substParamsGadtSlotsMiss us (_ : ss) (_ : args) (MissGadtThere ms) =
    MissGadtThere (substParamsGadtSlotsMiss us ss args ms)

-- | Simultaneous substitution preserves a vector mismatch.
substParamsFamilyMisses ::
    foreach (us :: List U) (ps :: List FamilyPat) (args :: List U) ->
    MissesU ps args ->
    MissesU ps (substParamsUs us args)
substParamsFamilyMisses us (p : _) (u : _) (MissHere m) = MissHere (substParamsFamilyMiss us p u m)
substParamsFamilyMisses us (_ : ps) (_ : args) (MissThere ms) = MissThere (substParamsFamilyMisses us ps args ms)

-- | Simultaneous substitution preserves ordered family selection.
substParamsOrdered ::
    foreach (us :: List U) (rules :: List FamilyRule) (args :: List U) ->
    OrderedMatch rules args rhs env ->
    OrderedMatch rules (substParamsUs us args) rhs (substParamsUs us env)
substParamsOrdered us (MkFamilyRule _ ps _ : _) args (MatchHere m) =
    MatchHere (substParamsFamilyMatches us ps args m)
substParamsOrdered us (MkFamilyRule _ ps _ : rs) args (SkipMiss m chosen) =
    SkipMiss (substParamsFamilyMisses us ps args m) (substParamsOrdered us rs args chosen)

-- | Shifting commutes with 'branchAt'.
shiftBranchAtExt ::
    foreach (c :: Nat) (i :: Maybe Nat) (arms :: List U) (def :: U) ->
    shiftU c (branchAt i arms def) :~: branchAt i (shiftUs c arms) (shiftU c def)
shiftBranchAtExt _ Nothing _ _ = Refl
shiftBranchAtExt _ (Just _) [] _ = Refl
shiftBranchAtExt _ (Just Zero) (_ : _) _ = Refl
shiftBranchAtExt c (Just (Succ i)) (_ : arms) def = shiftBranchAtExt c (Just i) arms def

-- | Shift a single nominal parallel reduction.
parNomShiftExt :: foreach (c :: Nat) (a :: U) -> ParNom sig a b -> ParNom sig (shiftU c a) (shiftU c b)
parNomShiftExt c a p = case p of
    PNVisibility -> case a of UVisibility _ -> PNVisibility
    PNLit -> case a of ULit _ -> PNLit
    PNVar -> case a of UVar _ -> PNVar
    PNLam pb -> case a of ULam b -> PNLam (parNomShiftExt (Succ c) b pb)
    PNApp pf pa -> case a of UApp f x -> PNApp (parNomShiftExt c f pf) (parNomShiftExt c x pa)
    PNPack pf pa -> case a of UPack f x -> PNPack (parNomShiftExt c f pf) (parNomShiftExt c x pa)
    PNOpen pp pb -> case a of UOpen pkg b -> PNOpen (parNomShiftExt c pkg pp) (parNomShiftExt (Succ (Succ c)) b pb)
    PNUnpack pw px pb -> case a of
        UOpen (UPack w x) b -> case parNomTarget w pw of
            Is w2 -> case parNomTarget x px of
                Is x2 -> case parNomTarget b pb of
                    Is b2 -> case shiftOpenU c w2 x2 b2 of
                        Refl -> PNUnpack (parNomShiftExt c w pw) (parNomShiftExt c x px) (parNomShiftExt (Succ (Succ c)) b pb)
    PNCon pas -> case a of UCon _ _ as -> PNCon (parNomShiftsExt c as pas)
    PNNode pas -> case a of UNode _ _ as -> PNNode (parNomShiftsExt c as pas)
    PNTyApp pf pa -> case a of UTyApp f x -> PNTyApp (parNomShiftExt c f pf) (parNomShiftExt c x pa)
    PNBind pb -> case a of UBind b -> PNBind (parNomShiftExt (Succ c) b pb)
    PNNom pu -> case a of UNom u -> PNNom (parNomShiftExt c u pu)
    PNCase ps palts -> case a of UCase s alts -> PNCase (parNomShiftExt c s ps) (parNomShiftsExt c alts palts)
    PNIntAdd pl pr -> case a of UIntAdd _ l r -> PNIntAdd (parNomShiftExt c l pl) (parNomShiftExt c r pr)
    PNIntAddValues -> case a of UIntAdd _ (ULit (LInt _)) (ULit (LInt _)) -> PNIntAddValues
    PNPrimOp1 pl -> case a of UPrimOp1 _ _ l -> PNPrimOp1 (parNomShiftExt c l pl)
    PNPrimOp1Val eq -> case a of UPrimOp1 _ _ (ULit _) -> PNPrimOp1Val eq
    PNPrimOp2 pl pr -> case a of UPrimOp2 _ _ l r -> PNPrimOp2 (parNomShiftExt c l pl) (parNomShiftExt c r pr)
    PNPrimOp2Val eq -> case a of UPrimOp2 _ _ (ULit _) (ULit _) -> PNPrimOp2Val eq
    PNUSum pl -> case a of UUSum _ l -> PNUSum (parNomShiftExt c l pl)
    PNCaseUSum ps palts -> case a of UCaseUSum s alts -> PNCaseUSum (parNomShiftExt c s ps) (parNomShiftsExt c alts palts)
    PNMatchUSum pa palts -> case a of
        UCaseUSum (UUSum tag x) alts -> case parNomTargets alts palts of
            Is alts' -> case shiftNthU c alts' tag of
                Refl -> PNMatchUSum (parNomShiftExt c x pa) (parNomShiftsExt c alts palts)
    PNCaseLit ps pa pd -> case a of
        UCaseLit e _ arms def ->
            PNCaseLit (parNomShiftExt c e ps) (parNomShiftsExt (Succ c) arms pa) (parNomShiftExt (Succ c) def pd)
    PNMatchLit pa pd -> case a of
        UCaseLit (ULit l) keys arms def -> case parNomTargets arms pa of
            Is arms' -> case parNomTarget def pd of
                Is def' -> case shiftInstU Zero c LEZero (ULit l) (branchAt (findLit l keys) arms' def') of
                    Refl -> case shiftBranchAtExt (Succ c) (findLit l keys) arms' def' of
                        Refl -> PNMatchLit (parNomShiftsExt (Succ c) arms pa) (parNomShiftExt (Succ c) def pd)
    PNCaseR ps palts -> case a of UCaseR s alts -> PNCaseR (parNomShiftExt c s ps) (parNomShiftsExt c alts palts)
    PNFamily pas -> case a of UFam _ as -> PNFamily (parNomShiftsExt c as pas)
    PNFamilyBeta (Is rules) (Is rhs) (Is env2) chosen steps chosen2 -> case a of
        UFam _ args -> case parNomTargets args steps of
            Is args2 -> case shiftParamsU c env2 (eraseTy rhs) of
                Refl ->
                    PNFamilyBeta
                        (Is rules)
                        (Is rhs)
                        (Is (shiftUs c env2))
                        (shiftOrdered c rules args chosen)
                        (parNomShiftsExt c args steps)
                        (shiftOrdered c rules args2 chosen2)
    PNFix pb -> case a of UFix b -> PNFix (parNomShiftExt (Succ c) b pb)
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget b pb of
            Is b' -> case parNomTarget x pa of
                Is x' -> case shiftInstU Zero c LEZero x' b' of
                    Refl -> PNBeta (parNomShiftExt (Succ c) b pb) (parNomShiftExt c x pa)
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatch (parNomShiftsExt c as pas) (parNomShiftsExt c alts palts)
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatchR (parNomShiftsExt c as pas) (parNomShiftsExt c alts palts)
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> case shiftInstU Zero c LEZero (UFix b') b' of
                Refl -> PNUnroll (parNomShiftExt (Succ c) b pb)

-- | 'parNomShiftExt' on lists.
parNomShiftsExt :: foreach (c :: Nat) (as :: List U) -> ParsNom sig as bs -> ParsNom sig (shiftUs c as) (shiftUs c bs)
parNomShiftsExt _ [] PNNil = PNNil
parNomShiftsExt c (a : as) (PNCons p pas) = PNCons (parNomShiftExt c a p) (parNomShiftsExt c as pas)

-- | Index into a parallel reduction list, returning reflexivity on the closed bullet.
parNomNthExt :: ParsNom sig as bs -> foreach (i :: Nat) -> ParNom sig (nthU as i) (nthU bs i)
parNomNthExt PNNil i = parNomRefl (nthU [] i)
parNomNthExt (PNCons p _) Zero = p
parNomNthExt (PNCons _ ps) (Succ i) = parNomNthExt ps i

{- | Lemma C.51 (Parallel reduction substitution in parallel, vector form):
if @as => bs@ pointwise and @u => v@, then @substParamsU as u => substParamsU bs v@.
-}
parNomSubstParams2 ::
    foreach (as :: List U) (u :: U) ->
    ParsNom sig as bs ->
    ParNom sig u v ->
    ParNom sig (substParamsU as u) (substParamsU bs v)
parNomSubstParams2 as u pas pu = case pu of
    PNVisibility -> case u of UVisibility _ -> PNVisibility
    PNLit -> case u of ULit _ -> PNLit
    PNVar -> case u of UVar x -> parNomNthExt pas x
    PNLam pb -> case u of
        ULam b ->
            PNLam (parNomSubstParams2 (UVar Zero : shiftUs Zero as) b (PNCons PNVar (parNomShiftsExt Zero as pas)) pb)
    PNApp pf pa -> case u of
        UApp f x -> PNApp (parNomSubstParams2 as f pas pf) (parNomSubstParams2 as x pas pa)
    PNPack pf pa -> case u of
        UPack f x -> PNPack (parNomSubstParams2 as f pas pf) (parNomSubstParams2 as x pas pa)
    PNOpen pp pb -> case u of
        UOpen pkg b ->
            let as1 = UVar Zero : shiftUs Zero as
                pas1 = PNCons PNVar (parNomShiftsExt Zero as pas)
                as2 = UVar Zero : shiftUs Zero as1
                pas2 = PNCons PNVar (parNomShiftsExt Zero as1 pas1)
             in PNOpen (parNomSubstParams2 as pkg pas pp) (parNomSubstParams2 as2 b pas2 pb)
    PNUnpack pw px pb -> case u of
        UOpen (UPack w x) b -> case parNomTargets as pas of
            Is bs -> case parNomTarget w pw of
                Is w2 -> case parNomTarget x px of
                    Is x2 -> case parNomTarget b pb of
                        Is b2 -> case substParamsOpenU bs w2 x2 b2 of
                            Refl ->
                                let as1 = UVar Zero : shiftUs Zero as
                                    pas1 = PNCons PNVar (parNomShiftsExt Zero as pas)
                                    as2 = UVar Zero : shiftUs Zero as1
                                    pas2 = PNCons PNVar (parNomShiftsExt Zero as1 pas1)
                                 in PNUnpack (parNomSubstParams2 as w pas pw) (parNomSubstParams2 as x pas px) (parNomSubstParams2 as2 b pas2 pb)
    PNCon pus -> case u of UCon _ _ us -> PNCon (parNomSubstParamsUs2 as us pas pus)
    PNNode pus -> case u of UNode _ _ us -> PNNode (parNomSubstParamsUs2 as us pas pus)
    PNTyApp pf pa -> case u of
        UTyApp f x -> PNTyApp (parNomSubstParams2 as f pas pf) (parNomSubstParams2 as x pas pa)
    PNBind pb -> case u of
        UBind b ->
            PNBind (parNomSubstParams2 (UVar Zero : shiftUs Zero as) b (PNCons PNVar (parNomShiftsExt Zero as pas)) pb)
    PNNom pw -> case u of UNom w -> PNNom (parNomSubstParams2 as w pas pw)
    PNCase ps palts -> case u of
        UCase s alts -> PNCase (parNomSubstParams2 as s pas ps) (parNomSubstParamsUs2 as alts pas palts)
    PNIntAdd pl pr -> case u of
        UIntAdd _ l r -> PNIntAdd (parNomSubstParams2 as l pas pl) (parNomSubstParams2 as r pas pr)
    PNIntAddValues -> case u of UIntAdd _ (ULit (LInt _)) (ULit (LInt _)) -> PNIntAddValues
    PNPrimOp1 pl -> case u of
        UPrimOp1 _ _ l -> PNPrimOp1 (parNomSubstParams2 as l pas pl)
    PNPrimOp1Val eq -> case u of UPrimOp1 _ _ (ULit _) -> PNPrimOp1Val eq
    PNPrimOp2 pl pr -> case u of
        UPrimOp2 _ _ l r -> PNPrimOp2 (parNomSubstParams2 as l pas pl) (parNomSubstParams2 as r pas pr)
    PNPrimOp2Val eq -> case u of UPrimOp2 _ _ (ULit _) (ULit _) -> PNPrimOp2Val eq
    PNUSum pl -> case u of
        UUSum _ l -> PNUSum (parNomSubstParams2 as l pas pl)
    PNCaseUSum ps palts -> case u of
        UCaseUSum s alts -> PNCaseUSum (parNomSubstParams2 as s pas ps) (parNomSubstParamsUs2 as alts pas palts)
    PNMatchUSum pa palts -> case u of
        UCaseUSum (UUSum tag x) alts -> case parNomTargets as pas of
            Is bs -> case parNomTargets alts palts of
                Is alts' -> case substParamsNthU bs alts' tag of
                    Refl -> PNMatchUSum (parNomSubstParams2 as x pas pa) (parNomSubstParamsUs2 as alts pas palts)
    PNCaseLit ps pa pd -> case u of
        UCaseLit e _ arms def ->
            let as1 = UVar Zero : shiftUs Zero as
                pas1 = PNCons PNVar (parNomShiftsExt Zero as pas)
             in PNCaseLit (parNomSubstParams2 as e pas ps) (parNomSubstParamsUs2 as1 arms pas1 pa) (parNomSubstParams2 as1 def pas1 pd)
    PNMatchLit pa pd -> case u of
        UCaseLit (ULit l) keys arms def -> case parNomTargets as pas of
            Is bs -> case parNomTargets arms pa of
                Is arms' -> case parNomTarget def pd of
                    Is def' -> case substParamsSubstAtU Zero bs (ULit l) (branchAt (findLit l keys) arms' def') of
                        Refl -> case substParamsBranchAt (UVar Zero : shiftUs Zero bs) (findLit l keys) arms' def' of
                            Refl ->
                                let as1 = UVar Zero : shiftUs Zero as
                                    pas1 = PNCons PNVar (parNomShiftsExt Zero as pas)
                                 in PNMatchLit (parNomSubstParamsUs2 as1 arms pas1 pa) (parNomSubstParams2 as1 def pas1 pd)
    PNCaseR ps palts -> case u of
        UCaseR s alts -> PNCaseR (parNomSubstParams2 as s pas ps) (parNomSubstParamsUs2 as alts pas palts)
    PNFamily pus -> case u of UFam _ args -> PNFamily (parNomSubstParamsUs2 as args pas pus)
    PNFamilyBeta (Is rules) (Is rhs) (Is env2) chosen steps chosen2 -> case u of
        UFam _ args -> case parNomTargets as pas of
            Is bs -> case parNomTargets args steps of
                Is args2 -> case substParamsComposeU bs env2 (eraseTy rhs) of
                    Refl ->
                        PNFamilyBeta
                            (Is rules)
                            (Is rhs)
                            (Is (substParamsUs bs env2))
                            (substParamsOrdered as rules args chosen)
                            (parNomSubstParamsUs2 as args pas steps)
                            (substParamsOrdered bs rules args2 chosen2)
    PNFix pb -> case u of
        UFix b ->
            PNFix (parNomSubstParams2 (UVar Zero : shiftUs Zero as) b (PNCons PNVar (parNomShiftsExt Zero as pas)) pb)
    PNBeta pb pa -> case u of
        UApp (ULam b) x -> case parNomTargets as pas of
            Is bs -> case parNomTarget b pb of
                Is b' -> case parNomTarget x pa of
                    Is x' -> case substParamsSubstAtU Zero bs x' b' of
                        Refl ->
                            PNBeta
                                (parNomSubstParams2 (UVar Zero : shiftUs Zero as) b (PNCons PNVar (parNomShiftsExt Zero as pas)) pb)
                                (parNomSubstParams2 as x pas pa)
    PNMatch pus palts -> case u of
        UCase (UCon _ i us) alts -> case parNomTargets as pas of
            Is bs -> case parNomTargets us pus of
                Is us' -> case parNomTargets alts palts of
                    Is alts' -> case substParamsApplyU bs (nthU alts' i) us' of
                        Refl -> case substParamsNthU bs alts' i of
                            Refl -> PNMatch (parNomSubstParamsUs2 as us pas pus) (parNomSubstParamsUs2 as alts pas palts)
    PNMatchR pus palts -> case u of
        UCaseR (UCon _ i us) alts -> case parNomTargets as pas of
            Is bs -> case parNomTargets us pus of
                Is us' -> case parNomTargets alts palts of
                    Is alts' -> case substParamsApplyU bs (nthU alts' i) us' of
                        Refl -> case substParamsNthU bs alts' i of
                            Refl -> PNMatchR (parNomSubstParamsUs2 as us pas pus) (parNomSubstParamsUs2 as alts pas palts)
    PNUnroll pb -> case u of
        UFix b -> case parNomTargets as pas of
            Is bs -> case parNomTarget b pb of
                Is b' -> case substParamsSubstAtU Zero bs (UFix b') b' of
                    Refl ->
                        PNUnroll
                            (parNomSubstParams2 (UVar Zero : shiftUs Zero as) b (PNCons PNVar (parNomShiftsExt Zero as pas)) pb)

-- | 'parNomSubstParams2' on lists.
parNomSubstParamsUs2 ::
    foreach (as :: List U) (us :: List U) ->
    ParsNom sig as bs ->
    ParsNom sig us vs ->
    ParsNom sig (substParamsUs as us) (substParamsUs bs vs)
parNomSubstParamsUs2 _ [] _ PNNil = PNNil
parNomSubstParamsUs2 as (u : us) pas (PNCons pu pus) =
    PNCons (parNomSubstParams2 as u pas pu) (parNomSubstParamsUs2 as us pas pus)

-- | Multi-step nominal reduction lifts through fixed simultaneous substitution.
starNomSubstParamsBody ::
    foreach (as :: List U) (u :: U) ->
    ParNomStar sig u v ->
    ParNomStar sig (substParamsU as u) (substParamsU as v)
starNomSubstParamsBody _ _ StarRefl = StarRefl
starNomSubstParamsBody as u (StarStep p rest) = case parNomTarget u p of
    Is u1 -> StarStep (parNomSubstParams2 as u (parNomRefls as) p) (starNomSubstParamsBody as u1 rest)

-- | Multi-step simultaneous parameter reduction lifts through a fixed body.
starNomSubstParamsEnv ::
    foreach (as :: List U) (u :: U) ->
    Star (ParsNom sig) as bs ->
    ParNomStar sig (substParamsU as u) (substParamsU bs u)
starNomSubstParamsEnv _ _ StarRefl = StarRefl
starNomSubstParamsEnv as u (StarStep pas rest) = case parNomTargets as pas of
    Is as1 -> StarStep (parNomSubstParams2 as u pas (parNomRefl u)) (starNomSubstParamsEnv as1 u rest)

{- | Two-sided multi-step simultaneous vector substitution for 'ParNomStar'
(combining Lemma C.51 and Lemma C.52).
-}
starNomSubstParams2 ::
    foreach (as :: List U) (u :: U) (v :: U) ->
    Star (ParsNom sig) as bs ->
    ParNomStar sig u v ->
    ParNomStar sig (substParamsU as u) (substParamsU bs v)
starNomSubstParams2 as u v pas pu =
    starTrans (starNomSubstParamsBody as u pu) (starNomSubstParamsEnv as v pas)

--------------------------------------------------------------------------------
-- Lemma C.57: Lambda-head preservation under ParNomStar
--------------------------------------------------------------------------------

-- | Result of 'fromLamNom' (Appendix C, Lemma C.57).
data FromLamNom (sig :: Sig) (b :: U) (u :: U) where
    FromLamNom :: ParNomStar sig b b' -> FromLamNom sig b (ULam b')

{- | Lemma C.57 (@lambda@-reduction): every multi-step nominal reduction from
@ULam b@ stays a lambda @ULam b'@ with @b ~>* b'@.
-}
fromLamNom :: ParNomStar sig (ULam b) u -> FromLamNom sig b u
fromLamNom StarRefl = FromLamNom StarRefl
fromLamNom (StarStep (PNLam pb) rest) = case fromLamNom rest of
    FromLamNom sb -> FromLamNom (StarStep pb sb)

-- | Two 'ParNom'-joinable lambdas have joinable bodies (corollary of Lemma C.57).
lamJoinNom :: JoinNom sig (ULam b1) (ULam b2) -> JoinNom sig b1 b2
lamJoinNom (MkJoin s1 s2) = case fromLamNom s1 of
    FromLamNom sb1 -> case fromLamNom s2 of
        FromLamNom sb2 -> MkJoin sb1 sb2
