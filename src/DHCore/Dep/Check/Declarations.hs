{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Instantiate a checked family branch at arguments in an arbitrary context.
module DHCore.Dep.Check.Declarations (EndKinds (..), InstKind (..), AnyEndKinds (..), familyKinds, idxFamilyKinds, idxFamilyResKind, newtypeKinds, instantiateKind, instantiateAnyKind) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Context (Insert (..), kindOfD)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), patternArgs (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Fixed (fixedTy)
import DHCore.Dep.Meta (kArgsToKind)
import DHCore.Dep.Sig (Is (..), lookupVal)
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), kindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing hiding (familyRulesAt)
import DHCore.Dep.Weaken (kindWk)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A schema together with its kinding derivation.
data Scheme sig ps where
    Scheme :: foreach (t :: Ty) -> HasKind sig ps t KType -> Scheme sig ps

generalKind ::
    forall sig.
    foreach (ps :: List Entry) (ks :: List Kind) (t :: Ty) ->
    WfKinds sig ps ks -> HasKind sig (paramCtxAcc ps ks) t KType -> Scheme sig ps
generalKind _ [] t WfKindsNil h = Scheme t h
generalKind ps (k : ks) t (WfKindsCons wk _ rest) h = case generalKind (EType k : ps) ks t rest h of
    Scheme body hb -> Scheme (TAll ModeP (TTm (EMatch Unmatchable)) k body) (KAll (KTm TyMatch (liftedResult KMatchability) Refl) wk hb)

-- | Weaken a closed type without changing its syntax.
raiseClosed ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    shiftTy Zero t :~: t -> HasKind sig [] t KType -> HasKind sig g t KType
raiseClosed _ [] _ _ h = h
raiseClosed sig (_ : g) t eq h = case eq of
    Refl -> kindWk sig Zero g t InsZ (raiseClosed sig g t Refl h)

-- | Instantiate one quantified type for each checked argument.
applyTypes ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (ts :: List Ty)
        (ks :: List Kind)
        (env :: List Ty)
        (schema :: Ty)
        (want :: Ty) ->
    KArgs sig g ts ks env -> HasKind sig g schema KType -> Maybe (HasKind sig g want KType)
applyTypes _ _ [] [] _ t want KArgsNil h = eqTy t want >>=? \Refl -> Just h
applyTypes sig g (t : ts) (k : ks) env (TAll _ _ dom body) want (KArgsCons kt tailArgs) (KAll _ _ h) =
    eqKind (substParamsKind env k) dom >>=? \Refl ->
        applyTypes
            sig
            g
            ts
            ks
            (t : env)
            (instTy body t)
            want
            tailArgs
            ( kindSubst
                sig
                Zero
                (EType dom : g)
                g
                (RANom (CoRefl unitBody))
                (unreflect t)
                body
                (SZ (Is (EType dom)) (HitType (Is t) kt))
                h
            )
applyTypes _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiate the stored generic derivation; equality checks validate the computed index.
instantiateKind ::
    foreach (sig :: Sig) (g :: List Entry) (binds :: List Kind) (ts :: List Ty) (rhs :: Ty) ->
    WfKinds sig [] binds ->
    HasKind sig (paramCtx binds) rhs KType ->
    KArgs sig g ts binds [] ->
    Maybe (HasKind sig g (substParams (revTys ts) rhs) KType)
instantiateKind sig g binds ts rhs wb hk ka =
    case generalKind [] binds rhs wb hk of
        Scheme schema hs ->
            I.elaborateTy Zero Zero schema >>=? \(I.ImageTy (Is tree) Refl) ->
                applyTypes
                    sig
                    g
                    ts
                    binds
                    []
                    schema
                    (substParams (revTys ts) rhs)
                    ka
                    (raiseClosed sig g schema (fixedTy Zero tree) hs)

-- | An instantiated type together with its recovered kind derivation.
data InstKind sig g t where
    InstKind :: foreach (k :: Kind) -> HasKind sig g t k -> InstKind sig g t

-- | Instantiate a generic kind derivation at an arbitrary result kind.
instantiateAnyKind ::
    foreach (sig :: Sig) (g :: List Entry) (binds :: List Kind) (ts :: List Ty) (rhs :: Ty) (k :: Kind) ->
    WfKinds sig [] binds ->
    WfResultKind sig (paramCtx binds) k ->
    HasKind sig (paramCtx binds) rhs k ->
    KArgs sig g ts binds [] ->
    Maybe (InstKind sig g (substParams (revTys ts) rhs))
instantiateAnyKind sig g binds ts rhs k wb wrk hk ka =
    case generalKind [] binds (TCoArr k k rhs rhs TMatchability) wb (KCoArr wrk wrk hk hk KMatchability) of
        Scheme schema hs ->
            I.elaborateTy Zero Zero schema >>=? \(I.ImageTy (Is tree) Refl) ->
                applyTypes
                    sig
                    g
                    ts
                    binds
                    []
                    schema
                    (TCoArr (substParamsKind (revTys ts) k) (substParamsKind (revTys ts) k) (substParams (revTys ts) rhs) (substParams (revTys ts) rhs) TMatchability)
                    ka
                    (raiseClosed sig g schema (fixedTy Zero tree) hs)
                    >>=? \(KCoArr _ _ h _ _) -> case kindOfD sig g (substParams (revTys ts) rhs) h of
                        Is k' -> Just (InstKind k' h)

familyRulesAt ::
    foreach (mode :: FamilyMode) ->
    WfDecls sig ds ->
    Lookup ds f (MkFamilyDecl ks mode rules) ->
    WfFamilyRules sig ks (executableRules mode rules)
familyRulesAt (RegisteredNeutral _) _ _ = WfRulesNil
familyRulesAt OpenEquations (WfDeclsFamily _ _ wr _) LHere = wr
familyRulesAt ClosedEquations (WfDeclsFamily _ _ wr _) LHere = wr
familyRulesAt mode ws (LThere l) = case ws of
    WfDeclsCons _ _ ws' -> familyRulesAt mode ws' l
    WfDeclsCoCons _ _ ws' -> familyRulesAt mode ws' l
    WfDeclsNew _ ws' -> familyRulesAt mode ws' l
    WfDeclsFamily _ _ _ ws' -> familyRulesAt mode ws' l
    WfDeclsIdxFamily _ _ _ _ _ ws' -> familyRulesAt mode ws' l

-- | The two endpoints of a lifted coercion have kind Type.
data EndKinds sig g a b where
    EndKinds :: HasKind sig g a KType -> HasKind sig g b KType -> EndKinds sig g a b

-- | The two endpoints of an index-valued coercion carry arbitrary kinds.
data AnyEndKinds sig g a b where
    AnyEndKinds :: InstKind sig g a -> InstKind sig g b -> AnyEndKinds sig g a b

data IdxFamilyWf sig ks res mode rules where
    IdxFamilyWf ::
        WfKinds sig [] ks ->
        HasKind sig (paramCtx ks) res KType ->
        WfIdxFamilyRules sig ks res (executableRules mode rules) ->
        IdxFamilyWf sig ks res mode rules

idxFamilyAt ::
    foreach (mode :: FamilyMode) ->
    WfDecls sig ds ->
    Lookup ds f (MkIdxFamilyDecl ks res mode rules) ->
    IdxFamilyWf sig ks res mode rules
idxFamilyAt (RegisteredNeutral _) (WfDeclsIdxFamily wk kr _ _ _ _) LHere = IdxFamilyWf wk kr WfIdxRulesNil
idxFamilyAt OpenEquations (WfDeclsIdxFamily wk kr _ _ wr _) LHere = IdxFamilyWf wk kr wr
idxFamilyAt ClosedEquations (WfDeclsIdxFamily wk kr _ _ wr _) LHere = IdxFamilyWf wk kr wr
idxFamilyAt mode ws (LThere l) = case ws of
    WfDeclsCons _ _ ws' -> idxFamilyAt mode ws' l
    WfDeclsCoCons _ _ ws' -> idxFamilyAt mode ws' l
    WfDeclsNew _ ws' -> idxFamilyAt mode ws' l
    WfDeclsFamily _ _ _ ws' -> idxFamilyAt mode ws' l
    WfDeclsIdxFamily _ _ _ _ _ ws' -> idxFamilyAt mode ws' l

-- | Instantiate the declared lifted result type of an index-valued family.
idxFamilyResKind ::
    forall {f} {ks} {res} {mode} {rules}.
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
    KArgs sig g ts ks [] ->
    Maybe (HasKind sig g (substParams (revTys ts) res) KType)
idxFamilyResKind sig g ts ws l ka = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res mode _) -> case idxFamilyAt mode ws l of
        IdxFamilyWf wk kr _ -> instantiateKind sig g ks ts res wk kr ka

data IdxRuleKind sig ks res binds ps rhs where
    IdxRuleKind ::
        WfKinds sig [] binds ->
        KArgs sig (paramCtx binds) (patternArgs Zero ps) ks [] ->
        HasKind sig (paramCtx binds) rhs (KVal (substParams (revTys (patternArgs Zero ps)) res)) ->
        IdxRuleKind sig ks res binds ps rhs

idxRuleKindAt :: WfIdxFamilyRules sig ks res rules -> Lookup rules i (MkFamilyRule binds ps rhs) -> IdxRuleKind sig ks res binds ps rhs
idxRuleKindAt wr LHere = case wr of
    WfIdxRulesCons wb _ lhs hk _ _ -> IdxRuleKind wb lhs hk
idxRuleKindAt wr (LThere l) = case wr of
    WfIdxRulesCons _ _ _ _ _ wr' -> idxRuleKindAt wr' l

-- | Recover the two kinds from a checked index-valued family rule and the actual captures.
idxFamilyKinds ::
    forall {ks} {res} {mode} {rules} {ps} {binds} {rhs} {i}.
    foreach (sig :: Sig) (g :: List Entry) (f :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
    Lookup (executableRules mode rules) i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    Maybe (AnyEndKinds sig g (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs))
idxFamilyKinds sig g f ts ws l li ka = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case idxFamilyAt mode ws l of
            IdxFamilyWf wks kres wr -> case idxRuleKindAt wr li of
                IdxRuleKind wb lhs hk ->
                    instantiateKind sig (paramCtx binds) ks (patternArgs Zero ps) res wks kres lhs >>=? \kresPat ->
                        instantiateAnyKind sig g binds ts (TFam f (patternArgs Zero ps)) (kVal (substParams (revTys (patternArgs Zero ps)) res)) wb (WRKBind (wfKTyLifted kresPat)) (KIdxFamily l lhs kresPat) ka >>=? \kl ->
                            instantiateAnyKind sig g binds ts rhs (kVal (substParams (revTys (patternArgs Zero ps)) res)) wb (WRKBind (wfKTyLifted kresPat)) hk ka >>=? \kr ->
                                Just (AnyEndKinds kl kr)

data RuleKind sig ks binds ps rhs where
    RuleKind ::
        WfKinds sig [] binds ->
        KArgs sig (paramCtx binds) (patternArgs Zero ps) ks [] ->
        HasKind sig (paramCtx binds) rhs KType ->
        RuleKind sig ks binds ps rhs

ruleKindAt :: WfFamilyRules sig ks rules -> Lookup rules i (MkFamilyRule binds ps rhs) -> RuleKind sig ks binds ps rhs
ruleKindAt wr LHere = case wr of
    WfRulesCons wb _ lhs hk _ _ -> RuleKind wb lhs hk
ruleKindAt wr (LThere l) = case wr of
    WfRulesCons _ _ _ _ _ wr' -> ruleKindAt wr' l

-- | Recover the two kinds from a checked family rule and the actual captures.
familyKinds ::
    forall {ks} {mode} {rules} {ps} {binds} {rhs} {i}.
    foreach (sig :: Sig) (g :: List Entry) (f :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig f (MkFamilyDecl ks mode rules) ->
    Lookup (executableRules mode rules) i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    Maybe (EndKinds sig g (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs))
familyKinds sig g f ts ws l li ka = case lookupVal sig l of
    Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case ruleKindAt (familyRulesAt mode ws l) li of
            RuleKind wb lhs hk ->
                instantiateKind sig g binds ts (TFam f (patternArgs Zero ps)) wb (KFamily l lhs) ka >>=? \kl ->
                    instantiateKind sig g binds ts rhs wb hk ka >>=? \kr -> Just (EndKinds kl kr)

newAt :: WfDecls sig ds -> Lookup ds d (MkNewDecl ks rep) -> WfNew sig ks rep
newAt ws LHere = case ws of
    WfDeclsNew w _ -> w
newAt ws (LThere l) = case ws of
    WfDeclsNew _ ws' -> newAt ws' l
    WfDeclsCons _ _ ws' -> newAt ws' l
    WfDeclsCoCons _ _ ws' -> newAt ws' l
    WfDeclsFamily _ _ _ ws' -> newAt ws' l
    WfDeclsIdxFamily _ _ _ _ _ ws' -> newAt ws' l

-- | Instantiate a checked newtype representation at the actual parameters.
newtypeKinds ::
    forall {ks} {rep}.
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig d (MkNewDecl ks rep) ->
    KArgs sig g ts ks [] ->
    Maybe (EndKinds sig g (tConApp d ts) (substParams (revTys ts) rep))
newtypeKinds sig g d ts ws l ka = case lookupVal sig l of
    Is (MkNewDecl ks rep) -> case newAt ws l of
        WfNew wb hk _ ->
            instantiateKind sig g ks ts rep wb hk ka >>=? \kr ->
                Just (EndKinds (kArgsToKind d ts ks Refl l ka) kr)
