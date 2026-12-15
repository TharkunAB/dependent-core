{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime sorts for formation and elimination of functions and packages.
module DHCore.Dep.Regularity (lowerTermResult, lowerFreshTerm, lambdaResult, retainedResult, openResult, openSomeResult, schemaResult, appResult, appRetResult, appTypeResult, appCoResult, appRCoResult, subMultRuntime, cappKindWf, cappKindWfLocal) where

import DHCore.Dep.Context
import DHCore.Dep.Fresh (FreshTy, freshIndepTy)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Rel (relWkWfKind)
import DHCore.Dep.Retained (RetFunView (..), mkRetFun (..), retFunView)
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), kindSubst, runtimeSubst, wfKindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The erased type used in unused substitution components.
type Unit = unitBody

type Lower = 'Repl Unit (RANom (CoRefl Unit)) (ETy Unit)

{- Note [Drop fresh term binder with a dummy fixpoint]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'lowerTermResult' eliminates an unused 'ETerm a' binder from the runtime sort
of a type @b@ using 'freshIndepTy' and 'runtimeSubst'. Because index 0 is
fresh in @b@, the substituted expression is never hit during 'runtimeSubst',
but 'Subst.under' and 'Subst.relSub' still shift the expression and weaken its
typing derivation when crossing binders inside @b@.

Passing the actual bound expression @e@ of an 'ELet' (for example a shared
proof group) forces 'derivSize' to shift @e@ and weaken its typing derivation
at every binder inside @b@. Callers that hold @ka :: HasKind sig g a KType@
therefore use 'lowerFreshTerm', which supplies the constant-size dummy witness
@EFix a (EVar Zero)@.
-}

-- | Remove a fresh ordinary binder with an actual typed argument.
lowerTermResult ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) (e :: Expr) ->
    FreshTy Zero b -> HasTypeM m sig g e a -> RuntimeType sig (ETerm a : g) h b -> SomeRuntimeType sig g (lowerTy b)
lowerTermResult sig g a b e fresh de kb = case freshIndepTy @(termRepl e) @Lower fresh of
    Refl -> SomeRuntimeType (runtimeSubst sig Zero (ETerm a : g) g (RANom (CoRefl unitBody)) e b (SZ (Is (ETerm a)) (HitTerm (Is e) de)) kb)

{- | Remove a fresh ordinary binder using a constant-size dummy witness of type @a@.
See Note [Drop fresh term binder with a dummy fixpoint].
-}
lowerFreshTerm ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) ->
    HasKind sig g a KType ->
    FreshTy Zero b ->
    RuntimeType sig (ETerm a : g) h b ->
    SomeRuntimeType sig g (lowerTy b)
lowerFreshTerm sig g a b ka fresh kb =
    lowerTermResult sig g a b (EFix a (EVar Zero)) fresh (TyFix ka (TyVar EHere)) kb

-- | Construct the kind of an ordinary lambda result.
lambdaResult ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    IsConcreteRep r1 ->
    HasKind sig g a (KTy KClassSort (TTypeHead s1 r1)) ->
    RuntimeType sig g (TTypeHead s2 r2) (lowerTy b) ->
    HasKind sig g (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead s1 r1) (TTypeHead s2 r2) a (lowerTy b)) KType
lambdaResult _ _ _ _ _ _ kpi cr1 ka (RuntimeType kr2 kb) =
    KArr (KTm TyMatch (liftedResult KMatchability) Refl) kpi (isConcreteRepKind cr1) kr2 ka kb

-- | Construct the kind of a retained lambda after its visibility normalization.
retainedResult ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g a KType ->
    HasKind sig (ERet a : g) b KType ->
    HasKind sig g (mkRetFun tm vis mp a b) KType
retainedResult sig g tm vis mp a b kpi ka kb = case retFunView tm vis mp a b of
    KeptRetained -> KPi Refl kpi ka kb
    RequiredUnused fresh ->
        let e = EFix a (EVar Zero)
         in case freshIndepTy @(termRepl (EFix a (EVar Zero))) @Lower fresh of
                Refl -> kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) kpi ka (kindSubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e b (SZ (Is (ERet a)) (HitRet (Is e) (TyFix ka (TyVar EHere)))) kb)

-- | Drop both binders from the runtime sort of an existential eliminator.
openResult ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (b :: Ty) (w :: Ty) (hr :: Ty) (r :: Ty) ->
    HasKind sig (EType k : g) b KType ->
    HasKind sig g w k ->
    RuntimeType sig (ETerm b : EType k : g) (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) ->
    RuntimeType sig g hr r
openResult sig g k b w hr r kb kw body =
    let e = EFix b (EVar Zero)
     in case substShiftTy Zero (termRepl e) (shiftTy Zero hr) of
            Refl -> case substShiftTy Zero (typeRepl w) hr of
                Refl -> case substShiftTy Zero (termRepl e) (shiftTy Zero r) of
                    Refl -> case substShiftTy Zero (typeRepl w) r of
                        Refl ->
                            runtimeSubst
                                sig
                                Zero
                                (EType k : g)
                                g
                                (RANom (CoRefl unitBody))
                                (unreflect w)
                                (shiftTy Zero r)
                                (SZ (Is (EType k)) (HitType (Is w) kw))
                                (runtimeSubst sig Zero (ETerm b : EType k : g) (EType k : g) (RANom (CoRefl unitBody)) e (shiftTy Zero (shiftTy Zero r)) (SZ (Is (ETerm b)) (HitTerm (Is e) (TyFix kb (TyVar EHere)))) body)

-- | Drop both binders from a wrapped runtime sort of an existential eliminator.
openSomeResult ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (b :: Ty) (w :: Ty) (r :: Ty) ->
    HasKind sig (EType k : g) b KType ->
    HasKind sig g w k ->
    SomeRuntimeType sig (ETerm b : EType k : g) (shiftTy Zero (shiftTy Zero r)) ->
    SomeRuntimeType sig g r
openSomeResult sig g k b w r kb kw (SomeRuntimeType body) =
    let e = EFix b (EVar Zero)
     in case substShiftTy Zero (termRepl e) (shiftTy Zero r) of
            Refl -> case substShiftTy Zero (typeRepl w) r of
                Refl ->
                    SomeRuntimeType
                        ( runtimeSubst
                            sig
                            Zero
                            (EType k : g)
                            g
                            (RANom (CoRefl unitBody))
                            (unreflect w)
                            (shiftTy Zero r)
                            (SZ (Is (EType k)) (HitType (Is w) kw))
                            (runtimeSubst sig Zero (ETerm b : EType k : g) (EType k : g) (RANom (CoRefl unitBody)) e (shiftTy Zero (shiftTy Zero r)) (SZ (Is (ETerm b)) (HitTerm (Is e) (TyFix kb (TyVar EHere)))) body)
                        )

-- | Instantiate a well-kinded schema by a checked witness.
schemaResult ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (b :: Ty) (w :: Ty) ->
    HasKind sig (EType k : g) b KType -> HasKind sig g w k -> HasKind sig g (instTy b w) KType
schemaResult sig g k b w kb kw =
    kindSubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect w) b (SZ (Is (EType k)) (HitType (Is w) kw)) kb

-- | Extract the runtime result of ordinary application.
appResult :: RuntimeType sig g TypeHeadLifted (TArr tm m mp h1 h2 a b) -> RuntimeType sig g h2 b
appResult (RuntimeType _ (KArr _ _ _ kr2 _ kb)) = RuntimeType kr2 kb

-- | Instantiate a retained function body by its checked argument.
appRetResult ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) (e :: Expr) ->
    HasTypeM m sig g e a -> RuntimeType sig g TypeHeadLifted (TPi tm vis mp a b) -> HasKind sig g (instTm b e) KType
appRetResult sig g a b e de (RuntimeType _ (KPi _ _ _ kb)) =
    kindSubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e b (SZ (Is (ERet a)) (HitRet (Is e) de)) kb

-- | Instantiate a universal type by a checked type argument.
appTypeResult ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (b :: Ty) (t :: Ty) ->
    HasKind sig g t k -> RuntimeType sig g TypeHeadLifted (TAll tm m k b) -> HasKind sig g (instTy b t) KType
appTypeResult sig g k b t kt (RuntimeType _ (KAll _ _ kb)) = schemaResult sig g k b t kb kt

-- | Instantiate a nominal equality binder.
appCoResult ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (z :: Ty) (b :: Ty) (c :: Co) ->
    CoHas sig g c a z -> RuntimeType sig g TypeHeadLifted (TCoArr k1 k2 a z b) -> HasKind sig g (instCo b c) KType
appCoResult sig g a z b c dc (RuntimeType _ (KCoArr _ _ _ _ kb)) = kindSubst sig Zero (ECoer a z : g) g (RANom c) (ETy unitBody) b (SZ (Is (ECoer a z)) (HitCoer (Is c) dc)) kb

-- | Instantiate a representational equality binder.
appRCoResult ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (z :: Ty) (b :: Ty) (c :: RCo) ->
    RCoHas sig g c a z -> RuntimeType sig g TypeHeadLifted (TCoArrR a z b) -> HasKind sig g (instRCo b c) KType
appRCoResult sig g a z b c dc (RuntimeType _ (KCoArrR _ _ kb)) = kindSubst sig Zero (ECoerR a z : g) g (RARep c) (ETy unitBody) b (SZ (Is (ECoerR a z)) (HitRep (Is c) dc)) kb

-- | Transport a runtime result sort across a directed sub-multiplicity coercion.
subMultRuntime ::
    foreach (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) ->
    SomeRuntimeType sig g t1 ->
    SubMultHas sig g sc t1 t2 ->
    SomeRuntimeType sig g t2
subMultRuntime _ _ _ r1 SMRefl = r1
subMultRuntime _ _ _ _ (SMOne km kw (RuntimeType kr1 ka) (RuntimeType kr2 kb)) =
    SomeRuntimeType (liftedResult (KArr km kw kr1 kr2 ka kb))
subMultRuntime _ _ _ _ (SMArr km kpi _ (RuntimeType kr1 ka2) _ (RuntimeType kr2 kb2) _ _) =
    SomeRuntimeType (liftedResult (KArr km kpi kr1 kr2 ka2 kb2))
subMultRuntime _ _ _ _ (SMAll km wk _ kb2 _) = SomeRuntimeType (liftedResult (KAll km wk kb2))
subMultRuntime _ _ _ _ (SMPi _ c2 kpi ka _ kb2 _) = SomeRuntimeType (liftedResult (KPi c2 kpi ka kb2))
subMultRuntime sig g (SMCoTrans c1 c2) r1 (SMTrans d1 d2) =
    subMultRuntime sig g c2 (subMultRuntime sig g c1 r1 d1) d2

-- | Regularity for 'KCApp' (Pico Lemma C.43, Eisenberg's thesis p. 234).
cappKindWf ::
    foreach (sig :: Sig) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) (k :: Kind) (co :: Co) ->
    WfKind sig g (KCoFun t1 t2 k) ->
    CoHas sig (relCtx g) co t1 t2 ->
    WfKind sig (relCtx g) (substKind Zero (coerRepl co) k)
cappKindWf sig g t1 t2 k co wk dc = case relWkWfKind g wk of
    WfKCoFun _ _ wk2 _ ->
        wfKindSubst
            sig
            Zero
            (ECoer t1 t2 : relCtx g)
            (relCtx g)
            (RANom co)
            (ETy unitBody)
            k
            (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) dc))
            wk2

-- | Regularity for 'KCApp' when the coercion argument is checked directly in @g@.
cappKindWfLocal ::
    foreach (sig :: Sig) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) (k :: Kind) (co :: Co) ->
    WfKind sig g (KCoFun t1 t2 k) ->
    CoHas sig g co t1 t2 ->
    WfKind sig g (substKind Zero (coerRepl co) k)
cappKindWfLocal sig g t1 t2 k co (WfKCoFun _ _ wk2 _) dc =
    wfKindSubst
        sig
        Zero
        (ECoer t1 t2 : g)
        g
        (RANom co)
        (ETy unitBody)
        k
        (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) dc))
        wk2
