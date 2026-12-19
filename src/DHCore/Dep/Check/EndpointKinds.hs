{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Recover endpoint kinds from coercion evidence in the original typing context.
module DHCore.Dep.Check.EndpointKinds (FoundEntry (..), SynthKind (..), kindFromEntry, termFromKind, Entries, End (..), localEnd, kcoEnd, nominalEnd, repEnd, appKind, functionKind, instKind, instantiateForall, instantiateForallBody, instantiateFun, instantiateNomCo, fromField, rightField, NthOrigin (..), nthOrigin, projectSpine, projectPromoted, canonical, hasKindWfResultKind, hasKindWfKind, funDomain, funMultKind, arrCodomain, indexDomain) where

import Control.Applicative ((<|>))
import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Check.Declarations (AnyEndKinds (..), EndKinds (..), InstKind (..), familyKinds, idxFamilyKinds, newtypeKinds)
import DHCore.Dep.Check.FieldKinds (FieldKind (..), Project, fieldKind, repProjection, rightFieldKind)
import DHCore.Dep.Check.RetainedKinds (castBodyKind, castCoArrBodyKind, domainKind, multKind, retainedKind)
import DHCore.Dep.Context (Insert (..), Relax (..), coEnds, coEndsArgs, entryAt, funParts, isConSpineVal, kcoEnds, kindOfD, rcoEnds, relaxAll, relaxRel, tConSpineSound, typeOfD)
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Fresh (FreshDecision (..), freshDecisionTy, letIndexAdjustLamBody)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Fixed (fixedK)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..), lookupEntryWf)
import DHCore.Dep.Meta (kArgsToKind, kindToKArgs, kindedCanon, unreflectTyping)
import DHCore.Dep.Regularity (cappKindWf)
import DHCore.Dep.Rel (relWkCo, relWkKCo, relWkKind, relWkRuntime, relWkWfKind, relWkWfResultKind, wfKindValHead)
import DHCore.Dep.Retained (canonicalRetained, lowerFresh, mkRetFun)
import DHCore.Dep.Sig (AlgDecl (..), Found (..), LookupAlg (..), lookupAt, typeRetKindDec)
import DHCore.Dep.SourceRegularity (sourceResultForm, sourceRuntime)
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), adjustAllBodyKind, adjustCoFunBodyWfKind, adjustCoLamBodyTy, adjustFixBodyTy, adjustFunBodyWfKind, adjustLamBodyTyFresh, adjustLamRBodyTy, adjustTLamBodyTy, kindSubst, wfKindSubst)
import DHCore.Dep.Syntax hiding (instKind)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (wfKindWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | An entry with its types raised into the use context.
data FoundEntry (g :: List Entry) (x :: Nat) where
    FoundEntry :: foreach (en :: Entry) -> LookupEntry g x en -> FoundEntry g x

-- | A type with its synthesized kind.
data SynthKind (sig :: Sig) (g :: List Entry) (t :: Ty) where
    SynthKind :: foreach (k :: Kind) -> HasKind sig g t k -> SynthKind sig g t

-- | Extract the type-level sort head from a runtime type witness.
runtimeHead :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> RuntimeType sig g h t -> Is h
runtimeHead sig g t (RuntimeType _ kt) = case kindOfD sig g t kt of
    Is (KTy KClassSort h) -> Is h

{- Note [Classifying a retained variable of function type]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A type with a 'KArr' derivation has a lifted runtime head at its
binder and at each use.

Follow the exact lookup path and inspect the original runtime witness.
Demand both endpoint sort heads as 'kindWk' does. Record only the
function shape. When a caller needs the proof, 'lookupEntryWf'
replays the same path and weakens the original witness at each binder.
-}

-- | Shifting a retained function preserves its outer constructor.
data RetFunction (en :: Entry) where
    RetFunction :: RetFunction (ERet (TArr tm mf mp h1 h2 a b))

-- | Classify a variable's ordinary function type from its original evidence.
lookupFunctionRuntime ::
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x en ->
    Maybe (RetFunction en)
lookupFunctionRuntime [] EmptyCtx l = case l of {}
lookupFunctionRuntime (en : _) (ExtendCtx checked _) EHere = case en of
    ERet t -> case checked of
        RetEntry (SomeRuntimeType (RuntimeType _ kt)) -> case t of
            TArr _ _ _ aHead bHead _ _ -> case kt of
                KArr{} -> case (aHead, bHead) of
                    (TTypeHead _ _, TTypeHead _ _) -> Just RetFunction
                    _ -> Nothing
            _ -> Nothing
    _ -> Nothing
lookupFunctionRuntime (_ : g) (ExtendCtx _ wg) (EThere l) =
    lookupFunctionRuntime g wg l >>=? \RetFunction -> Just RetFunction

-- | Recover the occurrence proof only when a caller demands the runtime witness.
functionRuntime ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x (ERet (TArr tm mf mp h1 h2 a b)) ->
    RuntimeType sig g TypeHeadLifted (TArr tm mf mp h1 h2 a b)
functionRuntime sig g wg l = case lookupEntryWf sig g wg l of
    RetEntry (SomeRuntimeType rt@(RuntimeType _ KArr{})) -> rt

-- | Kinding of a variable supplied by its existing context entry.
kindFromEntry :: foreach (sig :: Sig) (g :: List Entry) -> WfCtx sig g -> FoundEntry g x -> Maybe (SynthKind sig g (TVar x))
kindFromEntry sig g wg (FoundEntry en l) = case en of
    EType k -> case lookupEntryWf sig g wg l of
        TypeEntry wk -> Just (SynthKind k (KVarT l (wfKindValHead g wk)))
    ETypeR a -> case lookupEntryWf sig g wg l of
        RelevantEntry (SomeRuntimeType rt) -> case runtimeHead sig g a rt of
            Is h -> Just (SynthKind (KTy (KClassVal h) a) (KVarTR l (relWkRuntime g rt)))
    ERet a -> case lookupFunctionRuntime g wg l of
        Just RetFunction ->
            Just (SynthKind (KTy (KClassVal typeHeadLifted) a) (KVarR l (relWkRuntime g (functionRuntime sig g wg l))))
        Nothing -> case lookupEntryWf sig g wg l of
            RetEntry (SomeRuntimeType rt) -> case runtimeHead sig g a rt of
                Is h -> Just (SynthKind (KTy (KClassVal h) a) (KVarR l (relWkRuntime g rt)))
    ETerm a -> case lookupEntryWf sig g wg l of
        TermEntry (SomeRuntimeType rt) -> case runtimeHead sig g a rt of
            Is h -> Just (SynthKind (KTy (KClassVal h) a) (KVarO l (relWkRuntime g rt)))
    ECoer _ _ -> Nothing
    ECoerR _ _ -> Nothing
    ESizeOrd _ -> Nothing
    ESizeSub _ _ -> Nothing

-- | Check whether every entry in @g@ is already relevant (@relCtx g == g@).
ctxAlreadyRel :: foreach (g :: List Entry) -> Maybe (relCtx g :~: g)
ctxAlreadyRel [] = Just Refl
ctxAlreadyRel (EType (KTy KClassSort _) : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (EType (KTy (KClassVal _) _) : _) = Nothing
ctxAlreadyRel (EType (KFun _ _ _) : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (EType (KCoFun _ _ _) : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ETypeR _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ERet _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ECoer _ _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ECoerR _ _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ETerm _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ESizeOrd _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ESizeSub _ _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl

-- | Recover a term derivation in @g@ when a value-kinded type is already relevant in @g@.
termFromKind :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (a :: Ty) -> HasKind sig g t (KTy (KClassVal h) a) -> Maybe (HasTypeM Irrel sig g (unreflect t) a)
termFromKind _ _ (TVar _) _ (KVarTR l _) = Just (TyVarTR l)
termFromKind _ _ (TVar _) _ (KVarR l _) = Just (TyVarR l)
termFromKind _ _ (TVar _) _ (KVarO l _) = Just (TyVar l)
termFromKind _ _ (TLevVal _) _ KLevVal = Just (TyRepIndex IRILevVal KLevVal)
termFromKind _ _ (TRepBoxed _) _ hk@(KRepBoxed _) = Just (TyRepIndex IRIRepBoxed hk)
termFromKind _ _ (TRepScalar _) _ KRepScalar = Just (TyRepIndex IRIRepScalar KRepScalar)
termFromKind _ _ (TRepTuple _) _ hk@(KRepTuple _) = Just (TyRepIndex IRIRepTuple hk)
termFromKind _ _ (TRepSum _) _ hk@(KRepSum _) = Just (TyRepIndex IRIRepSum hk)
termFromKind _ _ (TTm (EMatch _)) _ (KTm TyMatch _ Refl) = Just TyMatch
termFromKind _ _ TMultOne _ KMultOne = Just TyMultOne
termFromKind _ _ TMultMany _ KMultMany = Just TyMultMany
termFromKind sig g (TMultMul p q) _ (KMultMul hp hq) =
    termFromKind sig g p TMultiplicity hp >>=? \dp ->
        termFromKind sig g q TMultiplicity hq >>=? \dq -> Just (TyMultMul dp dq)
termFromKind _ _ TSize0 _ KSize0 = Just TySize0
termFromKind sig g (TSizeUp i) _ (KSizeUp hi) =
    termFromKind sig g i TSize hi >>=? \di -> Just (TySizeUp di)
termFromKind sig g (TSizeMax i j) _ (KSizeMax hi hj) =
    termFromKind sig g i TSize hi >>=? \di ->
        termFromKind sig g j TSize hj >>=? \dj -> Just (TySizeMax di dj)
termFromKind sig g (TSizeFin i) _ (KSizeFin hi) =
    termFromKind sig g i TSize hi >>=? \di -> Just (TySizeFin di)
termFromKind _ _ TSizeInfty _ KSizeInfty = Just TySizeInfty
termFromKind _ _ (TTm (ELit _)) _ (KTm TyLit _ Refl) = Just TyLit
termFromKind _ _ (TFam _ _) _ (KIdxFamily l ka kr) = Just (TyIdxFamily l ka kr)
termFromKind _ g t _ kt = ctxAlreadyRel g >>=? \Refl -> Just (unreflectTyping g t kt)

-- | Recover an unreflected endpoint term for 'CInstR', including a 'CoGRefl' cast under an irrelevant context.
endTerm ::
    foreach (sig :: Sig) (g :: List Entry) (arg :: Co) (t :: Ty) (a :: Ty) ->
    CoHas sig g arg u v ->
    HasKind sig g t (KTy (KClassVal h) a) ->
    End u v t ->
    Maybe (SynthKind sig g a) ->
    Maybe (HasTypeM Irrel sig g (unreflect t) a)
endTerm sig g (CoGRefl t1 c1) _ b (CGRefl kt1 dc1 _) kt RightEnd dom =
    termFromKind sig g (TTm (ECast (unreflect t1) c1)) b kt
        <|> ( case coEnds sig g c1 dc1 of
                Is2 a1 a2 ->
                    eqTy a2 b >>=? \Refl ->
                        termFromKind sig g t1 a1 kt1 >>=? \de1 ->
                            dom >>=? \case
                                SynthKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) kb ->
                                    Just (TyCast de1 dc1 (liftedResult kb))
                                _ -> Nothing
            )
endTerm sig g _ t a _ kt _ _ = termFromKind sig g t a kt

-- | Select one endpoint without checking an unused intermediate type.
type End :: forall k. k -> k -> k -> Type
data End a b result where
    LeftEnd :: End a b a
    RightEnd :: End a b b

type Entries = foreach (g :: List Entry) (i :: Nat) -> Maybe (FoundEntry g i)

choose :: End a b out -> f a -> f b -> f out
choose LeftEnd l _ = l
choose RightEnd _ r = r

reverseEnd :: End a b out -> End b a out
reverseEnd LeftEnd = RightEnd
reverseEnd RightEnd = LeftEnd

lifted :: End a b out -> EndKinds sig g a b -> SynthKind sig g out
lifted end (EndKinds a b) = choose end (SynthKind kType a) (SynthKind kType b)

-- | Apply a checked function to an argument at its actual domain.
appKind :: foreach (a :: Ty) -> SynthKind sig g f -> SynthKind sig g a -> Maybe (SynthKind sig g (TApp f a))
appKind a (SynthKind (KFun _ dom cod) f) (SynthKind k x) =
    eqKind dom k >>=? \Refl ->
        typeRetKindDec cod >>=? \trk -> Just (SynthKind (substKind Zero (typeRepl a) cod) (KApp f x trk))
appKind _ _ _ = Nothing

canonicalRepTys :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (rs :: List Ty) -> Maybe (KRepTys sig g rs)
canonicalRepTys _ _ _ _ [] = Just KRepTysNil
canonicalRepTys sig entries g wg (r : rs) =
    canonical sig entries g wg r >>=? \case
        SynthKind k hr ->
            eqKind k (kVal TRuntimeRep) >>=? \Refl ->
                canonicalRepTys sig entries g wg rs >>=? \rest ->
                    Just (KRepTysCons hr rest)

canonicalUTupleTys :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (rs :: List Ty) (ts :: List Ty) -> Maybe (KUTupleTys sig g rs ts)
canonicalUTupleTys _ _ _ _ [] [] = Just KUTupleTysNil
canonicalUTupleTys sig entries g wg (r : rs) (t : ts) =
    canonical sig entries g wg r >>=? \case
        SynthKind kr hr ->
            eqKind kr (kVal TRuntimeRep) >>=? \Refl ->
                canonical sig entries g wg t >>=? \(SynthKind kt ht) ->
                    eqKind kt (KTy KClassSort (TTypeHead SortType r)) >>=? \Refl ->
                        canonicalUTupleTys sig entries g wg rs ts >>=? \rest ->
                            Just (KUTupleTysCons hr ht rest)
canonicalUTupleTys _ _ _ _ _ _ = Nothing

-- | Reflexivity alone does not establish a kind. Inspect only canonical syntax.
canonical :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: Ty) -> Maybe (SynthKind sig g t)
canonical sig entries g wg (TVar x) = entries g x >>=? kindFromEntry sig g wg
canonical _ _ _ _ TSort = Nothing
canonical sig entries g wg (TTypeHead _ r) =
    canonical sig entries g wg r >>=? \(SynthKind k hr) ->
        eqKind k (kVal TRuntimeRep) >>=? \Refl ->
            Just (SynthKind (KTy KClassSort TSort) (KTypeHead hr))
canonical _ _ _ _ TLevity = Just (SynthKind kType KLevity)
canonical _ _ _ _ (TLevVal _) = Just (SynthKind (kVal TLevity) KLevVal)
canonical _ _ _ _ TRuntimeRep = Just (SynthKind kType KRuntimeRep)
canonical sig entries g wg (TRepBoxed l) =
    canonical sig entries g wg l >>=? \(SynthKind k hl) ->
        eqKind k (kVal TLevity) >>=? \Refl ->
            Just (SynthKind (kVal TRuntimeRep) (KRepBoxed hl))
canonical _ _ _ _ (TRepScalar _) = Just (SynthKind (kVal TRuntimeRep) KRepScalar)
canonical sig entries g wg (TRepTuple rs) =
    canonicalRepTys sig entries g wg rs >>=? \hrs ->
        Just (SynthKind (kVal TRuntimeRep) (KRepTuple hrs))
canonical sig entries g wg (TRepSum rs) =
    canonicalRepTys sig entries g wg rs >>=? \hrs ->
        Just (SynthKind (kVal TRuntimeRep) (KRepSum hrs))
canonical sig entries g wg (TStatePrim s) =
    canonical sig entries g wg s >>=? \(SynthKind k hs) ->
        eqKind k kType >>=? \Refl ->
            Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple []))) (KStatePrim hs))
canonical sig entries g wg (TUnboxedTuple rs ts) =
    canonicalUTupleTys sig entries g wg rs ts >>=? \h ->
        Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple rs))) (KUTuple h))
canonical sig entries g wg (TUnboxedSum rs ts) =
    canonicalUTupleTys sig entries g wg rs ts >>=? \h ->
        Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum rs))) (KUSum h))
canonical _ _ _ _ TMatchability = Just (SynthKind kType KMatchability)
canonical _ _ _ _ TMultiplicity = Just (SynthKind kType KMultiplicity)
canonical _ _ _ _ TMultOne = Just (SynthKind (kVal TMultiplicity) KMultOne)
canonical _ _ _ _ TMultMany = Just (SynthKind (kVal TMultiplicity) KMultMany)
canonical sig entries g wg (TMultMul p q) =
    canonical sig entries g wg p >>=? \(SynthKind kp hp) ->
        eqKind kp (kVal TMultiplicity) >>=? \Refl ->
            canonical sig entries g wg q >>=? \(SynthKind kq hq) ->
                eqKind kq (kVal TMultiplicity) >>=? \Refl ->
                    Just (SynthKind (kVal TMultiplicity) (KMultMul hp hq))
canonical _ _ _ _ TSize = Just (SynthKind kType KSize)
canonical _ _ _ _ TExtSize = Just (SynthKind kType KExtSize)
canonical _ _ _ _ TSize0 = Just (SynthKind (kVal TSize) KSize0)
canonical sig entries g wg (TSolo a) =
    canonical sig entries g wg a >>=? \(SynthKind k ka) ->
        eqKind k kType >>=? \Refl ->
            Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple (liftedRepTy : [])))) (KSolo ka))
canonical sig entries g wg (TSizeUp i) =
    canonical sig entries g wg i >>=? \(SynthKind k hi) ->
        eqKind k (kVal TSize) >>=? \Refl ->
            Just (SynthKind (kVal TSize) (KSizeUp hi))
canonical sig entries g wg (TSizeMax i j) =
    canonical sig entries g wg i >>=? \(SynthKind ki hi) ->
        eqKind ki (kVal TSize) >>=? \Refl ->
            canonical sig entries g wg j >>=? \(SynthKind kj hj) ->
                eqKind kj (kVal TSize) >>=? \Refl ->
                    Just (SynthKind (kVal TSize) (KSizeMax hi hj))
canonical sig entries g wg (TSizeFin i) =
    canonical sig entries g wg i >>=? \(SynthKind k hi) ->
        eqKind k (kVal TSize) >>=? \Refl ->
            Just (SynthKind (kVal TExtSize) (KSizeFin hi))
canonical _ _ _ _ TSizeInfty = Just (SynthKind (kVal TExtSize) KSizeInfty)
canonical sig entries g wg (TSizeLt s i j) =
    canonical sig entries g wg i >>=? \(SynthKind ki hi) ->
        eqKind ki (kVal TSize) >>=? \Refl ->
            canonical sig entries g wg j >>=? \(SynthKind kj hj) ->
                eqKind (sizeSortKind s) kj >>=? \Refl ->
                    Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLt hi hj))
canonical sig entries g wg (TSizeLe s i j) =
    canonical sig entries g wg i >>=? \(SynthKind ki hi) ->
        eqKind (sizeSortKind s) ki >>=? \Refl ->
            canonical sig entries g wg j >>=? \(SynthKind kj hj) ->
                eqKind (sizeSortKind s) kj >>=? \Refl ->
                    Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLe hi hj))
canonical sig entries g wg (TSizeSub a b) =
    canonical sig entries g wg a >>=? \(SynthKind ka ha) ->
        eqKind ka kType >>=? \Refl ->
            canonical sig entries g wg b >>=? \(SynthKind kb hb) ->
                eqKind kb kType >>=? \Refl ->
                    Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeSub ha hb))
canonical sig entries g wg (TDelayed s mf i f) =
    canonical sig entries g wg mf >>=? \(SynthKind km kmf) ->
        eqKind km (kVal TMatchability) >>=? \Refl ->
            canonical sig entries g wg i >>=? \(SynthKind ki hi) ->
                eqKind (sizeSortKind s) ki >>=? \Refl ->
                    canonical sig entries g wg f >>=? \(SynthKind kf hf) ->
                        eqKind (KFun mf (kVal TSize) kType) kf >>=? \Refl ->
                            Just (SynthKind kType (KDelayed kmf hi hf))
canonical sig entries g wg (TSizeArr p b) =
    canonical sig entries g wg p >>=? \(SynthKind kp hp) ->
        eqKind kp (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) >>=? \Refl ->
            canonical sig entries g wg b >>=? \(SynthKind kb hb) ->
                eqKind kb kType >>=? \Refl ->
                    Just (SynthKind kType (KSizeArr hp hb))
canonical _ _ _ _ (TPrim p) = Just (SynthKind (KTy KClassSort (TTypeHead SortType (primRepTy p))) KPrim)
canonical _ _ _ _ (TTm (EMatch _)) = Just (SynthKind (kVal TMatchability) (KTm TyMatch (liftedResult KMatchability) Refl))
canonical sig _ _ _ (TCon d) =
    lookupAt sig d >>=? \(Found decl ld) -> case Is (rigidDecl decl) of
        Is True -> Just (SynthKind (substParamsKind [] (declKind (declParams decl))) (KCon ld))
        Is False -> Nothing
canonical sig entries g wg (TApp f a) = canonical sig entries g wg f >>=? \kf -> canonical sig entries g wg a >>=? appKind a kf
canonical sig entries g wg (TArr _ m mp (TTypeHead s1 r1) (TTypeHead s2 r2) a b) =
    canonical sig entries g wg m >>=? \(SynthKind km flag) ->
        eqKind km (kVal TMatchability) >>=? \Refl ->
            canonical sig entries g wg mp >>=? \(SynthKind kmp' kmp) ->
                eqKind kmp' (kVal TMultiplicity) >>=? \Refl ->
                    canonical sig entries g wg r1 >>=? \(SynthKind kr1' kr1) ->
                        eqKind kr1' (kVal TRuntimeRep) >>=? \Refl ->
                            canonical sig entries g wg r2 >>=? \(SynthKind kr2' kr2) ->
                                eqKind kr2' (kVal TRuntimeRep) >>=? \Refl ->
                                    canonical sig entries g wg a >>=? \(SynthKind ka' ka) ->
                                        eqKind ka' (KTy KClassSort (TTypeHead s1 r1)) >>=? \Refl ->
                                            canonical sig entries g wg b >>=? \(SynthKind kb' kb) ->
                                                eqKind kb' (KTy KClassSort (TTypeHead s2 r2)) >>=? \Refl ->
                                                    Just (SynthKind kType (KArr flag kmp kr1 kr2 ka kb))
canonical _ _ _ _ (TArr _ _ _ _ _ _ _) = Nothing
canonical sig entries g wg (TPi tm vis mp a b) =
    canonicalRetained tm vis mp a b >>=? \ok ->
        canonical sig entries g wg mp >>=? \(SynthKind kmp' kmp) ->
            eqKind kmp' (kVal TMultiplicity) >>=? \Refl ->
                canonical sig entries g wg a >>=? \(SynthKind ka' da) ->
                    eqKind ka' kType >>=? \Refl ->
                        canonical sig entries (ERet a : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult da))) wg) b >>=? \(SynthKind kb' db) ->
                            eqKind kb' kType >>=? \Refl ->
                                Just (SynthKind kType (KPi ok kmp da db))
canonical sig entries g wg (TCoArr k1 k2 a b r) =
    canonicalWfResultKind sig entries g wg k1 >>=? \wrk1 ->
        canonicalWfResultKind sig entries g wg k2 >>=? \wrk2 ->
            canonical sig entries g wg a >>=? \(SynthKind ka da) ->
                eqKind k1 ka >>=? \Refl ->
                    canonical sig entries g wg b >>=? \(SynthKind kb db) ->
                        eqKind k2 kb >>=? \Refl ->
                            canonical sig entries (ECoer a b : g) (ExtendCtx (NomEntry da db) wg) r >>=? \(SynthKind kr' dr) ->
                                eqKind kr' kType >>=? \Refl ->
                                    Just (SynthKind kType (KCoArr wrk1 wrk2 da db dr))
canonical sig entries g wg (TCoArrR a b r) =
    canonical sig entries g wg a >>=? \(SynthKind ka' da) ->
        eqKind ka' kType >>=? \Refl ->
            canonical sig entries g wg b >>=? \(SynthKind kb' db) ->
                eqKind kb' kType >>=? \Refl ->
                    canonical sig entries (ECoerR a b : g) (ExtendCtx (RepEntry (liftedResult da) (liftedResult db)) wg) r >>=? \(SynthKind kr' dr) ->
                        eqKind kr' kType >>=? \Refl ->
                            Just (SynthKind kType (KCoArrR da db dr))
canonical sig entries g wg (TAll _ mf k b) =
    canonical sig entries g wg mf >>=? \(SynthKind km kmf) ->
        eqKind km (kVal TMatchability) >>=? \Refl ->
            canonicalWfKind sig entries g wg k >>=? \wk ->
                canonical sig entries (EType k : g) (ExtendCtx (TypeEntry wk) wg) b >>=? \(SynthKind kb' kb) ->
                    eqKind kb' kType >>=? \Refl ->
                        Just (SynthKind kType (KAll kmf wk kb))
canonical sig entries g wg (TExists _ k b) =
    canonicalWfKind sig entries g wg k >>=? \wk ->
        canonical sig entries (EType k : g) (ExtendCtx (TypeEntry wk) wg) b >>=? \(SynthKind kb' kb) ->
            eqKind kb' kType >>=? \Refl ->
                Just (SynthKind kType (KExists wk kb))
canonical sig entries g wg (TFam f as) =
    lookupAt sig f >>=? \(Found decl ld) -> case decl of
        MkFamilyDecl ks _ _ -> canonicalArgs sig entries g wg as ks [] >>=? \ka -> Just (SynthKind kType (KFamily ld ka))
        _ -> Nothing
canonical _ _ _ _ _ = Nothing

-- | Reflexive kind coercions inspect canonical kind syntax.
canonicalWfKind :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: Kind) -> Maybe (WfKind sig g k)
canonicalWfKind sig entries g wg (KTy KClassSort (TTypeHead _ r)) =
    canonical sig entries g wg r >>=? \(SynthKind kr hr) ->
        eqKind kr (kVal TRuntimeRep) >>=? \Refl ->
            Just (WfKTypeHead hr)
canonicalWfKind _ _ _ _ (KTy KClassSort _) = Nothing
canonicalWfKind sig entries g wg (KTy (KClassVal (TTypeHead s r)) a) =
    canonical sig entries g wg r >>=? \(SynthKind kr hr) ->
        eqKind kr (kVal TRuntimeRep) >>=? \Refl ->
            canonical sig entries g wg a >>=? \(SynthKind ka ha) ->
                eqKind ka (KTy KClassSort (TTypeHead s r)) >>=? \Refl ->
                    Just (WfKTy hr ha)
canonicalWfKind _ _ _ _ (KTy (KClassVal _) _) = Nothing
canonicalWfKind sig entries g wg (KFun m k1 k2) =
    canonical sig entries g wg m >>=? \(SynthKind km dm) ->
        eqKind km (kVal TMatchability) >>=? \Refl ->
            canonicalWfKind sig entries g wg k1 >>=? \wk1 ->
                canonicalWfKind sig entries (EType k1 : g) (ExtendCtx (TypeEntry wk1) wg) k2 >>=? \wk2 ->
                    typeRetKindDec k2 >>=? \trk -> Just (WfKFun dm wk1 wk2 trk)
canonicalWfKind sig entries g wg (KCoFun t1 t2 k) =
    canonical sig entries g wg t1 >>=? \(SynthKind _ dt1) ->
        canonical sig entries g wg t2 >>=? \(SynthKind _ dt2) ->
            canonicalWfKind sig entries (ECoer t1 t2 : g) (ExtendCtx (NomEntry dt1 dt2) wg) k >>=? \wk ->
                typeRetKindDec k >>=? \trk -> Just (WfKCoFun dt1 dt2 wk trk)

-- | Recover result-kind well-formedness from canonical syntax.
canonicalWfResultKind :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: Kind) -> Maybe (WfResultKind sig g k)
canonicalWfResultKind _ _ _ _ (KTy KClassSort TSort) = Just WRKSort
canonicalWfResultKind sig entries g wg k = WRKBind <$> canonicalWfKind sig entries g wg k

-- | Result of reversing a context relaxation on one variable lookup.
type UnrelaxLookup :: List Entry -> Nat -> Entry -> Type
data UnrelaxLookup g x en where
    URLSame :: LookupEntry g x en -> UnrelaxLookup g x en
    URLRel :: foreach (h :: Ty) -> LookupEntry g x (EType (KTy (KClassVal h) a)) -> UnrelaxLookup g x (ETypeR a)

-- | Map a variable lookup from a relaxed context back to the original context.
unrelaxLookup :: foreach (g :: List Entry) (g' :: List Entry) -> Relax g g' -> LookupEntry g' x en -> UnrelaxLookup g x en
unrelaxLookup g g' r l = case r of
    RNil -> case l of {}
    RSame r' -> case g of
        _ : g0 -> case g' of
            _ : g'0 -> case l of
                EHere -> URLSame EHere
                EThere l' -> case unrelaxLookup g0 g'0 r' l' of
                    URLSame l'' -> URLSame (EThere l'')
                    URLRel h l'' -> URLRel (shiftTy Zero h) (EThere l'')
    RRel r' -> case g of
        EType (KTy (KClassVal h) _) : g0 -> case g' of
            _ : g'0 -> case l of
                EHere -> URLRel (shiftTy Zero h) EHere
                EThere l' -> case unrelaxLookup g0 g'0 r' l' of
                    URLSame l'' -> URLSame (EThere l'')
                    URLRel h' l'' -> URLRel (shiftTy Zero h') (EThere l'')

-- | Move a kinding derivation back across a context relaxation when variable sort heads agree.
unrelaxKind ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (t :: Ty) ->
    Relax g g' ->
    HasKind sig g' t k ->
    Maybe (HasKind sig g t k)
unrelaxKind _ g g' _ r (KVarT l wh) = case relaxRel r of
    Refl -> case unrelaxLookup g g' r l of
        URLSame l' -> Just (KVarT l' wh)
unrelaxKind sig g g' _ r (KVarTR l rt) = case relaxRel r of
    Refl -> case unrelaxLookup g g' r l of
        URLSame l' -> Just (KVarTR l' rt)
        URLRel h' l' -> case entryAt g' l of
            Is (ETypeR a) -> case runtimeHead sig (relCtx g) a rt of
                Is h -> eqTy h' h >>=? \Refl -> Just (KVarT l' (WKHeadVal rt))
unrelaxKind _ g g' _ r (KVarR l rt) = case relaxRel r of
    Refl -> case unrelaxLookup g g' r l of
        URLSame l' -> Just (KVarR l' rt)
unrelaxKind _ g g' _ r (KVarO l rt) = case relaxRel r of
    Refl -> case unrelaxLookup g g' r l of
        URLSame l' -> Just (KVarO l' rt)
unrelaxKind _ _ _ _ r (KHidden trk dp) = case relaxRel r of
    Refl -> Just (KHidden trk dp)
unrelaxKind sig g g' (TFam _ args) r (KFamily l ka) =
    unrelaxKArgs sig g g' args r ka >>=? \ka' -> Just (KFamily l ka')
unrelaxKind sig g g' (TFam _ args) r (KIdxFamily l ka kr) = case lookupVal sig l of
    Is (MkIdxFamilyDecl _ res _ _) ->
        unrelaxKArgs sig g g' args r ka >>=? \ka' ->
            unrelaxKind sig g g' (substParams (revTys args) res) r kr >>=? \kr' ->
                Just (KIdxFamily l ka' kr')
unrelaxKind sig g g' (TTypeHead _ rep) r (KTypeHead hr) =
    unrelaxKind sig g g' rep r hr >>=? \hr' -> Just (KTypeHead hr')
unrelaxKind _ _ _ _ _ KLevity = Just KLevity
unrelaxKind _ _ _ _ _ KLevVal = Just KLevVal
unrelaxKind _ _ _ _ _ KRuntimeRep = Just KRuntimeRep
unrelaxKind sig g g' (TRepBoxed l) r (KRepBoxed hl) =
    unrelaxKind sig g g' l r hl >>=? \hl' -> Just (KRepBoxed hl')
unrelaxKind _ _ _ _ _ KRepScalar = Just KRepScalar
unrelaxKind sig g g' (TRepTuple rs) r (KRepTuple hrs) =
    unrelaxKRepTys sig g g' rs r hrs >>=? \hrs' -> Just (KRepTuple hrs')
unrelaxKind sig g g' (TRepSum rs) r (KRepSum hrs) =
    unrelaxKRepTys sig g g' rs r hrs >>=? \hrs' -> Just (KRepSum hrs')
unrelaxKind sig g g' (TStatePrim s) r (KStatePrim hs) =
    unrelaxKind sig g g' s r hs >>=? \hs' -> Just (KStatePrim hs')
unrelaxKind sig g g' (TUnboxedTuple rs ts) r (KUTuple h) =
    unrelaxKUTupleTys sig g g' rs ts r h >>=? \h' -> Just (KUTuple h')
unrelaxKind sig g g' (TUnboxedSum rs ts) r (KUSum h) =
    unrelaxKUTupleTys sig g g' rs ts r h >>=? \h' -> Just (KUSum h')
unrelaxKind _ _ _ _ _ KPrim = Just KPrim
unrelaxKind sig g g' (TSolo a) r (KSolo ka) =
    unrelaxKind sig g g' a r ka >>=? \ka' -> Just (KSolo ka')
unrelaxKind _ _ _ _ _ KMatchability = Just KMatchability
unrelaxKind _ _ _ _ _ KMultiplicity = Just KMultiplicity
unrelaxKind _ _ _ _ _ KMultOne = Just KMultOne
unrelaxKind _ _ _ _ _ KMultMany = Just KMultMany
unrelaxKind sig g g' (TMultMul p q) r (KMultMul hp hq) =
    unrelaxKind sig g g' p r hp >>=? \hp' ->
        unrelaxKind sig g g' q r hq >>=? \hq' ->
            Just (KMultMul hp' hq')
unrelaxKind _ _ _ _ _ KSize = Just KSize
unrelaxKind _ _ _ _ _ KExtSize = Just KExtSize
unrelaxKind _ _ _ _ _ KSize0 = Just KSize0
unrelaxKind sig g g' (TSizeUp i) r (KSizeUp hi) =
    unrelaxKind sig g g' i r hi >>=? \hi' -> Just (KSizeUp hi')
unrelaxKind sig g g' (TSizeMax i j) r (KSizeMax hi hj) =
    unrelaxKind sig g g' i r hi >>=? \hi' ->
        unrelaxKind sig g g' j r hj >>=? \hj' ->
            Just (KSizeMax hi' hj')
unrelaxKind sig g g' (TSizeFin i) r (KSizeFin hi) =
    unrelaxKind sig g g' i r hi >>=? \hi' -> Just (KSizeFin hi')
unrelaxKind _ _ _ _ _ KSizeInfty = Just KSizeInfty
unrelaxKind sig g g' (TSizeLt _ i j) r (KSizeLt hi hj) =
    unrelaxKind sig g g' i r hi >>=? \hi' ->
        unrelaxKind sig g g' j r hj >>=? \hj' ->
            Just (KSizeLt hi' hj')
unrelaxKind sig g g' (TSizeLe _ i j) r (KSizeLe hi hj) =
    unrelaxKind sig g g' i r hi >>=? \hi' ->
        unrelaxKind sig g g' j r hj >>=? \hj' ->
            Just (KSizeLe hi' hj')
unrelaxKind sig g g' (TSizeSub a b) r (KSizeSub ha hb) =
    unrelaxKind sig g g' a r ha >>=? \ha' ->
        unrelaxKind sig g g' b r hb >>=? \hb' ->
            Just (KSizeSub ha' hb')
unrelaxKind sig g g' (TDelayed _ mf i f) r (KDelayed km hi hf) =
    unrelaxKind sig g g' mf r km >>=? \km' ->
        unrelaxKind sig g g' i r hi >>=? \hi' ->
            unrelaxKind sig g g' f r hf >>=? \hf' ->
                Just (KDelayed km' hi' hf')
unrelaxKind sig g g' (TSizeArr p b) r (KSizeArr hp hb) =
    unrelaxKind sig g g' p r hp >>=? \hp' ->
        unrelaxKind sig g g' b r hb >>=? \hb' ->
            Just (KSizeArr hp' hb')
unrelaxKind sig g g' (TArr _ mf mp (TTypeHead _ r1) (TTypeHead _ r2) a b) r (KArr km kmp kr1 kr2 ka kb) =
    unrelaxKind sig g g' mf r km >>=? \km' ->
        unrelaxKind sig g g' mp r kmp >>=? \kmp' ->
            unrelaxKind sig g g' r1 r kr1 >>=? \kr1' ->
                unrelaxKind sig g g' r2 r kr2 >>=? \kr2' ->
                    unrelaxKind sig g g' a r ka >>=? \ka' ->
                        unrelaxKind sig g g' b r kb >>=? \kb' ->
                            Just (KArr km' kmp' kr1' kr2' ka' kb')
unrelaxKind sig g g' (TAll _ mf k b) r (KAll km wk kb) =
    unrelaxKind sig g g' mf r km >>=? \km' ->
        unrelaxWfKind sig g g' k r wk >>=? \wk' ->
            unrelaxKind sig (EType k : g) (EType k : g') b (RSame r) kb >>=? \kb' ->
                Just (KAll km' wk' kb')
unrelaxKind sig g g' (TExists _ k b) r (KExists wk kb) =
    unrelaxWfKind sig g g' k r wk >>=? \wk' ->
        unrelaxKind sig (EType k : g) (EType k : g') b (RSame r) kb >>=? \kb' ->
            Just (KExists wk' kb')
unrelaxKind sig g g' (TPi _ _ mp a b) r (KPi ok kmp ka kb) =
    unrelaxKind sig g g' mp r kmp >>=? \kmp' ->
        unrelaxKind sig g g' a r ka >>=? \ka' ->
            unrelaxKind sig (ERet a : g) (ERet a : g') b (RSame r) kb >>=? \kb' ->
                Just (KPi ok kmp' ka' kb')
unrelaxKind sig g g' (TCoArr k1 k2 t1 t2 b) r (KCoArr wrk1 wrk2 kt1 kt2 kb) =
    unrelaxWfResultKind sig g g' k1 r wrk1 >>=? \wrk1' ->
        unrelaxWfResultKind sig g g' k2 r wrk2 >>=? \wrk2' ->
            unrelaxKind sig g g' t1 r kt1 >>=? \kt1' ->
                unrelaxKind sig g g' t2 r kt2 >>=? \kt2' ->
                    unrelaxKind sig (ECoer t1 t2 : g) (ECoer t1 t2 : g') b (RSame r) kb >>=? \kb' ->
                        Just (KCoArr wrk1' wrk2' kt1' kt2' kb')
unrelaxKind sig g g' (TCoArrR t1 t2 b) r (KCoArrR kt1 kt2 kb) =
    unrelaxKind sig g g' t1 r kt1 >>=? \kt1' ->
        unrelaxKind sig g g' t2 r kt2 >>=? \kt2' ->
            unrelaxKind sig (ECoerR t1 t2 : g) (ECoerR t1 t2 : g') b (RSame r) kb >>=? \kb' ->
                Just (KCoArrR kt1' kt2' kb')
unrelaxKind _ _ _ _ _ (KCon ld) = Just (KCon ld)
unrelaxKind sig g g' (TApp f a) r (KApp hf ha trk) =
    unrelaxKind sig g g' f r hf >>=? \hf' ->
        unrelaxKind sig g g' a r ha >>=? \ha' ->
            Just (KApp hf' ha' trk)
unrelaxKind sig g g' (TCApp f _) r (KCApp hf dco trk) = case relaxRel r of
    Refl -> unrelaxKind sig g g' f r hf >>=? \hf' -> Just (KCApp hf' dco trk)
unrelaxKind _ _ _ _ _ (KCast _ _ _) = Nothing
unrelaxKind sig g g' (TPro _ _ ts fs) r (KPro ld kts lc fo kfs) =
    unrelaxKArgs sig g g' ts r kts >>=? \kts' ->
        unrelaxKFields sig g g' fs r kfs >>=? \kfs' ->
            Just (KPro ld kts' lc fo kfs')
unrelaxKind _ _ _ _ r (KTm de rt eq) = case relaxRel r of
    Refl -> Just (KTm de rt eq)

unrelaxKArgs ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (ts :: List Ty) ->
    Relax g g' ->
    KArgs sig g' ts ks env ->
    Maybe (KArgs sig g ts ks env)
unrelaxKArgs _ _ _ [] _ KArgsNil = Just KArgsNil
unrelaxKArgs sig g g' (t : ts) r (KArgsCons kt rest) =
    unrelaxKind sig g g' t r kt >>=? \kt' ->
        unrelaxKArgs sig g g' ts r rest >>=? \rest' ->
            Just (KArgsCons kt' rest')

unrelaxKFields ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (fs :: List Ty) ->
    Relax g g' ->
    KFields sig g' fs fts env ->
    Maybe (KFields sig g fs fts env)
unrelaxKFields _ _ _ [] _ KFieldsNil = Just KFieldsNil
unrelaxKFields sig g g' (f : fs) r (KFieldsCons kf kt rest) = case relaxRel r of
    Refl ->
        unrelaxKind sig g g' f r kt >>=? \kt' ->
            unrelaxKFields sig g g' fs r rest >>=? \rest' ->
                Just (KFieldsCons kf kt' rest')

unrelaxKRepTys ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (rs :: List Ty) ->
    Relax g g' ->
    KRepTys sig g' rs ->
    Maybe (KRepTys sig g rs)
unrelaxKRepTys _ _ _ [] _ KRepTysNil = Just KRepTysNil
unrelaxKRepTys sig g g' (rep : rs) r (KRepTysCons kr rest) =
    unrelaxKind sig g g' rep r kr >>=? \kr' ->
        unrelaxKRepTys sig g g' rs r rest >>=? \rest' ->
            Just (KRepTysCons kr' rest')

unrelaxKUTupleTys ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (rs :: List Ty) (ts :: List Ty) ->
    Relax g g' ->
    KUTupleTys sig g' rs ts ->
    Maybe (KUTupleTys sig g rs ts)
unrelaxKUTupleTys _ _ _ [] [] _ KUTupleTysNil = Just KUTupleTysNil
unrelaxKUTupleTys sig g g' (rep : rs) (t : ts) r (KUTupleTysCons kr kt rest) =
    unrelaxKind sig g g' rep r kr >>=? \kr' ->
        unrelaxKind sig g g' t r kt >>=? \kt' ->
            unrelaxKUTupleTys sig g g' rs ts r rest >>=? \rest' ->
                Just (KUTupleTysCons kr' kt' rest')

unrelaxWfKind ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (k :: Kind) ->
    Relax g g' ->
    WfKind sig g' k ->
    Maybe (WfKind sig g k)
unrelaxWfKind sig g g' (KTy KClassSort (TTypeHead _ rep)) r (WfKTypeHead kr) =
    unrelaxKind sig g g' rep r kr >>=? \kr' -> Just (WfKTypeHead kr')
unrelaxWfKind sig g g' (KTy (KClassVal (TTypeHead _ rep)) a) r (WfKTy kr ka) =
    unrelaxKind sig g g' rep r kr >>=? \kr' ->
        unrelaxKind sig g g' a r ka >>=? \ka' ->
            Just (WfKTy kr' ka')
unrelaxWfKind sig g g' (KFun m k1 k2) r (WfKFun km wk1 wk2 trk) =
    unrelaxKind sig g g' m r km >>=? \km' ->
        unrelaxWfKind sig g g' k1 r wk1 >>=? \wk1' ->
            unrelaxWfKind sig (EType k1 : g) (EType k1 : g') k2 (RSame r) wk2 >>=? \wk2' ->
                Just (WfKFun km' wk1' wk2' trk)
unrelaxWfKind sig g g' (KCoFun t1 t2 k) r (WfKCoFun kt1 kt2 wk trk) =
    unrelaxKind sig g g' t1 r kt1 >>=? \kt1' ->
        unrelaxKind sig g g' t2 r kt2 >>=? \kt2' ->
            unrelaxWfKind sig (ECoer t1 t2 : g) (ECoer t1 t2 : g') k (RSame r) wk >>=? \wk' ->
                Just (WfKCoFun kt1' kt2' wk' trk)

unrelaxWfResultKind ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (k :: Kind) ->
    Relax g g' ->
    WfResultKind sig g' k ->
    Maybe (WfResultKind sig g k)
unrelaxWfResultKind _ _ _ _ _ WRKSort = Just WRKSort
unrelaxWfResultKind sig g g' k r (WRKBind wk) =
    unrelaxWfKind sig g g' k r wk >>=? \wk' -> Just (WRKBind wk')

unrelaxRuntime ::
    foreach (sig :: Sig) (g :: List Entry) (g' :: List Entry) (t :: Ty) ->
    Relax g g' ->
    RuntimeType sig g' h t ->
    Maybe (RuntimeType sig g h t)
unrelaxRuntime sig g g' t r rt@(RuntimeType kr ka) = case runtimeHead sig g' t rt of
    Is (TTypeHead _ rep) ->
        unrelaxKind sig g g' rep r kr >>=? \kr' ->
            unrelaxKind sig g g' t r ka >>=? \ka' ->
                Just (RuntimeType kr' ka')

runtimeToWfResultKind :: RuntimeType sig g h a -> WfResultKind sig g (KTy (KClassVal h) a)
runtimeToWfResultKind (RuntimeType kr ka) = WRKBind (WfKTy kr ka)

wfResultToWfKind :: WfResultKind sig g k -> Maybe (WfKind sig g k)
wfResultToWfKind (WRKBind wk) = Just wk
wfResultToWfKind WRKSort = Nothing

kUTupleReps :: KUTupleTys sig g rs ts -> KRepTys sig g rs
kUTupleReps KUTupleTysNil = KRepTysNil
kUTupleReps (KUTupleTysCons kr _ rest) = KRepTysCons kr (kUTupleReps rest)

declKindWfIn :: foreach (ks :: List Kind) -> WfKinds sig ps ks -> WfKind sig ps (declKind ks)
declKindWfIn [] WfKindsNil = wfKType
declKindWfIn (_ : ks) (WfKindsCons wk _ rest) = WfKFun (KTm TyMatch (liftedResult KMatchability) Refl) wk (declKindWfIn ks rest) (declKindTRK ks)

weakenClosedWfKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    shiftKind Zero k :~: k ->
    WfKind sig [] k ->
    WfKind sig g k
weakenClosedWfKind _ [] _ _ wk = wk
weakenClosedWfKind sig (_ : g) k eq wk = case eq of
    Refl -> wfKindWk sig Zero g k InsZ (weakenClosedWfKind sig g k Refl wk)

wfDeclParamsAt :: WfDecls sig ds -> Lookup ds d decl -> WfKinds sig [] (declParams decl)
wfDeclParamsAt WfDeclsNil l = case l of {}
wfDeclParamsAt (WfDeclsCons wks _ _) LHere = wks
wfDeclParamsAt (WfDeclsCoCons wks _ _) LHere = wks
wfDeclParamsAt (WfDeclsNew (WfNew wks _ _) _) LHere = wks
wfDeclParamsAt (WfDeclsFamily wks _ _ _) LHere = wks
wfDeclParamsAt (WfDeclsIdxFamily wks _ _ _ _ _) LHere = wks
wfDeclParamsAt (WfDeclsCons _ _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsCoCons _ _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsNew _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsFamily _ _ _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfDeclParamsAt rest l

{- | Recover result-kind well-formedness directly from a kinding derivation in
the current context without re-entering the mutual checker.
-}

-- | Constant-time well-formedness for closed sort and built-in value kinds.
closedWfResultKind :: foreach (sig :: Sig) (g :: List Entry) (k :: Kind) -> Maybe (WfResultKind sig g k)
closedWfResultKind _ _ (KTy KClassSort (TTypeHead _ (TRepBoxed (TLevVal _)))) =
    Just (WRKBind (WfKTypeHead (KRepBoxed KLevVal)))
closedWfResultKind _ _ (KTy KClassSort (TTypeHead _ (TRepScalar _))) =
    Just (WRKBind (WfKTypeHead KRepScalar))
closedWfResultKind _ _ (KTy KClassSort TSort) =
    Just WRKSort
closedWfResultKind _ _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) =
    Just (WRKBind (wfKTyLifted KMatchability))
closedWfResultKind _ _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) =
    Just (WRKBind (wfKTyLifted KMultiplicity))
closedWfResultKind _ _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) =
    Just (WRKBind (wfKTyLifted KSize))
closedWfResultKind _ _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TExtSize) =
    Just (WRKBind (wfKTyLifted KExtSize))
closedWfResultKind _ _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TLevity) =
    Just (WRKBind (wfKTyLifted KLevity))
closedWfResultKind _ _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TRuntimeRep) =
    Just (WRKBind (wfKTyLifted KRuntimeRep))
closedWfResultKind _ _ _ = Nothing

hasKindWfResultKind ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    WfCtx sig g ->
    HasKind sig g t k ->
    Maybe (WfResultKind sig g k)
hasKindWfResultKind sig entries mws g t k wg ht =
    case closedWfResultKind sig g k of
        Just wrk -> Just wrk
        Nothing -> hasKindWfResultKindByDeriv sig entries mws g t k wg ht

hasKindWfResultKindByDeriv ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    WfCtx sig g ->
    HasKind sig g t k ->
    Maybe (WfResultKind sig g k)
hasKindWfResultKindByDeriv sig _ _ g _ _ wg (KVarT l _) = case lookupEntryWf sig g wg l of
    TypeEntry wk -> Just (WRKBind wk)
hasKindWfResultKindByDeriv sig entries _ g _ k wg (KVarTR l rt) =
    ( case k of
        KTy (KClassVal h) a -> case lookupEntryWf sig g wg l of
            RelevantEntry (SomeRuntimeType rt') -> case runtimeHead sig g a rt' of
                Is h' -> eqTy h' h >>=? \Refl -> Just (runtimeToWfResultKind rt')
    )
        <|> (case k of KTy (KClassVal _) a -> unrelaxRuntime sig g (relCtx g) a (relaxAll g) rt >>=? \rt' -> Just (runtimeToWfResultKind rt'))
        <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv sig entries _ g _ k wg (KVarR l rt) =
    ( case k of
        KTy (KClassVal h) a -> case lookupEntryWf sig g wg l of
            RetEntry (SomeRuntimeType rt') -> case runtimeHead sig g a rt' of
                Is h' -> eqTy h' h >>=? \Refl -> Just (runtimeToWfResultKind rt')
    )
        <|> (case k of KTy (KClassVal _) a -> unrelaxRuntime sig g (relCtx g) a (relaxAll g) rt >>=? \rt' -> Just (runtimeToWfResultKind rt'))
        <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv sig entries _ g _ k wg (KVarO l rt) =
    ( case k of
        KTy (KClassVal h) a -> case lookupEntryWf sig g wg l of
            TermEntry (SomeRuntimeType rt') -> case runtimeHead sig g a rt' of
                Is h' -> eqTy h' h >>=? \Refl -> Just (runtimeToWfResultKind rt')
    )
        <|> (case k of KTy (KClassVal _) a -> unrelaxRuntime sig g (relCtx g) a (relaxAll g) rt >>=? \rt' -> Just (runtimeToWfResultKind rt'))
        <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv sig entries _ g (THidden pkg) k wg (KHidden _ dp) =
    ( ctxAlreadyRel g >>=? \Refl -> case Is (sourceResultForm pkg) of
        Is True -> case sourceRuntime sig g pkg wg Refl dp of
            SomeRuntimeType (RuntimeType _ (KExists wk _)) -> Just (WRKBind wk)
        Is False -> Nothing
    )
        <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KFamily _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KIdxFamily _ _ kr) = Just (WRKBind (wfKTyLifted kr))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KTypeHead _) = Just WRKSort
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KLevity = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KLevVal = Just (WRKBind (wfKTyLifted KLevity))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KRuntimeRep = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KRepBoxed _) = Just (WRKBind (wfKTyLifted KRuntimeRep))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KRepScalar = Just (WRKBind (wfKTyLifted KRuntimeRep))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KRepTuple _) = Just (WRKBind (wfKTyLifted KRuntimeRep))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KRepSum _) = Just (WRKBind (wfKTyLifted KRuntimeRep))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KStatePrim _) = Just (WRKBind (WfKTypeHead (KRepTuple KRepTysNil)))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KUTuple kuts) = Just (WRKBind (WfKTypeHead (KRepTuple (kUTupleReps kuts))))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KUSum kuts) = Just (WRKBind (WfKTypeHead (KRepSum (kUTupleReps kuts))))
hasKindWfResultKindByDeriv _ _ _ _ (TPrim p) _ _ KPrim = Just (WRKBind (WfKTypeHead (primRepTyKind p)))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSolo _) = Just (WRKBind (WfKTypeHead (KRepTuple (KRepTysCons (KRepBoxed KLevVal) KRepTysNil))))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KMatchability = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KMultiplicity = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KMultOne = Just (WRKBind (wfKTyLifted KMultiplicity))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KMultMany = Just (WRKBind (wfKTyLifted KMultiplicity))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KMultMul _ _) = Just (WRKBind (wfKTyLifted KMultiplicity))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KSize = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KExtSize = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KSize0 = Just (WRKBind (wfKTyLifted KSize))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSizeUp _) = Just (WRKBind (wfKTyLifted KSize))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSizeMax _ _) = Just (WRKBind (wfKTyLifted KSize))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSizeFin _) = Just (WRKBind (wfKTyLifted KExtSize))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ KSizeInfty = Just (WRKBind (wfKTyLifted KExtSize))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSizeLt _ _) = Just (WRKBind (WfKTypeHead (KRepTuple KRepTysNil)))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSizeLe _ _) = Just (WRKBind (WfKTypeHead (KRepTuple KRepTysNil)))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSizeSub _ _) = Just (WRKBind (WfKTypeHead (KRepTuple KRepTysNil)))
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KDelayed _ _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KSizeArr _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KArr _ _ _ _ _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KAll _ _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KExists _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KPi _ _ _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KCoArr _ _ _ _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv _ _ _ _ _ _ _ (KCoArrR _ _ _) = Just (WRKBind wfKType)
hasKindWfResultKindByDeriv sig entries mws g _ k wg (KCon ld) =
    ( mws >>=? \ws -> case lookupVal sig ld of
        Is decl ->
            let ks = declParams decl
                dk = declKind ks
             in eqKind (substParamsKind [] dk) dk >>=? \Refl ->
                    I.elaborateK Zero Zero dk >>=? \(I.ImageK (Is k0) Refl) ->
                        Just (WRKBind (weakenClosedWfKind sig g dk (fixedK Zero k0) (declKindWfIn ks (wfDeclParamsAt ws ld))))
    )
        <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv sig entries mws g (TApp f a) k wg (KApp hf ha _) =
    ( case kindOfD sig g f hf of
        Is kf@(KFun _ k1 k2) ->
            hasKindWfResultKindByDeriv sig entries mws g f kf wg hf >>=? \case
                WRKBind (WfKFun _ _ wk2 _) -> case kindedCanon a ha of
                    Refl ->
                        Just
                            ( WRKBind
                                ( wfKindSubst
                                    sig
                                    Zero
                                    (EType k1 : g)
                                    g
                                    (RANom (CoRefl unitBody))
                                    (unreflect a)
                                    k2
                                    (SZ (Is (EType k1)) (HitType (Is a) ha))
                                    wk2
                                )
                            )
    )
        <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv sig entries mws g (TCApp f co) k wg (KCApp hf dc _) =
    ( case kindOfD sig g f hf of
        Is kf@(KCoFun t1 t2 kb) ->
            ctxAlreadyRel g >>=? \Refl ->
                hasKindWfResultKindByDeriv sig entries mws g f kf wg hf >>=? \case
                    WRKBind wk@(WfKCoFun _ _ _ _) -> Just (WRKBind (cappKindWf sig g t1 t2 kb co wk dc))
    )
        <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv sig entries mws g (TCast _ kco) k wg (KCast _ _ dkco) =
    (WRKBind <$> kcoEnd sig entries mws g wg kco dkco RightEnd) <|> canonicalWfResultKind sig entries g wg k
hasKindWfResultKindByDeriv sig _ _ _ (TPro d _ ts _) _ _ (KPro ld kts _ _ _) = case ld of
    LookupAlg ld0 alg -> case lookupVal sig ld0 of
        Is decl -> case alg of
            AlgInd -> case decl of MkDecl ks _ -> Just (WRKBind (wfKTyLifted (kArgsToKind d ts ks Refl ld0 kts)))
            AlgCo -> case decl of MkCoDecl ks _ -> Just (WRKBind (wfKTyLifted (kArgsToKind d ts ks Refl ld0 kts)))
hasKindWfResultKindByDeriv sig entries _ g _ k wg (KTm _ rt Refl) =
    ( case k of
        KTy (KClassVal _) a -> unrelaxRuntime sig g (relCtx g) a (relaxAll g) rt >>=? \rt' -> Just (runtimeToWfResultKind rt')
    )
        <|> canonicalWfResultKind sig entries g wg k

-- | Recover bindable kind well-formedness directly from a kinding derivation.
hasKindWfKind ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    WfCtx sig g ->
    HasKind sig g t k ->
    Maybe (WfKind sig g k)
hasKindWfKind sig entries mws g t k wg ht =
    hasKindWfResultKind sig entries mws g t k wg ht >>=? wfResultToWfKind

-- | Check a family head's arguments without expanding any equation.
canonicalArgs :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (as :: List Ty) (ks :: List Kind) (env :: List Ty) -> Maybe (KArgs sig g as ks env)
canonicalArgs _ _ _ _ [] [] _ = Just KArgsNil
canonicalArgs sig entries g wg (a : as) (k : ks) env =
    canonical sig entries g wg a >>=? \(SynthKind j ka) ->
        eqKind (substParamsKind env k) j >>=? \Refl ->
            canonicalArgs sig entries g wg as ks (a : env) >>=? \rest -> Just (KArgsCons ka rest)
canonicalArgs _ _ _ _ _ _ _ = Nothing

arrowRuntime ::
    HasKind sig g mf (KVal TMatchability) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    RuntimeType sig g (TTypeHead s1 r1) a ->
    RuntimeType sig g (TTypeHead s2 r2) b ->
    SynthKind sig g (TArr tm mf mp (TTypeHead s1 r1) (TTypeHead s2 r2) a b)
arrowRuntime m mp (RuntimeType kr1 ka) (RuntimeType kr2 kb) = SynthKind kType (KArr m mp kr1 kr2 ka kb)

-- | Substitute the checked argument into an open body's kinding derivation.
instKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (body :: Ty) (t :: Ty) ->
    HasKind sig g t k -> SynthKind sig g (TAll tm m k body) -> SynthKind sig g (instTy body t)
instKind sig g k body t kt (SynthKind _ (KAll _ _ hb)) =
    SynthKind
        kType
        ( kindSubst
            sig
            Zero
            (EType k : g)
            g
            (RANom (CoRefl unitBody))
            (unreflect t)
            body
            (SZ (Is (EType k)) (HitType (Is t) kt))
            hb
        )

stored :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> HasKind sig g t k -> SynthKind sig g t
stored sig g t h = case kindOfD sig g t h of Is k -> SynthKind k h

functionKind :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) -> SynthKind sig g (TApp f x) -> SynthKind sig g f
functionKind sig g f (SynthKind _ (KApp hf _ _)) = stored sig g f hf

-- | A typed matchable head pair already carries both function kinds.
projectFunctionL :: foreach (sig :: Sig) (g :: List Entry) (f1 :: Ty) -> MatchHeads sig g f1 f2 -> Maybe (SynthKind sig g (TApp f1 x)) -> Maybe (SynthKind sig g f1)
projectFunctionL sig g f1 (MHsSameKind hf1 _) _ = Just (stored sig g f1 hf1)
projectFunctionL sig g f1 (MHsRigid _ _) app = functionKind sig g f1 <$> app

projectFunctionR :: foreach (sig :: Sig) (g :: List Entry) (f2 :: Ty) -> MatchHeads sig g f1 f2 -> Maybe (SynthKind sig g (TApp f2 x)) -> Maybe (SynthKind sig g f2)
projectFunctionR sig g f2 (MHsSameKind _ hf2) _ = Just (stored sig g f2 hf2)
projectFunctionR sig g f2 (MHsRigid _ _) app = functionKind sig g f2 <$> app

argumentKind :: foreach (sig :: Sig) (g :: List Entry) (x :: Ty) -> SynthKind sig g (TApp f x) -> SynthKind sig g x
argumentKind sig g x (SynthKind _ (KApp _ hx _)) = stored sig g x hx

funDomain :: foreach (t :: Ty) -> FunView t tm mp a b -> SynthKind sig g t -> SynthKind sig g a
funDomain (TArr _ _ _ h1 _ _ _) OrdinaryFun (SynthKind _ (KArr _ _ _ _ ka _)) = SynthKind (KTy KClassSort h1) ka
funDomain (TPi _ _ _ _ _) RetainedFun (SynthKind _ (KPi _ _ ka _)) = SynthKind kType ka

funMultKind :: FunView t tm mp a b -> SynthKind sig g t -> SynthKind sig g mp
funMultKind view (SynthKind _ kt) = SynthKind (kVal TMultiplicity) (multKind view kt)

arrCodomain :: foreach (h2 :: Ty) (b :: Ty) -> SynthKind sig g (TArr tm m mp h1 h2 a b) -> SynthKind sig g b
arrCodomain h2 _ (SynthKind _ (KArr _ _ _ _ _ kb)) = SynthKind (KTy KClassSort h2) kb

indexDomain :: foreach (h :: Ty) (a :: Ty) -> SynthKind sig g (TAll tm m (KTy (KClassVal h) a) b) -> SynthKind sig g a
indexDomain h _ (SynthKind _ (KAll _ (WfKTy _ ka) _)) = SynthKind (KTy KClassSort h) ka

{- | Substitute the checked binder into the body's kind and its type.
An independent body can have a kind even if the binder has no inhabitant.
-}
instantiateBody ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (en :: Entry) ->
    Maybe (WfEntry sig g en) ->
    foreach (b :: Ty) (q :: RArg) (e :: Expr) ->
    Maybe (HitM m sig g q e en) -> Maybe (SynthKind sig (en : g) b) -> Maybe (SynthKind sig g (substTy Zero (cohEvidence q e) b))
instantiateBody sig entries g wg en mwen b q e hit known = independent <|> checked
  where
    checked =
        hit >>=? \h ->
            (known <|> (mwen >>=? \wen -> canonical sig entries (en : g) (ExtendCtx wen wg) b)) >>=? \(SynthKind k kb) ->
                Just (SynthKind (substKind Zero (cohEvidence q e) k) (kindSubst sig Zero (en : g) g q e b (SZ (Is en) h) kb))
    independent = case freshDecisionTy Zero b of
        Mentioned _ -> Nothing
        ProvenFresh p -> case lowerFresh b p of
            Refl -> case substShiftTy Zero (cohEvidence q e) (lowerTy b) of
                Refl -> canonical sig entries g wg (lowerTy b)

-- | Use the checked kind of a forall body or infer it in its own binder.
instantiateForall ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (k :: Kind) (b :: Ty) (t :: Ty) ->
    Maybe (HasKind sig g t k) -> Maybe (SynthKind sig g (TAll tm m k b)) -> Maybe (SynthKind sig g (instTy b t))
instantiateForall sig entries g wg k b t kt whole =
    instantiateForallBody sig entries g wg k b t kt (whole >>=? \(SynthKind _ (KAll _ _ kb)) -> Just (SynthKind kType kb))

-- | Instantiate a forall body whose kind is given directly. The body need not have kind 'KType'.
instantiateForallBody ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (k :: Kind) (b :: Ty) (t :: Ty) ->
    Maybe (HasKind sig g t k) -> Maybe (SynthKind sig (EType k : g) b) -> Maybe (SynthKind sig g (instTy b t))
instantiateForallBody sig entries g wg k b t kt known =
    instantiateBody
        sig
        entries
        g
        wg
        (EType k)
        (TypeEntry <$> canonicalWfKind sig entries g wg k)
        b
        (RANom (replCo (termRepl (unreflect t))))
        (unreflect t)
        (HitType (Is t) <$> kt)
        known

-- | Recover a 'RuntimeType' witness from a synthesized type kind.
synthToRuntime ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    SynthKind sig g dst ->
    Maybe (SomeRuntimeType sig g dst)
synthToRuntime sig entries g wg (SynthKind (KTy KClassSort (TTypeHead _ r)) kd) =
    canonical sig entries g wg r >>=? \(SynthKind kr' kr) ->
        eqKind kr' (kVal TRuntimeRep) >>=? \Refl ->
            Just (SomeRuntimeType (RuntimeType kr kd))
synthToRuntime _ _ _ _ _ = Nothing

-- | Transport an index in the relevant context along a nominal domain equality.
castIndexKind ::
    foreach (g :: List Entry) (t :: Ty) (c :: RCo) ->
    HasKind sig g t (KTy (KClassVal h2) a2) ->
    RCoHas sig g c (TAll tm1 m (KTy (KClassVal h1) a) b) (TAll tm2 m2 (KTy (KClassVal h2) a2) b2) ->
    Maybe (WfKind sig g (KTy (KClassVal h1) a)) ->
    Maybe (HasKind sig g (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom c))))) (KTy (KClassVal h1) a))
castIndexKind g t c kt d target =
    let source = unreflectTyping g t kt
        equality = relWkCo g (CSym (CKindDom (KCAllDom d)))
     in target >>=? \(WfKTy kr ka) ->
            let rt = RuntimeType (relWkKind g kr) (relWkKind g ka)
             in Just (KTm (TyCast source equality rt) rt Refl)

-- | Transport a function argument along a representational domain coercion.
castArgument ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    HasTypeM m sig g e src ->
    RCoHas sig g c src dst ->
    Maybe (SynthKind sig g dst) ->
    Maybe (HasTypeM m sig g (ECastR e c) dst)
castArgument sig entries g wg de dc dst =
    dst >>=? synthToRuntime sig entries g wg >>=? \(SomeRuntimeType rt) ->
        Just (TyCastR de dc rt)

-- | Ordinary codomains keep their own kind. A retained codomain substitutes the term.
instantiateFun ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (f :: Ty) ->
    FunView f tm mp a b ->
    foreach (e :: Expr) ->
    Maybe (SynthKind sig g f) -> (Maybe (SynthKind sig g a) -> Maybe (HasTypeM m sig g e a)) -> Maybe (SynthKind sig g (instTm b e))
instantiateFun sig entries g wg (TArr _ _ _ _ h2 _ b) OrdinaryFun e whole _ = case substShiftTy Zero (termRepl e) b of
    Refl -> (arrCodomain h2 b <$> whole) <|> canonical sig entries g wg b
instantiateFun sig entries g wg f@(TPi _ _ _ a b) RetainedFun e whole argument =
    let domain = (funDomain f RetainedFun <$> whole) <|> canonical sig entries g wg a
        body = whole >>=? \(SynthKind _ (KPi _ _ _ kb)) -> Just (SynthKind kType kb)
        wen = domain >>=? synthToRuntime sig entries g wg >>=? \srt -> Just (RetEntry srt)
     in instantiateBody sig entries g wg (ERet a) wen b (RANom (replCo (termRepl e))) e (HitRet (Is e) <$> argument domain) body

-- | Instantiate a nominal equality binder with its checked evidence.
instantiateNomCo ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (a :: Ty) (z :: Ty) (b :: Ty) (c :: Co) ->
    CoHas sig g c a z -> Maybe (SynthKind sig g (TCoArr k1 k2 a z b)) -> Maybe (SynthKind sig g (instCo b c))
instantiateNomCo sig entries g wg a z b c dc whole =
    let wen = whole >>=? \(SynthKind _ (KCoArr _ _ ka kz _)) -> Just (NomEntry ka kz)
     in instantiateBody
            sig
            entries
            g
            wg
            (ECoer a z)
            wen
            b
            (RANom c)
            (replE (coerRepl c))
            (Just (HitCoer (Is c) dc))
            (whole >>=? \(SynthKind _ (KCoArr _ _ _ _ kb)) -> Just (SynthKind kType kb))

-- | Instantiate a representational equality binder with its checked evidence.
instantiateRepCo ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (a :: Ty) (z :: Ty) (b :: Ty) (c :: RCo) ->
    RCoHas sig g c a z -> Maybe (SynthKind sig g (TCoArrR a z b)) -> Maybe (SynthKind sig g (instRCo b c))
instantiateRepCo sig entries g wg a z b c dc whole =
    let wen = whole >>=? \(SynthKind _ (KCoArrR ka kz _)) -> Just (RepEntry (liftedResult ka) (liftedResult kz))
     in instantiateBody
            sig
            entries
            g
            wg
            (ECoerR a z)
            wen
            b
            (RARep c)
            (replE (repRepl c))
            (Just (HitRep (Is c) dc))
            (whole >>=? \(SynthKind _ (KCoArrR _ _ kb)) -> Just (SynthKind kType kb))

-- | The input coercion and the demanded side of a constructor argument.
data NthOrigin sig g t where
    NthOrigin :: Is c -> CoHas sig g c a b -> End a b t -> NthOrigin sig g t

argOrigin :: foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (cs :: List Co) (want :: Ty) -> CoArgs sig g cs as bs -> End as bs chosen -> Maybe (NthOrigin sig g want)
argOrigin _ _ _ [] _ CoArgsNil _ = Nothing
argOrigin sig g Zero (c : _) want (CoArgsCons h _) LeftEnd = case coEnds sig g c h of
    Is2 a _ -> eqTy a want >>=? \Refl -> Just (NthOrigin (Is c) h LeftEnd)
argOrigin sig g Zero (c : _) want (CoArgsCons h _) RightEnd = case coEnds sig g c h of
    Is2 _ b -> eqTy b want >>=? \Refl -> Just (NthOrigin (Is c) h RightEnd)
argOrigin sig g (Succ i) (_ : cs) want (CoArgsCons _ rest) LeftEnd = argOrigin sig g i cs want rest LeftEnd
argOrigin sig g (Succ i) (_ : cs) want (CoArgsCons _ rest) RightEnd = argOrigin sig g i cs want rest RightEnd

-- | Preserve the selected raw argument through symmetry and transitivity.
nthOrigin :: foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (c :: Co) (want :: Ty) -> CoHas sig g c a b -> End a b chosen -> Maybe (NthOrigin sig g want)
nthOrigin sig g i (CoSym c) want (CSym h) end = nthOrigin sig g i c want h (reverseEnd end)
nthOrigin sig g i (CoTrans c _) want (CTrans h _) LeftEnd = nthOrigin sig g i c want h LeftEnd
nthOrigin sig g i (CoTrans _ c) want (CTrans _ h) RightEnd = nthOrigin sig g i c want h RightEnd
nthOrigin sig g i (CoCon _ cs) want (CCon hs _ _) LeftEnd = argOrigin sig g i cs want hs LeftEnd
nthOrigin sig g i (CoCon _ cs) want (CCon hs _ _) RightEnd = argOrigin sig g i cs want hs RightEnd
nthOrigin sig g i (CoPro _ _ _ cs) want (CPro hs _ _) LeftEnd = argOrigin sig g i cs want hs LeftEnd
nthOrigin sig g i (CoPro _ _ _ cs) want (CPro hs _ _) RightEnd = argOrigin sig g i cs want hs RightEnd
nthOrigin _ _ _ _ _ _ _ = Nothing

{- Note [The source of a projected coercion]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A projection may demand one argument while a sibling has no kind.
'nthOrigin' returns the source coercion for the declaration checker.
'originKind' follows that same path inside the recursive kind extractor.
Matching the argument list there keeps the recursive call on a visible subterm.
-}

-- | Follow the source syntax so recursive endpoint demands decrease on a real coercion child.
originKind :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (i :: Nat) (c :: Co) (want :: Ty) -> CoHas sig g c a b -> End a b chosen -> Maybe (SynthKind sig g want)
originKind sig entries ws g wg i (CoSym c) want (CSym h) end = originKind sig entries ws g wg i c want h (reverseEnd end)
originKind sig entries ws g wg i (CoTrans c _) want (CTrans h _) LeftEnd = originKind sig entries ws g wg i c want h LeftEnd
originKind sig entries ws g wg i (CoTrans _ c) want (CTrans _ h) RightEnd = originKind sig entries ws g wg i c want h RightEnd
originKind sig entries ws g wg i (CoCon _ cs) want (CCon hs _ _) LeftEnd = argKindAt sig entries ws g wg i cs want hs LeftEnd
originKind sig entries ws g wg i (CoCon _ cs) want (CCon hs _ _) RightEnd = argKindAt sig entries ws g wg i cs want hs RightEnd
originKind sig entries ws g wg i (CoPro _ _ _ cs) want (CPro hs _ _) LeftEnd = argKindAt sig entries ws g wg i cs want hs LeftEnd
originKind sig entries ws g wg i (CoPro _ _ _ cs) want (CPro hs _ _) RightEnd = argKindAt sig entries ws g wg i cs want hs RightEnd
originKind _ _ _ _ _ _ _ _ _ _ = Nothing

argKindAt :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (i :: Nat) (cs :: List Co) (want :: Ty) -> CoArgs sig g cs as bs -> End as bs chosen -> Maybe (SynthKind sig g want)
argKindAt _ _ _ _ _ _ [] _ CoArgsNil _ = Nothing
argKindAt sig entries ws g wg Zero (c : _) want (CoArgsCons h _) LeftEnd = case coEnds sig g c h of
    Is2 a _ -> eqTy a want >>=? \Refl -> nominalEnd sig entries ws g wg c h LeftEnd
argKindAt sig entries ws g wg Zero (c : _) want (CoArgsCons h _) RightEnd = case coEnds sig g c h of
    Is2 _ b -> eqTy b want >>=? \Refl -> nominalEnd sig entries ws g wg c h RightEnd
argKindAt sig entries ws g wg (Succ i) (_ : cs) want (CoArgsCons _ hs) LeftEnd = argKindAt sig entries ws g wg i cs want hs LeftEnd
argKindAt sig entries ws g wg (Succ i) (_ : cs) want (CoArgsCons _ hs) RightEnd = argKindAt sig entries ws g wg i cs want hs RightEnd

algDeclParams :: AlgDecl decl ks cs -> declParams decl :~: ks
algDeclParams AlgInd = Refl
algDeclParams AlgCo = Refl

algVal :: foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is2 ks cs
algVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of MkDecl ks cs -> Is2 ks cs
        AlgCo -> case decl of MkCoDecl ks cs -> Is2 ks cs

{- | Instantiate a declared slot against the requested datatype's arguments.
The prefix evidence describes the supplied fields before any cast pushes.
-}
fromField ::
    foreach (sig :: Sig) (g :: List Entry) (src :: Ty) (u :: Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (want :: Ty) ->
    WfSig sig ->
    tConSpine src :~: IsConSpine d ts1 ->
    tConSpine u :~: IsConSpine d ts ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    SlotAt slots k f r ->
    SlotsOkM m sig g slots xs kos es (tyArgs (revTys ts1)) ->
    Maybe (SynthKind sig g u) ->
    Maybe (SynthKind sig g want)
fromField sig g src u xs kos es want ws left side ldAlg@(LookupAlg ld alg) lc sa ok wrapped = case isConSpineVal (tConSpine src) left of
    Is2 _ ts1 -> case isConSpineVal (tConSpine u) side of
        Is2 _ ts -> case algVal sig ldAlg of
            Is2 ks _ ->
                wrapped >>=? \case
                    SynthKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) hk ->
                        fieldKind sig g ts (tyArgs (revTys ts1)) xs kos es want ws ldAlg lc sa (kindToKArgs u (algDeclParams alg) (Is ks) ld hk side) ok >>=? \(FieldKind kw) -> Just (stored sig g want kw)
                    _ -> Nothing

-- | Transport the checked prefix through the earlier slot projections under its actual local context.
rightField ::
    foreach (sig :: Sig) (g :: List Entry) (src :: Ty) (dst :: Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (want :: Ty) ->
    WfSig sig ->
    tConSpine src :~: IsConSpine d as ->
    tConSpine dst :~: IsConSpine d bs ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    SlotAt slots k f r ->
    SlotsOkM m sig g slots xs kos es (tyArgs (revTys as)) ->
    Maybe (SynthKind sig g src) ->
    Maybe (SynthKind sig g dst) ->
    (Is slots -> Is as -> Is bs -> Project sig g slots) ->
    Maybe (SynthKind sig g want)
rightField sig g src dst xs kos es want ws le re ldAlg@(LookupAlg ld alg) lc sa ok source target project = case isConSpineVal (tConSpine src) le of
    Is2 _ as -> case isConSpineVal (tConSpine dst) re of
        Is2 _ bs -> case algVal sig ldAlg of
            Is2 ks cs -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    target >>=? \case
                        SynthKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) hr ->
                            let sourceArgs :: Maybe (KArgs sig g as ks [])
                                sourceArgs = case eqTy src dst of
                                    Just Refl -> Just (kindToKArgs src (algDeclParams alg) (Is ks) ld hr le)
                                    Nothing ->
                                        source >>=? \case
                                            SynthKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) hl -> Just (kindToKArgs src (algDeclParams alg) (Is ks) ld hl le)
                                            _ -> Nothing
                             in rightFieldKind sig g as bs xs kos es want ws ldAlg lc sa sourceArgs (kindToKArgs dst (algDeclParams alg) (Is ks) ld hr re) ok (project (Is slots) (Is as) (Is bs)) >>=? \(FieldKind kw) -> Just (stored sig g want kw)
                        _ -> Nothing

-- | Invert the checked applications that follow the requested function head.
spineHead :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) (ts :: List Ty) -> SynthKind sig g (applyTyArgs f ts) -> SynthKind sig g f
spineHead _ _ _ [] h = h
spineHead sig g f (a : as) h = functionKind sig g f (spineHead sig g (TApp f a) as h)

-- | Select one kind from a checked curried application, including an unsaturated one.
spineArg :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) (ts :: List Ty) -> Lookup ts i a -> SynthKind sig g (applyTyArgs f ts) -> SynthKind sig g a
spineArg sig g f (a : as) LHere h = argumentKind sig g a (spineHead sig g (TApp f a) as h)
spineArg sig g f (a : as) (LThere l) h = spineArg sig g (TApp f a) as l h
spineArg _ _ _ [] l _ = case l of {}

-- | Read the exact field kind from a checked promoted constructor.
promotedArg :: foreach (sig :: Sig) (g :: List Entry) (fs :: List Ty) -> Lookup fs i a -> KFields sig g fs ts env -> SynthKind sig g a
promotedArg sig g (a : _) LHere (KFieldsCons _ h _) = stored sig g a h
promotedArg sig g (_ : fs) (LThere l) (KFieldsCons _ _ hs) = promotedArg sig g fs l hs
promotedArg _ _ [] l _ = case l of {}

{- | Follow a projected local equality to the endpoint kind stored in the checked context.
Symmetry changes the selected side. Transitivity skips the other proof.
-}
localEnd :: foreach (sig :: Sig) (g :: List Entry) -> WfCtx sig g -> foreach (c :: Co) (t :: Ty) -> CoHas sig g c a b -> End a b t -> Maybe (SynthKind sig g t)
localEnd sig g wg (CoVar _) t (CVar l) LeftEnd = case lookupEntryWf sig g wg l of
    NomEntry ka _ -> Just (stored sig g t ka)
localEnd sig g wg (CoVar _) t (CVar l) RightEnd = case lookupEntryWf sig g wg l of
    NomEntry _ kb -> Just (stored sig g t kb)
localEnd sig g wg (CoSym c) t (CSym h) end = localEnd sig g wg c t h (reverseEnd end)
localEnd sig g wg (CoTrans c _) t (CTrans h _) LeftEnd = localEnd sig g wg c t h LeftEnd
localEnd sig g wg (CoTrans _ c) t (CTrans _ h) RightEnd = localEnd sig g wg c t h RightEnd
localEnd sig g wg (CoNth _ c) _ (CNthCon h le _ l _) LeftEnd = case coEnds sig g c h of
    Is2 u _ ->
        localEnd sig g wg c u h LeftEnd >>=? \whole -> case isConSpineVal (tConSpine u) le of
            Is2 d ts -> case tConSpineSound u le of Refl -> Just (spineArg sig g (TCon d) ts l whole)
localEnd sig g wg (CoNth _ c) _ (CNthCon h _ re _ l) RightEnd = case coEnds sig g c h of
    Is2 _ u ->
        localEnd sig g wg c u h RightEnd >>=? \whole -> case isConSpineVal (tConSpine u) re of
            Is2 d ts -> case tConSpineSound u re of Refl -> Just (spineArg sig g (TCon d) ts l whole)
localEnd sig g wg (CoNth _ c) _ (CNthPro h l _) LeftEnd = case coEnds sig g c h of
    Is2 u@(TPro _ _ _ fs) _ -> localEnd sig g wg c u h LeftEnd >>=? \(SynthKind _ (KPro _ _ _ _ hs)) -> Just (promotedArg sig g fs l hs)
localEnd sig g wg (CoNth _ c) _ (CNthPro h _ l) RightEnd = case coEnds sig g c h of
    Is2 _ u@(TPro _ _ _ fs) -> localEnd sig g wg c u h RightEnd >>=? \(SynthKind _ (KPro _ _ _ _ hs)) -> Just (promotedArg sig g fs l hs)
localEnd _ _ _ _ _ _ _ = Nothing

-- | A projection requests one argument of the spine, even when another argument lacks a kind.
projectSpine :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (u :: Ty) -> tConSpine u :~: IsConSpine d ts -> Lookup ts i a -> Maybe (SynthKind sig g u) -> Maybe (SynthKind sig g a)
projectSpine sig entries g wg u eq l whole = case isConSpineVal (tConSpine u) eq of
    Is2 d ts -> case tConSpineSound u eq of
        Refl ->
            (spineArg sig g (TCon d) ts l <$> whole) <|> case lookupVal ts l of
                Is a -> canonical sig entries g wg a

-- | Recover a field kind from a checked promoted constructor or its canonical type.
projectPromoted :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (fs :: List Ty) -> Lookup fs i a -> Maybe (SynthKind sig g (TPro d j ts fs)) -> Maybe (SynthKind sig g a)
projectPromoted sig entries g wg fs l whole =
    (whole >>=? \(SynthKind _ (KPro _ _ _ _ hs)) -> Just (promotedArg sig g fs l hs)) <|> case lookupVal fs l of
        Is a -> canonical sig entries g wg a

-- | Apply the selected constructor arguments in declaration order.
nomSpine ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List Co) ->
    CoArgs sig g cs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
nomSpine _ _ _ _ _ [] CoArgsNil _ kf LeftEnd = Just kf
nomSpine _ _ _ _ _ [] CoArgsNil _ kf RightEnd = Just kf
nomSpine sig entries ws g wg (c : cs) (CoArgsCons h rest) f kf LeftEnd = case coEnds sig g c h of
    Is2 a _ -> nominalEnd sig entries ws g wg c h LeftEnd >>=? appKind a kf >>=? \k -> nomSpine sig entries ws g wg cs rest (TApp f a) k LeftEnd
nomSpine sig entries ws g wg (c : cs) (CoArgsCons h rest) f kf RightEnd = case coEnds sig g c h of
    Is2 _ b -> nominalEnd sig entries ws g wg c h RightEnd >>=? appKind b kf >>=? \k -> nomSpine sig entries ws g wg cs rest (TApp f b) k RightEnd

-- | Apply the selected constructor arguments in declaration order.
repSpine ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List RArg) ->
    RCoArgs sig g cs rs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
repSpine _ _ _ _ _ [] RCoArgsNil _ kf LeftEnd = Just kf
repSpine _ _ _ _ _ [] RCoArgsNil _ kf RightEnd = Just kf
repSpine sig entries ws g wg (RANom c : cs) (RCoArgsNom h rest) f kf LeftEnd = case coEnds sig g c h of
    Is2 a _ -> nominalEnd sig entries ws g wg c h LeftEnd >>=? appKind a kf >>=? \k -> repSpine sig entries ws g wg cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g wg (RANom c : cs) (RCoArgsNom h rest) f kf RightEnd = case coEnds sig g c h of
    Is2 _ b -> nominalEnd sig entries ws g wg c h RightEnd >>=? appKind b kf >>=? \k -> repSpine sig entries ws g wg cs rest (TApp f b) k RightEnd
repSpine sig entries ws g wg (RARep c : cs) (RCoArgsRep h rest) f kf LeftEnd = case rcoEnds sig g c h of
    Is2 a _ -> repEnd sig entries ws g wg c h LeftEnd >>=? appKind a kf >>=? \k -> repSpine sig entries ws g wg cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g wg (RARep c : cs) (RCoArgsRep h rest) f kf RightEnd = case rcoEnds sig g c h of
    Is2 _ b -> repEnd sig entries ws g wg c h RightEnd >>=? appKind b kf >>=? \k -> repSpine sig entries ws g wg cs rest (TApp f b) k RightEnd
repSpine sig entries ws g wg (RAPhant a _ : cs) (RCoArgsPhant rest) f kf LeftEnd = canonical sig entries g wg a >>=? appKind a kf >>=? \k -> repSpine sig entries ws g wg cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g wg (RAPhant _ b : cs) (RCoArgsPhant rest) f kf RightEnd = canonical sig entries g wg b >>=? appKind b kf >>=? \k -> repSpine sig entries ws g wg cs rest (TApp f b) k RightEnd

-- | Select one representation kind from a 'KRepTys' list.
kRepAt :: Lookup rs k r -> KRepTys sig g rs -> HasKind sig g r (KVal TRuntimeRep)
kRepAt LHere (KRepTysCons kr _) = kr
kRepAt (LThere l) (KRepTysCons _ rest) = kRepAt l rest

-- | Select one representation kind from a 'KUTupleTys' list.
kUTupleRepAt :: Lookup rs k r -> KUTupleTys sig g rs ts -> HasKind sig g r (KVal TRuntimeRep)
kUTupleRepAt LHere (KUTupleTysCons kr _ _) = kr
kUTupleRepAt (LThere l) (KUTupleTysCons _ _ rest) = kUTupleRepAt l rest

-- | Select one element type kind from a 'KUTupleTys' list.
kUTupleElemAt :: foreach (sig :: Sig) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) -> Lookup ts k t -> KUTupleTys sig g rs ts -> SynthKind sig g t
kUTupleElemAt _ _ (r : _) (_ : _) LHere (KUTupleTysCons _ kt _) = SynthKind (KTy KClassSort (TTypeHead SortType r)) kt
kUTupleElemAt sig g (_ : rs) (_ : ts) (LThere l) (KUTupleTysCons _ _ rest) = kUTupleElemAt sig g rs ts l rest
kUTupleElemAt _ _ [] [] l _ = case l of {}

-- | Wrap an irrelevant term typing derivation as a synthesized 'TTm' kind using 'sourceRuntime'.
termSynthKind ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (t :: Ty) ->
    WfCtx sig g ->
    HasTypeM Irrel sig (relCtx g) e t ->
    reflect e :~: TTm e ->
    Maybe (SynthKind sig g (TTm e))
termSynthKind sig g e t wg de eq = case Is (sourceResultForm e) of
    Is False -> Nothing
    Is True -> case sourceRuntime sig (relCtx g) e (relWfCtx g wg) Refl de of
        SomeRuntimeType rt -> case runtimeHead sig (relCtx g) t rt of
            Is h -> Just (SynthKind (KTy (KClassVal h) t) (KTm de rt eq))

-- | Recover a kind coercion endpoint's well-formedness from its demanded premises.
kcoEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (kco :: KCo) -> KCoHas sig g kco k1 k2 -> End k1 k2 out -> Maybe (WfKind sig g out)
kcoEnd sig entries _ g wg (KCoRefl k) (KCRefl _) end = canonicalWfKind sig entries g wg k >>=? \wk -> Just (choose end wk wk)
kcoEnd sig entries ws g wg (KCoSym kc) (KCSym d) end = kcoEnd sig entries ws g wg kc d (reverseEnd end)
kcoEnd sig entries ws g wg (KCoTrans a _) (KCTrans da _) LeftEnd = kcoEnd sig entries ws g wg a da LeftEnd
kcoEnd sig entries ws g wg (KCoTrans _ b) (KCTrans _ db) RightEnd = kcoEnd sig entries ws g wg b db RightEnd
kcoEnd _ _ _ _ _ (KCoTy _) (KCTy wk1 _ _) LeftEnd = Just wk1
kcoEnd _ _ _ _ _ (KCoTy _) (KCTy _ wk2 _) RightEnd = Just wk2
kcoEnd _ _ _ _ _ (KCoTy _) (KCTySort wk1 _ _) LeftEnd = Just wk1
kcoEnd _ _ _ _ _ (KCoTy _) (KCTySort _ wk2 _) RightEnd = Just wk2
kcoEnd _ _ _ _ _ (KCoFunK _ _ _) (KCFun _ _ km1 _ _ wk1 _ wkb1 _ trk1 _ _) LeftEnd = Just (WfKFun km1 wk1 wkb1 trk1)
kcoEnd sig _ _ g _ (KCoFunK _ kc1 kc2) (KCFun skt _ _ km2 d1 wk1 wk2 _ wkb2 _ trk2 d2) RightEnd = case kcoEnds sig g kc1 d1 of
    Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 d2 of
        Is2 _ k2b -> Just (WfKFun km2 wk2 (adjustFunBodyWfKind sig g k1a k2a kc1 k2b skt wk1 d1 wkb2) (typeRetKindAdjust k1a kc1 k2b trk2))
kcoEnd _ _ _ _ _ (KCoCoFun _ _ _) (KCCoFun kt1 ks1 _ _ wkb1 _ trk1 _ _ _ _ _) LeftEnd = Just (WfKCoFun kt1 ks1 wkb1 trk1)
kcoEnd sig _ _ g _ (KCoCoFun e1 e2 kc) (KCCoFun _ _ kt2 ks2 _ wkb2 _ trk2 d1 d2 dk _) RightEnd = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case kcoEnds sig (ECoer t1 s1 : g) kc dk of
            Is2 _ kb2 ->
                Just
                    ( WfKCoFun
                        kt2
                        ks2
                        (adjustCoFunBodyWfKind sig g t1 s1 t2 s2 e1 e2 kb2 d1 d2 wkb2)
                        (typeRetKindInstCo kb2 (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))) trk2)
                    )
kcoEnd sig entries ws g wg (KCoAllDom rco) (KCAllDom d) LeftEnd = repEnd sig entries ws g wg rco d LeftEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk
kcoEnd sig entries ws g wg (KCoAllDom rco) (KCAllDom d) RightEnd = repEnd sig entries ws g wg rco d RightEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk
kcoEnd _ _ _ _ _ (KCoKind _) (KCKind _ _ wk1 _ _) LeftEnd = Just wk1
kcoEnd _ _ _ _ _ (KCoKind _) (KCKind _ _ _ wk2 _) RightEnd = Just wk2

-- | Recover a nominal endpoint kind from its demanded premises.
nominalEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (co :: Co) -> CoHas sig g co t u -> End t u out -> Maybe (SynthKind sig g out)
nominalEnd sig entries ws g wg (CoCon d cs) (CCon ds _ _) LeftEnd = canonical sig entries g wg (TCon d) >>=? \kf -> nomSpine sig entries ws g wg cs ds (TCon d) kf LeftEnd
nominalEnd sig entries ws g wg (CoCon d cs) (CCon ds _ _) RightEnd = canonical sig entries g wg (TCon d) >>=? \kf -> nomSpine sig entries ws g wg cs ds (TCon d) kf RightEnd
nominalEnd sig entries _ g wg (CoRefl t) (CRefl _) end = canonical sig entries g wg t >>=? \k -> Just (choose end k k)
nominalEnd sig entries ws g wg (CoSym c) (CSym d) end = nominalEnd sig entries ws g wg c d (reverseEnd end)
nominalEnd sig entries ws g wg (CoTrans a _) (CTrans da _) LeftEnd = nominalEnd sig entries ws g wg a da LeftEnd
nominalEnd sig entries ws g wg (CoTrans _ b) (CTrans _ db) RightEnd = nominalEnd sig entries ws g wg b db RightEnd
nominalEnd sig _ (Just ws) g _ (CoFamily f _ ts _) (CFamily ld li ka _) end = lifted end <$> familyKinds sig g f ts ws ld li ka
nominalEnd _ _ _ _ _ (CoFamilyCong _ _) (CFamilyCong ld _ a b) end = Just (lifted end (EndKinds (KFamily ld a) (KFamily ld b)))
nominalEnd sig _ (Just ws) g _ (CoFamily f _ ts _) (CFamilyIdx ld li ka _) end =
    (\(AnyEndKinds (InstKind k1 h1) (InstKind k2 h2)) -> choose end (SynthKind k1 h1) (SynthKind k2 h2)) <$> idxFamilyKinds sig g f ts ws ld li ka
nominalEnd sig _ _ g _ (CoFamilyCong _ cs) (CFamilyIdxCong ld ds ka kb kra krb) end = case lookupVal sig ld of
    Is (MkIdxFamilyDecl _ res _ _) -> case coEndsArgs sig g cs ds of
        Is2 as bs ->
            Just
                ( choose
                    end
                    (SynthKind (kVal (substParams (revTys as) res)) (KIdxFamily ld ka kra))
                    (SynthKind (kVal (substParams (revTys bs) res)) (KIdxFamily ld kb krb))
                )
nominalEnd sig entries ws g wg (CoAppL c) (CAppL hs d) LeftEnd = case coEnds sig g c d of
    Is2 (TApp z _) _ -> projectFunctionL sig g z hs (nominalEnd sig entries ws g wg c d LeftEnd)
nominalEnd sig entries ws g wg (CoAppL c) (CAppL hs d) RightEnd = case coEnds sig g c d of
    Is2 _ (TApp z _) -> projectFunctionR sig g z hs (nominalEnd sig entries ws g wg c d RightEnd)
nominalEnd sig entries ws g wg (CoAppR c) (CAppR _ d) LeftEnd = case coEnds sig g c d of
    Is2 (TApp _ z) _ -> argumentKind sig g z <$> nominalEnd sig entries ws g wg c d LeftEnd
nominalEnd sig entries ws g wg (CoAppR c) (CAppR _ d) RightEnd = case coEnds sig g c d of
    Is2 _ (TApp _ z) -> argumentKind sig g z <$> nominalEnd sig entries ws g wg c d RightEnd
nominalEnd sig _ _ g _ c@(CoApp _ _) d@(CApp _ _ l _) LeftEnd = case coEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
nominalEnd sig _ _ g _ c@(CoCApp _ _ _) d@(CCApp _ l _) LeftEnd = case coEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
nominalEnd _ _ _ _ _ (CoMultMul _ _) (CMultMul _ _ kp1 _ kq1 _) LeftEnd = Just (SynthKind (kVal TMultiplicity) (KMultMul kp1 kq1))
nominalEnd _ _ _ _ _ (CoMultMul _ _) (CMultMul _ _ _ kp2 _ kq2) RightEnd = Just (SynthKind (kVal TMultiplicity) (KMultMul kp2 kq2))
nominalEnd sig entries ws g wg (CoSelMult c) (CSelMult view _ d) LeftEnd = funMultKind view <$> nominalEnd sig entries ws g wg c d LeftEnd
nominalEnd sig entries ws g wg (CoSelMult c) (CSelMult _ view d) RightEnd = funMultKind view <$> nominalEnd sig entries ws g wg c d RightEnd
nominalEnd sig entries ws g wg (CoSelMultR c) (CSelMultR view _ d) LeftEnd = funMultKind view <$> repEnd sig entries ws g wg c d LeftEnd
nominalEnd sig entries ws g wg (CoSelMultR c) (CSelMultR _ view d) RightEnd = funMultKind view <$> repEnd sig entries ws g wg c d RightEnd
nominalEnd _ _ _ _ _ (CoArr _ _ _ _ _) (CArr m _ kmp1 _ _ ra1 _ _ rb1 _) LeftEnd = Just (arrowRuntime m kmp1 ra1 rb1)
nominalEnd _ _ _ _ _ (CoAll _ _ _ _) (CAll m wk kb1 _ _) LeftEnd = Just (SynthKind kType (KAll m wk kb1))
nominalEnd sig entries ws g wg (CoInst c arg) (CInst d darg kt1 _) LeftEnd = case coEnds sig g c d of
    Is2 (TAll _ _ k body) _ -> case coEnds sig g arg darg of
        Is2 t1 _ -> instantiateForall sig entries g wg k body t1 (Just kt1) (nominalEnd sig entries ws g wg c d LeftEnd)
nominalEnd sig entries ws g wg (CoInstR c arg) (CInstR d darg kt1 _) LeftEnd = case coEnds sig g c d of
    Is2 f@(TPi _ _ _ a1 _) _ -> case coEnds sig g arg darg of
        Is2 t1 _ -> instantiateFun sig entries g wg f RetainedFun (unreflect t1) (nominalEnd sig entries ws g wg c d LeftEnd) (endTerm sig g arg t1 a1 darg kt1 LeftEnd)
nominalEnd sig entries ws g wg (CoCoInst c c1 _) (CCoInst d d1 _) LeftEnd = case coEnds sig g c d of
    Is2 (TCoArr _ _ a z b) _ -> instantiateNomCo sig entries g wg a z b c1 d1 (nominalEnd sig entries ws g wg c d LeftEnd)
nominalEnd sig _ _ g _ c@(CoApp _ _) d@(CApp _ _ _ r) RightEnd = case coEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
nominalEnd sig _ _ g _ c@(CoCApp _ _ _) d@(CCApp _ _ r) RightEnd = case coEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
nominalEnd _ _ _ _ _ (CoArr _ _ _ _ _) (CArr m _ _ kmp2 _ _ ra2 _ _ rb2) RightEnd = Just (arrowRuntime m kmp2 ra2 rb2)
nominalEnd _ _ _ _ _ (CoAll _ _ _ _) (CAll m wk _ kb2 _) RightEnd = Just (SynthKind kType (KAll m wk kb2))
nominalEnd sig entries ws g wg (CoInst c arg) (CInst d darg _ kt2) RightEnd = case coEnds sig g c d of
    Is2 _ (TAll _ _ k body) -> case coEnds sig g arg darg of
        Is2 _ t2 -> instantiateForall sig entries g wg k body t2 (Just kt2) (nominalEnd sig entries ws g wg c d RightEnd)
nominalEnd sig entries ws g wg (CoInstR c arg) (CInstR d darg _ kt2) RightEnd = case coEnds sig g c d of
    Is2 _ f@(TPi _ _ _ a2 _) -> case coEnds sig g arg darg of
        Is2 _ t2 -> instantiateFun sig entries g wg f RetainedFun (unreflect t2) (nominalEnd sig entries ws g wg c d RightEnd) (endTerm sig g arg t2 a2 darg kt2 RightEnd)
nominalEnd sig entries ws g wg (CoCoInst c _ c2) (CCoInst d _ d2) RightEnd = case coEnds sig g c d of
    Is2 _ (TCoArr _ _ a z b) -> instantiateNomCo sig entries g wg a z b c2 d2 (nominalEnd sig entries ws g wg c d RightEnd)
nominalEnd _ _ _ _ _ (CoExists _ _) (CExists _ (KAll _ wk a) (KAll _ wj b)) end = Just (lifted end (EndKinds (KExists wk a) (KExists wj b)))
nominalEnd _ _ _ _ _ (CoAllD _ _ _ _) (CAllD _ _ km1 _ _ wk1 _ kb1 _ _) LeftEnd = Just (SynthKind kType (KAll km1 wk1 kb1))
nominalEnd sig _ _ g _ (CoAllD _ _ kco cb) (CAllD skt _ _ km2 dk wk1 wk2 _ kb2 db) RightEnd = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 _ b2 -> Just (SynthKind kType (KAll km2 wk2 (adjustAllBodyKind sig g k1 k2 kco b2 skt wk1 dk kb2)))
nominalEnd sig _ _ g _ (CoGReflFun h _) (CGReflFun (KCast _ kh _)) LeftEnd = Just (stored sig g h kh)
nominalEnd sig _ _ g _ (CoGReflFun h c) (CGReflFun kt) RightEnd = Just (stored sig g (TCast h c) kt)
nominalEnd sig _ _ g _ (CoGRefl t _) (CGRefl kt _ _) LeftEnd = Just (stored sig g t kt)
nominalEnd sig _ _ g _ (CoPi tm vl _ mp a c) (CPi _ kmp ka kb _ d) LeftEnd = case coEnds sig (ERet a : g) c d of
    Is2 b _ -> Just (SynthKind kType (retainedKind sig g tm vl mp a b kmp ka kb))
nominalEnd sig _ _ g _ (CoPiD tm vl _ cpi c c2) (CPiD _ dcpi kmp1 _ dc ka _ kb _ d) LeftEnd = case coEnds sig g cpi dcpi of
    Is2 mp1 _ -> case coEnds sig g c dc of
        Is2 a _ -> case coEnds sig (ERet a : g) c2 d of
            Is2 b _ -> Just (SynthKind kType (retainedKind sig g tm vl mp1 a b kmp1 ka kb))
nominalEnd sig entries _ g wg (CoCoArr e1 e2 _) (CCoArr kt1 ks1 _ _ kb1 _ d1 d2 _ _) LeftEnd = case coEnds sig g e1 d1 of
    Is2 t1 _ -> case coEnds sig g e2 d2 of
        Is2 s1 _ -> case kindOfD sig g t1 kt1 of
            Is k1 -> case kindOfD sig g s1 ks1 of
                Is k1' ->
                    canonicalWfResultKind sig entries g wg k1 >>=? \wrk1 ->
                        canonicalWfResultKind sig entries g wg k1' >>=? \wrk1' ->
                            Just (SynthKind kType (KCoArr wrk1 wrk1' kt1 ks1 kb1))
nominalEnd sig entries ws g wg (CoPiDom c) (CPiDom d) LeftEnd = case coEnds sig g c d of
    Is2 t1 _ -> funDomain t1 RetainedFun <$> nominalEnd sig entries ws g wg c d LeftEnd
nominalEnd sig entries ws g wg (CoDom c) (CDom view _ d) LeftEnd = case coEnds sig g c d of
    Is2 t1 _ -> funDomain t1 view <$> nominalEnd sig entries ws g wg c d LeftEnd
nominalEnd sig entries ws g wg (CoCod c) (CCod d) LeftEnd = case coEnds sig g c d of
    Is2 (TArr _ _ _ _ h2 _ b) _ -> arrCodomain h2 b <$> nominalEnd sig entries ws g wg c d LeftEnd
nominalEnd sig entries ws g wg (CoKindDom kco) (CKindDom dk) LeftEnd = case kcoEnds sig g kco dk of
    Is2 (KTy (KClassVal h) _) _ ->
        kcoEnd sig entries ws g wg kco dk LeftEnd >>=? \(WfKTy _ ka) -> Just (SynthKind (KTy KClassSort h) ka)
nominalEnd sig entries ws g wg (CoKindDom kco) (CKindDomSort dk) LeftEnd =
    kcoEnd sig entries ws g wg kco dk LeftEnd >>=? \(WfKTypeHead kr) -> Just (SynthKind (KTy KClassSort TSort) (KTypeHead kr))
nominalEnd sig entries ws g wg (CoCoArrL c) (CCoArrL d) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArr _ _ t _ _) _ -> repEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KCoArr _ _ kt _ _)) -> Just (stored sig g t kt)
nominalEnd sig entries ws g wg (CoCoArrR c) (CCoArrR d) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArr _ _ _ t _) _ -> repEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KCoArr _ _ _ kt _)) -> Just (stored sig g t kt)
nominalEnd sig _ _ g _ (CoPi tm _ vr mp a c) (CPi _ kmp ka _ kb d) RightEnd = case coEnds sig (ERet a : g) c d of
    Is2 _ b -> Just (SynthKind kType (retainedKind sig g tm vr mp a b kmp ka kb))
nominalEnd sig _ _ g _ (CoPiD tm _ vr cpi c c2) (CPiD _ dcpi _ kmp2 dc ka ka' _ kb d) RightEnd = case coEnds sig g cpi dcpi of
    Is2 _ mp2 -> case coEnds sig g c dc of
        Is2 a a' -> case coEnds sig (ERet a : g) c2 d of
            Is2 _ b -> Just (SynthKind kType (retainedKind sig g tm vr mp2 a' (instTm (shiftTy (Succ Zero) b) (ECast (EVar Zero) (CoSym (shiftCo Zero c)))) kmp2 ka' (castBodyKind sig g a a' c b dc ka kb)))
nominalEnd sig entries _ g wg (CoCoArr e1 e2 b) (CCoArr _ _ kt2 ks2 _ kb2 d1 d2 db _) RightEnd = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) b db of
            Is2 _ b2 -> case kindOfD sig g t2 kt2 of
                Is k2 -> case kindOfD sig g s2 ks2 of
                    Is k2' ->
                        canonicalWfResultKind sig entries g wg k2 >>=? \wrk2 ->
                            canonicalWfResultKind sig entries g wg k2' >>=? \wrk2' ->
                                Just (SynthKind kType (KCoArr wrk2 wrk2' kt2 ks2 (castCoArrBodyKind sig g t1 s1 t2 s2 e1 e2 b2 d1 d2 kb2)))
nominalEnd sig entries ws g wg (CoPiDom c) (CPiDom d) RightEnd = case coEnds sig g c d of
    Is2 _ t2 -> funDomain t2 RetainedFun <$> nominalEnd sig entries ws g wg c d RightEnd
nominalEnd sig entries ws g wg (CoDom c) (CDom _ view d) RightEnd = case coEnds sig g c d of
    Is2 _ t2 -> funDomain t2 view <$> nominalEnd sig entries ws g wg c d RightEnd
nominalEnd sig entries ws g wg (CoCod c) (CCod d) RightEnd = case coEnds sig g c d of
    Is2 _ (TArr _ _ _ _ h2 _ b) -> arrCodomain h2 b <$> nominalEnd sig entries ws g wg c d RightEnd
nominalEnd sig entries ws g wg (CoKindDom kco) (CKindDom dk) RightEnd = case kcoEnds sig g kco dk of
    Is2 _ (KTy (KClassVal h) _) ->
        kcoEnd sig entries ws g wg kco dk RightEnd >>=? \(WfKTy _ ka) -> Just (SynthKind (KTy KClassSort h) ka)
nominalEnd sig entries ws g wg (CoKindDom kco) (CKindDomSort dk) RightEnd =
    kcoEnd sig entries ws g wg kco dk RightEnd >>=? \(WfKTypeHead kr) -> Just (SynthKind (KTy KClassSort TSort) (KTypeHead kr))
nominalEnd sig entries ws g wg (CoCoArrL c) (CCoArrL d) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArr _ _ t _ _) -> repEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KCoArr _ _ kt _ _)) -> Just (stored sig g t kt)
nominalEnd sig entries ws g wg (CoCoArrR c) (CCoArrR d) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArr _ _ _ t _) -> repEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KCoArr _ _ _ kt _)) -> Just (stored sig g t kt)
nominalEnd sig entries ws g wg (CoNth i c) (CNthCon d eq _ l _) LeftEnd = case coEnds sig g c d of
    Is2 u _ -> case isConSpineVal (tConSpine u) eq of
        Is2 _ ts -> case lookupVal ts l of
            Is want -> originKind sig entries ws g wg i c want d LeftEnd <|> projectSpine sig entries g wg u eq l (nominalEnd sig entries ws g wg c d LeftEnd)
nominalEnd sig entries ws g wg (CoNth i c) (CNthCon d _ eq _ l) RightEnd = case coEnds sig g c d of
    Is2 _ u -> case isConSpineVal (tConSpine u) eq of
        Is2 _ ts -> case lookupVal ts l of
            Is want -> originKind sig entries ws g wg i c want d RightEnd <|> projectSpine sig entries g wg u eq l (nominalEnd sig entries ws g wg c d RightEnd)
nominalEnd sig entries ws g wg (CoNth i c) (CNthPro d l _) LeftEnd = case coEnds sig g c d of
    Is2 (TPro _ _ _ fs) _ -> case lookupVal fs l of
        Is want -> originKind sig entries ws g wg i c want d LeftEnd <|> projectPromoted sig entries g wg fs l (nominalEnd sig entries ws g wg c d LeftEnd)
nominalEnd sig entries ws g wg (CoNth i c) (CNthPro d _ l) RightEnd = case coEnds sig g c d of
    Is2 _ (TPro _ _ _ fs) -> case lookupVal fs l of
        Is want -> originKind sig entries ws g wg i c want d RightEnd <|> projectPromoted sig entries g wg fs l (nominalEnd sig entries ws g wg c d RightEnd)
nominalEnd sig entries (Just ws) g wg c@(CoFieldR _ _ xs kos es operand) h@(CFieldR d le _ ld lc _ _ sa ok _ _) LeftEnd = case rcoEnds sig g operand d of
    Is2 l _ -> case coEnds sig g c h of
        Is2 want _ -> fromField sig g l l xs kos es want ws le le ld lc sa ok (repEnd sig entries (Just ws) g wg operand d LeftEnd)
nominalEnd sig entries (Just ws) g wg c@(CoFieldR j _ xs kos es operand) h@(CFieldR d le re ld lc sl1 sl2 sa ok _ _) RightEnd = case rcoEnds sig g operand d of
    Is2 l r -> case coEnds sig g c h of
        Is2 _ want ->
            rightField
                sig
                g
                l
                r
                xs
                kos
                es
                want
                ws
                le
                re
                ld
                lc
                sa
                ok
                (repEnd sig entries (Just ws) g wg operand d LeftEnd)
                (repEnd sig entries (Just ws) g wg operand d RightEnd)
                (\(Is slots) (Is as) (Is bs) -> repProjection slots j operand as bs xs kos es d le re ld lc sl1 sl2 ok)
nominalEnd sig _ _ g wg c@(CoCase _ _ _ _) d@(CCase _ _ _ l _) LeftEnd = case coEnds sig g c d of
    Is2 (TTm e) _ -> case typeOfD sig (relCtx g) e l of Is t -> termSynthKind sig g e t wg l Refl
nominalEnd sig _ _ g wg c@(CoCase _ _ _ _) d@(CCase _ _ _ _ r) RightEnd = case coEnds sig g c d of
    Is2 _ (TTm e) -> case typeOfD sig (relCtx g) e r of Is t -> termSynthKind sig g e t wg r Refl
nominalEnd sig _ _ g wg c@(CoAppE _ _) d@(CAppE _ _ l _) LeftEnd = case coEnds sig g c d of
    Is2 (TTm e) _ -> case typeOfD sig (relCtx g) e l of Is t -> termSynthKind sig g e t wg l Refl
nominalEnd sig _ _ g wg c@(CoAppE _ _) d@(CAppE _ _ _ r) RightEnd = case coEnds sig g c d of
    Is2 _ (TTm e) -> case typeOfD sig (relCtx g) e r of Is t -> termSynthKind sig g e t wg r Refl
nominalEnd sig _ _ g wg c@(CoCaseR _ _ _ _ _ _ _) d@(CCaseR _ _ _ _ l _) LeftEnd = case coEnds sig g c d of
    Is2 (TTm e) _ -> case typeOfD sig (relCtx g) e l of Is t -> termSynthKind sig g e t wg l Refl
nominalEnd sig _ _ g wg c@(CoCaseR _ _ _ _ _ _ _) d@(CCaseR _ _ _ _ _ r) RightEnd = case coEnds sig g c d of
    Is2 _ (TTm e) -> case typeOfD sig (relCtx g) e r of Is t -> termSynthKind sig g e t wg r Refl
nominalEnd sig _ _ g wg (CoStep _ e) (CStep _ d _) RightEnd = case typeOfD sig (relCtx g) e d of
    Is t -> eqTy (reflect e) (TTm e) >>=? \Refl -> termSynthKind sig g e t wg d Refl
nominalEnd sig _ _ g _ (CoLam tm mp ca cb) (CLam kmp da cr1 _ ka1 _ db du1 fr1 rt1@(RuntimeType kr1 kb1) _ _ _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 _ -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
            Is b1 -> case kindOfD sig g a1 ka1 of
                Is (KTy KClassSort h1@(TTypeHead _ _)) -> case runtimeHead sig g (lowerTy b1) rt1 of
                    Is hr@(TTypeHead _ _) ->
                        Just
                            ( SynthKind
                                (kVal (TArr tm (TTm (EMatch Unmatchable)) mp h1 hr a1 (lowerTy b1)))
                                ( KTm
                                    (TyLam (relWkKind g kmp) cr1 (relWkKind g ka1) du1 fr1 (relWkRuntime g rt1))
                                    (liftedResult (KArr (KTm TyMatch (liftedResult KMatchability) Refl) (relWkKind g kmp) (isConcreteRepKind cr1) (relWkKind g kr1) (relWkKind g ka1) (relWkKind g kb1)))
                                    Refl
                                )
                            )
nominalEnd sig _ _ g _ (CoLam tm mp ca cb) (CLam kmp da cr1 cr2 ka1 ka2 db _ _ _ du2 fr2 rt2@(RuntimeType kr2 kb2)) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 _ u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
            Is b2 -> case kindOfD sig g a2 ka2 of
                Is (KTy KClassSort h2@(TTypeHead _ _)) -> case runtimeHead sig g (lowerTy b2) rt2 of
                    Is hr@(TTypeHead _ _) ->
                        let du2' = adjustLamBodyTyFresh sig g a1 a2 ca (unreflect u2) b2 da (RuntimeType (isConcreteRepKind cr1) ka1) du2 fr2
                         in Just
                                ( SynthKind
                                    (kVal (TArr tm (TTm (EMatch Unmatchable)) mp h2 hr a2 (lowerTy b2)))
                                    ( KTm
                                        (TyLam (relWkKind g kmp) cr2 (relWkKind g ka2) du2' fr2 (relWkRuntime g rt2))
                                        (liftedResult (KArr (KTm TyMatch (liftedResult KMatchability) Refl) (relWkKind g kmp) (isConcreteRepKind cr2) (relWkKind g kr2) (relWkKind g ka2) (relWkKind g kb2)))
                                        Refl
                                    )
                                )
nominalEnd sig _ _ g _ (CoLamR tm vl _ mp ca cb) (CLamR _ kmp da ka1 _ db kr1 du1 _ _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ERet a1 : g) cb db of
        Is2 u1 _ -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u1) du1 of
            Is r1 ->
                let kd = retainedKind sig (relCtx g) tm vl mp a1 r1 (relWkKind g kmp) (relWkKind g ka1) kr1
                 in Just (SynthKind (kVal (mkRetFun tm vl mp a1 r1)) (KTm (TyLamR (relWkKind g kmp) (relWkKind g ka1) kr1 du1) (liftedResult kd) Refl))
nominalEnd sig _ _ g _ (CoLamR tm _ vr mp ca cb) (CLamR _ kmp da ka1 ka2 db _ _ kr2 du2) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
        Is2 _ u2 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
            Is r2 ->
                let r2' = instTm (shiftTy (Succ Zero) r2) (ECast (EVar Zero) (CoSym (shiftCo Zero ca)))
                    kr2' = castBodyKind sig (relCtx g) a1 a2 ca r2 (relWkCo g da) (relWkKind g ka1) kr2
                    du2' = adjustLamRBodyTy sig g a1 a2 ca (unreflect u2) r2 da ka1 du2
                    kd = retainedKind sig (relCtx g) tm vr mp a2 r2' (relWkKind g kmp) (relWkKind g ka2) kr2'
                 in Just (SynthKind (kVal (mkRetFun tm vr mp a2 r2')) (KTm (TyLamR (relWkKind g kmp) (relWkKind g ka2) kr2' du2') (liftedResult kd) Refl))
nominalEnd sig _ _ g _ (CoTLam tm kco cb) (CTLam _ dk wk1 _ db kr1 du1 _ _) LeftEnd = case kcoEnds sig g kco dk of
    Is2 k1 _ -> case coEnds sig (EType k1 : g) cb db of
        Is2 u1 _ -> case typeOfD sig (EType k1 : relCtx g) (unreflect u1) du1 of
            Is r1 ->
                let kd = KAll (KTm TyMatch (liftedResult KMatchability) Refl) (relWkWfKind g wk1) kr1
                 in Just (SynthKind (kVal (TAll tm (TTm (EMatch Unmatchable)) k1 r1)) (KTm (TyTLam (relWkWfKind g wk1) kr1 du1) (liftedResult kd) Refl))
nominalEnd sig _ _ g _ (CoTLam tm kco cb) (CTLam skt dk wk1 wk2 db _ _ kr2 du2) RightEnd = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 _ u2 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
            Is r2 ->
                let kr2' = adjustAllBodyKind sig (relCtx g) k1 k2 kco r2 skt (relWkWfKind g wk1) (relWkKCo g dk) kr2
                    du2' = adjustTLamBodyTy sig g k1 k2 kco (unreflect u2) r2 skt wk1 dk du2
                    kd = KAll (KTm TyMatch (liftedResult KMatchability) Refl) (relWkWfKind g wk2) kr2'
                 in Just (SynthKind (kVal (TAll tm (TTm (EMatch Unmatchable)) k2 (adjustAllBody k1 kco r2))) (KTm (TyTLam (relWkWfKind g wk2) kr2' du2') (liftedResult kd) Refl))
nominalEnd sig entries _ g wg (CoCoLam e1 e2 cb) (CCoLam kt1 ks1 _ _ d1 d2 db _ kr1 du1 _ _) LeftEnd = case coEnds sig g e1 d1 of
    Is2 t1 _ -> case coEnds sig g e2 d2 of
        Is2 s1 _ -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 u1 _ -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                Is r1 -> case kindOfD sig g t1 kt1 of
                    Is k1 -> case kindOfD sig g s1 ks1 of
                        Is k1' ->
                            canonicalWfResultKind sig entries g wg k1 >>=? \wrk1 ->
                                canonicalWfResultKind sig entries g wg k1' >>=? \wrk1' ->
                                    let kd = KCoArr (relWkWfResultKind g wrk1) (relWkWfResultKind g wrk1') (relWkKind g kt1) (relWkKind g ks1) kr1
                                     in Just (SynthKind (kVal (TCoArr k1 k1' t1 s1 r1)) (KTm (TyCoLam (relWkWfResultKind g wrk1) (relWkWfResultKind g wrk1') (relWkKind g kt1) (relWkKind g ks1) kr1 du1) (liftedResult kd) Refl))
nominalEnd sig entries _ g wg (CoCoLam e1 e2 cb) (CCoLam _ _ kt2 ks2 d1 d2 db _ _ _ kr2 du2) RightEnd = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 _ u2 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                Is r2 -> case kindOfD sig g t2 kt2 of
                    Is k2 -> case kindOfD sig g s2 ks2 of
                        Is k2' ->
                            canonicalWfResultKind sig entries g wg k2 >>=? \wrk2 ->
                                canonicalWfResultKind sig entries g wg k2' >>=? \wrk2' ->
                                    let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                                        kr2' = castCoArrBodyKind sig (relCtx g) t1 s1 t2 s2 e1 e2 r2 (relWkCo g d1) (relWkCo g d2) kr2
                                        du2' = adjustCoLamBodyTy sig g t1 s1 t2 s2 e1 e2 (unreflect u2) r2 d1 d2 du2
                                        kd = KCoArr (relWkWfResultKind g wrk2) (relWkWfResultKind g wrk2') (relWkKind g kt2) (relWkKind g ks2) kr2'
                                     in Just (SynthKind (kVal (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) r2) eta))) (KTm (TyCoLam (relWkWfResultKind g wrk2) (relWkWfResultKind g wrk2') (relWkKind g kt2) (relWkKind g ks2) kr2' du2') (liftedResult kd) Refl))
nominalEnd sig _ _ g _ (CoFix ca _) (CFix da ka1 _ _ du1 _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> Just (SynthKind (kVal a1) (KTm (TyFix (relWkKind g ka1) du1) (liftedResult (relWkKind g ka1)) Refl))
nominalEnd sig _ _ g _ (CoFix ca cb) (CFix da ka1 ka2 db _ du2) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 _ u2 -> Just (SynthKind (kVal a2) (KTm (TyFix (relWkKind g ka2) (adjustFixBodyTy sig g a1 a2 ca (unreflect u2) da ka1 ka2 du2)) (liftedResult (relWkKind g ka2)) Refl))
nominalEnd sig _ _ g wg (CoLet mp ca ce cb) (CLet kmp da ka1 _ de dv1 _ db du1 fr1 li1 _ _ _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig g ce de of
        Is2 v1 _ -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 _ -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
                Is r1 -> termSynthKind sig g (ELet mp a1 (unreflect v1) (unreflect u1)) (lowerTy r1) wg (TyLet (relWkKind g kmp) (relWkKind g ka1) dv1 du1 fr1 li1) Refl
nominalEnd sig _ _ g wg (CoLet mp ca ce cb) (CLet kmp da ka1 ka2 de _ dv2 db _ _ _ du2 fr2 li2) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig g ce de of
        Is2 _ v2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 _ u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                Is r2 ->
                    termSynthKind
                        sig
                        g
                        (ELet mp a2 (unreflect v2) (adjustLamBody ca (unreflect u2)))
                        (lowerTy r2)
                        wg
                        (TyLet (relWkKind g kmp) (relWkKind g ka2) dv2 (adjustLamBodyTyFresh sig g a1 a2 ca (unreflect u2) r2 da (liftedResult ka1) du2 fr2) fr2 (letIndexAdjustLamBody ca mp (unreflect u2) li2))
                        Refl
nominalEnd sig _ _ g _ (CoAbsurd dr _ _) (CAbsurd ddr rt1 _ dc1 ap1 _ _) LeftEnd = case coEnds sig g dr ddr of
    Is2 r1 _ -> case runtimeHead sig g r1 rt1 of
        Is h1 -> Just (SynthKind (KTy (KClassVal h1) r1) (KTm (TyAbsurd dc1 ap1 (relWkRuntime g rt1)) (relWkRuntime g rt1) Refl))
nominalEnd sig _ _ g _ (CoAbsurd dr _ _) (CAbsurd ddr _ rt2 _ _ dc2 ap2) RightEnd = case coEnds sig g dr ddr of
    Is2 _ r2 -> case runtimeHead sig g r2 rt2 of
        Is h2 -> Just (SynthKind (KTy (KClassVal h2) r2) (KTm (TyAbsurd dc2 ap2 (relWkRuntime g rt2)) (relWkRuntime g rt2) Refl))
nominalEnd _ _ _ _ _ (CoTypeHead _ _) (CTypeHead _ kr1 _) LeftEnd = Just (SynthKind (KTy KClassSort TSort) (KTypeHead kr1))
nominalEnd _ _ _ _ _ (CoTypeHead _ _) (CTypeHead _ _ kr2) RightEnd = Just (SynthKind (KTy KClassSort TSort) (KTypeHead kr2))
nominalEnd sig entries ws g wg (CoTypeHeadRep c) (CTypeHeadRep d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KTypeHead kr)) -> Just (SynthKind (kVal TRuntimeRep) kr)
nominalEnd sig entries ws g wg (CoTypeHeadRep c) (CTypeHeadRep d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KTypeHead kr)) -> Just (SynthKind (kVal TRuntimeRep) kr)
nominalEnd _ _ _ _ _ (CoRepBoxed _) (CRepBoxed _ kl1 _) LeftEnd = Just (SynthKind (kVal TRuntimeRep) (KRepBoxed kl1))
nominalEnd _ _ _ _ _ (CoRepBoxed _) (CRepBoxed _ _ kl2) RightEnd = Just (SynthKind (kVal TRuntimeRep) (KRepBoxed kl2))
nominalEnd sig entries ws g wg (CoRepBoxedLev c) (CRepBoxedLev d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KRepBoxed kl)) -> Just (SynthKind (kVal TLevity) kl)
nominalEnd sig entries ws g wg (CoRepBoxedLev c) (CRepBoxedLev d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KRepBoxed kl)) -> Just (SynthKind (kVal TLevity) kl)
nominalEnd _ _ _ _ _ (CoRepTuple _) (CRepTuple _ krs1 _) LeftEnd = Just (SynthKind (kVal TRuntimeRep) (KRepTuple krs1))
nominalEnd _ _ _ _ _ (CoRepTuple _) (CRepTuple _ _ krs2) RightEnd = Just (SynthKind (kVal TRuntimeRep) (KRepTuple krs2))
nominalEnd sig entries ws g wg (CoRepTupleNth _ c) (CRepTupleNth d l _) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KRepTuple krs)) -> Just (SynthKind (kVal TRuntimeRep) (kRepAt l krs))
nominalEnd sig entries ws g wg (CoRepTupleNth _ c) (CRepTupleNth d _ l) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KRepTuple krs)) -> Just (SynthKind (kVal TRuntimeRep) (kRepAt l krs))
nominalEnd _ _ _ _ _ (CoRepSum _) (CRepSum _ krs1 _) LeftEnd = Just (SynthKind (kVal TRuntimeRep) (KRepSum krs1))
nominalEnd _ _ _ _ _ (CoRepSum _) (CRepSum _ _ krs2) RightEnd = Just (SynthKind (kVal TRuntimeRep) (KRepSum krs2))
nominalEnd sig entries ws g wg (CoRepSumNth _ c) (CRepSumNth d l _) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KRepSum krs)) -> Just (SynthKind (kVal TRuntimeRep) (kRepAt l krs))
nominalEnd sig entries ws g wg (CoRepSumNth _ c) (CRepSumNth d _ l) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KRepSum krs)) -> Just (SynthKind (kVal TRuntimeRep) (kRepAt l krs))
nominalEnd _ _ _ _ _ (CoStatePrim _) (CStatePrim _ ks1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple []))) (KStatePrim ks1))
nominalEnd _ _ _ _ _ (CoStatePrim _) (CStatePrim _ _ ks2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple []))) (KStatePrim ks2))
nominalEnd sig entries ws g wg (CoStatePrimDom c) (CStatePrimDom d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KStatePrim ks)) -> Just (SynthKind kType ks)
nominalEnd sig entries ws g wg (CoStatePrimDom c) (CStatePrimDom d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KStatePrim ks)) -> Just (SynthKind kType ks)
nominalEnd sig _ _ g _ (CoUTuple crs _) (CUTuple dcrs _ k1 _) LeftEnd = case coEndsArgs sig g crs dcrs of
    Is2 rs1 _ -> Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple rs1))) (KUTuple k1))
nominalEnd sig _ _ g _ (CoUTuple crs _) (CUTuple dcrs _ _ k2) RightEnd = case coEndsArgs sig g crs dcrs of
    Is2 _ rs2 -> Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple rs2))) (KUTuple k2))
nominalEnd sig entries ws g wg (CoUTupleRepNth _ c) (CUTupleRepNth d l _) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KUTuple kuts)) -> Just (SynthKind (kVal TRuntimeRep) (kUTupleRepAt l kuts))
nominalEnd sig entries ws g wg (CoUTupleRepNth _ c) (CUTupleRepNth d _ l) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KUTuple kuts)) -> Just (SynthKind (kVal TRuntimeRep) (kUTupleRepAt l kuts))
nominalEnd sig entries ws g wg (CoUTupleElemNth _ c) (CUTupleElemNth d l _) LeftEnd = case coEnds sig g c d of
    Is2 (TUnboxedTuple rs1 ts1) _ ->
        nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KUTuple kuts)) -> Just (kUTupleElemAt sig g rs1 ts1 l kuts)
nominalEnd sig entries ws g wg (CoUTupleElemNth _ c) (CUTupleElemNth d _ l) RightEnd = case coEnds sig g c d of
    Is2 _ (TUnboxedTuple rs2 ts2) ->
        nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KUTuple kuts)) -> Just (kUTupleElemAt sig g rs2 ts2 l kuts)
nominalEnd sig _ _ g _ (CoUSum crs _) (CUSum dcrs _ k1 _) LeftEnd = case coEndsArgs sig g crs dcrs of
    Is2 rs1 _ -> Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum rs1))) (KUSum k1))
nominalEnd sig _ _ g _ (CoUSum crs _) (CUSum dcrs _ _ k2) RightEnd = case coEndsArgs sig g crs dcrs of
    Is2 _ rs2 -> Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum rs2))) (KUSum k2))
nominalEnd sig entries ws g wg (CoUSumRepNth _ c) (CUSumRepNth d l _) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KUSum kuts)) -> Just (SynthKind (kVal TRuntimeRep) (kUTupleRepAt l kuts))
nominalEnd sig entries ws g wg (CoUSumRepNth _ c) (CUSumRepNth d _ l) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KUSum kuts)) -> Just (SynthKind (kVal TRuntimeRep) (kUTupleRepAt l kuts))
nominalEnd sig entries ws g wg (CoUSumElemNth _ c) (CUSumElemNth d l _) LeftEnd = case coEnds sig g c d of
    Is2 (TUnboxedSum rs1 ts1) _ ->
        nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KUSum kuts)) -> Just (kUTupleElemAt sig g rs1 ts1 l kuts)
nominalEnd sig entries ws g wg (CoUSumElemNth _ c) (CUSumElemNth d _ l) RightEnd = case coEnds sig g c d of
    Is2 _ (TUnboxedSum rs2 ts2) ->
        nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KUSum kuts)) -> Just (kUTupleElemAt sig g rs2 ts2 l kuts)
nominalEnd _ _ _ _ _ (CoSizeUp _) (CSizeUp _ ki1 _) LeftEnd = Just (SynthKind (kVal TSize) (KSizeUp ki1))
nominalEnd _ _ _ _ _ (CoSizeUp _) (CSizeUp _ _ ki2) RightEnd = Just (SynthKind (kVal TSize) (KSizeUp ki2))
nominalEnd sig entries ws g wg (CoSizeUpDom c) (CSizeUpDom d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KSizeUp ki)) -> Just (SynthKind (kVal TSize) ki)
nominalEnd sig entries ws g wg (CoSizeUpDom c) (CSizeUpDom d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KSizeUp ki)) -> Just (SynthKind (kVal TSize) ki)
nominalEnd _ _ _ _ _ (CoSizeMax _ _) (CSizeMax _ _ ki1 _ kj1 _) LeftEnd = Just (SynthKind (kVal TSize) (KSizeMax ki1 kj1))
nominalEnd _ _ _ _ _ (CoSizeMax _ _) (CSizeMax _ _ _ ki2 _ kj2) RightEnd = Just (SynthKind (kVal TSize) (KSizeMax ki2 kj2))
nominalEnd _ _ _ _ _ (CoSizeFin _) (CSizeFin _ ki1 _) LeftEnd = Just (SynthKind (kVal TExtSize) (KSizeFin ki1))
nominalEnd _ _ _ _ _ (CoSizeFin _) (CSizeFin _ _ ki2) RightEnd = Just (SynthKind (kVal TExtSize) (KSizeFin ki2))
nominalEnd sig entries ws g wg (CoSizeFinDom c) (CSizeFinDom d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KSizeFin ki)) -> Just (SynthKind (kVal TSize) ki)
nominalEnd sig entries ws g wg (CoSizeFinDom c) (CSizeFinDom d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KSizeFin ki)) -> Just (SynthKind (kVal TSize) ki)
nominalEnd _ _ _ _ _ (CoSizeLt _ _ _) (CSizeLt _ _ ki1 _ kj1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLt ki1 kj1))
nominalEnd _ _ _ _ _ (CoSizeLt _ _ _) (CSizeLt _ _ _ ki2 _ kj2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLt ki2 kj2))
nominalEnd _ _ _ _ _ (CoSizeLe _ _ _) (CSizeLe _ _ ki1 _ kj1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLe ki1 kj1))
nominalEnd _ _ _ _ _ (CoSizeLe _ _ _) (CSizeLe _ _ _ ki2 _ kj2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLe ki2 kj2))
nominalEnd sig entries ws g wg (CoSizeOrdL c) (CSizeOrdLtL d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \case
        SynthKind _ (KSizeLt ki _) -> Just (SynthKind (kVal TSize) ki)
nominalEnd sig entries ws g wg (CoSizeOrdL c) (CSizeOrdLtL d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \case
        SynthKind _ (KSizeLt ki _) -> Just (SynthKind (kVal TSize) ki)
nominalEnd sig entries ws g wg (CoSizeOrdR c) (CSizeOrdLtR d) LeftEnd = case coEnds sig g c d of
    Is2 (TSizeLt s1 _ _) _ ->
        nominalEnd sig entries ws g wg c d LeftEnd >>=? \case
            SynthKind _ (KSizeLt _ kj) -> Just (SynthKind (sizeSortKind s1) kj)
nominalEnd sig entries ws g wg (CoSizeOrdR c) (CSizeOrdLtR d) RightEnd = case coEnds sig g c d of
    Is2 _ (TSizeLt s2 _ _) ->
        nominalEnd sig entries ws g wg c d RightEnd >>=? \case
            SynthKind _ (KSizeLt _ kj) -> Just (SynthKind (sizeSortKind s2) kj)
nominalEnd sig entries ws g wg (CoSizeOrdL c) (CSizeOrdLeL d) LeftEnd = case coEnds sig g c d of
    Is2 (TSizeLe s1 _ _) _ ->
        nominalEnd sig entries ws g wg c d LeftEnd >>=? \case
            SynthKind _ (KSizeLe ki _) -> Just (SynthKind (sizeSortKind s1) ki)
nominalEnd sig entries ws g wg (CoSizeOrdL c) (CSizeOrdLeL d) RightEnd = case coEnds sig g c d of
    Is2 _ (TSizeLe s2 _ _) ->
        nominalEnd sig entries ws g wg c d RightEnd >>=? \case
            SynthKind _ (KSizeLe ki _) -> Just (SynthKind (sizeSortKind s2) ki)
nominalEnd sig entries ws g wg (CoSizeOrdR c) (CSizeOrdLeR d) LeftEnd = case coEnds sig g c d of
    Is2 (TSizeLe s1 _ _) _ ->
        nominalEnd sig entries ws g wg c d LeftEnd >>=? \case
            SynthKind _ (KSizeLe _ kj) -> Just (SynthKind (sizeSortKind s1) kj)
nominalEnd sig entries ws g wg (CoSizeOrdR c) (CSizeOrdLeR d) RightEnd = case coEnds sig g c d of
    Is2 _ (TSizeLe s2 _ _) ->
        nominalEnd sig entries ws g wg c d RightEnd >>=? \case
            SynthKind _ (KSizeLe _ kj) -> Just (SynthKind (sizeSortKind s2) kj)
nominalEnd _ _ _ _ _ (CoSizeSub _ _) (CSizeSub _ _ ka1 _ kb1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeSub ka1 kb1))
nominalEnd _ _ _ _ _ (CoSizeSub _ _) (CSizeSub _ _ _ ka2 _ kb2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeSub ka2 kb2))
nominalEnd sig entries ws g wg (CoSizeSubL c) (CSizeSubL d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \case
        SynthKind _ (KSizeSub ka _) -> Just (SynthKind kType ka)
nominalEnd sig entries ws g wg (CoSizeSubL c) (CSizeSubL d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \case
        SynthKind _ (KSizeSub ka _) -> Just (SynthKind kType ka)
nominalEnd sig entries ws g wg (CoSizeSubR c) (CSizeSubR d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \case
        SynthKind _ (KSizeSub _ kb) -> Just (SynthKind kType kb)
nominalEnd sig entries ws g wg (CoSizeSubR c) (CSizeSubR d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \case
        SynthKind _ (KSizeSub _ kb) -> Just (SynthKind kType kb)
nominalEnd _ _ _ _ _ (CoDelayed _ _ _) (CDelayed _ _ kmf1 _ ki1 _ kf1 _) LeftEnd = Just (SynthKind kType (KDelayed kmf1 ki1 kf1))
nominalEnd _ _ _ _ _ (CoDelayed _ _ _) (CDelayed _ _ _ kmf2 _ ki2 _ kf2) RightEnd = Just (SynthKind kType (KDelayed kmf2 ki2 kf2))
nominalEnd sig entries ws g wg (CoDelayedSize r) (CDelayedSize d) LeftEnd = case rcoEnds sig g r d of
    Is2 (TDelayed s1 _ _ _) _ ->
        repEnd sig entries ws g wg r d LeftEnd >>=? \(SynthKind _ (KDelayed _ ki _)) -> Just (SynthKind (sizeSortKind s1) ki)
nominalEnd sig entries ws g wg (CoDelayedSize r) (CDelayedSize d) RightEnd = case rcoEnds sig g r d of
    Is2 _ (TDelayed s2 _ _ _) ->
        repEnd sig entries ws g wg r d RightEnd >>=? \(SynthKind _ (KDelayed _ ki _)) -> Just (SynthKind (sizeSortKind s2) ki)
nominalEnd sig entries ws g wg (CoDelayedFn r) (CDelayedFn d) LeftEnd = case rcoEnds sig g r d of
    Is2 (TDelayed _ _ _ f1) _ ->
        repEnd sig entries ws g wg r d LeftEnd >>=? \(SynthKind _ (KDelayed _ _ kf)) -> Just (stored sig g f1 kf)
nominalEnd sig entries ws g wg (CoDelayedFn r) (CDelayedFn d) RightEnd = case rcoEnds sig g r d of
    Is2 _ (TDelayed _ _ _ f2) ->
        repEnd sig entries ws g wg r d RightEnd >>=? \(SynthKind _ (KDelayed _ _ kf)) -> Just (stored sig g f2 kf)
nominalEnd _ _ _ _ _ (CoSizeArr _ _) (CSizeArr _ _ kp1 _ kb1 _) LeftEnd = Just (SynthKind kType (KSizeArr kp1 kb1))
nominalEnd _ _ _ _ _ (CoSizeArr _ _) (CSizeArr _ _ _ kp2 _ kb2) RightEnd = Just (SynthKind kType (KSizeArr kp2 kb2))
nominalEnd sig entries ws g wg (CoSizeArrDom r) (CSizeArrDom d) LeftEnd =
    repEnd sig entries ws g wg r d LeftEnd >>=? \(SynthKind _ (KSizeArr kp _)) -> Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) kp)
nominalEnd sig entries ws g wg (CoSizeArrDom r) (CSizeArrDom d) RightEnd =
    repEnd sig entries ws g wg r d RightEnd >>=? \(SynthKind _ (KSizeArr kp _)) -> Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) kp)
nominalEnd sig entries ws g wg (CoSizeArrCod c) (CSizeArrCod d) LeftEnd =
    nominalEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KSizeArr _ kb)) -> Just (SynthKind kType kb)
nominalEnd sig entries ws g wg (CoSizeArrCod c) (CSizeArrCod d) RightEnd =
    nominalEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KSizeArr _ kb)) -> Just (SynthKind kType kb)
nominalEnd _ _ _ _ _ _ _ _ = Nothing

-- | Recover a representational endpoint kind from its demanded premises.
repEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (co :: RCo) -> RCoHas sig g co t u -> End t u out -> Maybe (SynthKind sig g out)
repEnd sig entries ws g wg (RCoCon d cs) (RCCon _ _ ds _ _) LeftEnd = canonical sig entries g wg (TCon d) >>=? \kf -> repSpine sig entries ws g wg cs ds (TCon d) kf LeftEnd
repEnd sig entries ws g wg (RCoCon d cs) (RCCon _ _ ds _ _) RightEnd = canonical sig entries g wg (TCon d) >>=? \kf -> repSpine sig entries ws g wg cs ds (TCon d) kf RightEnd
repEnd sig entries _ g wg (RCoRefl t) (RCRefl _) end = canonical sig entries g wg t >>=? \k -> Just (choose end k k)
repEnd sig entries ws g wg (RCoSym c) (RCSym d) end = repEnd sig entries ws g wg c d (reverseEnd end)
repEnd sig entries ws g wg (RCoTrans a _) (RCTrans da _) LeftEnd = repEnd sig entries ws g wg a da LeftEnd
repEnd sig entries ws g wg (RCoTrans _ b) (RCTrans _ db) RightEnd = repEnd sig entries ws g wg b db RightEnd
repEnd sig entries ws g wg (RCoSub c) (RCSub d) end = nominalEnd sig entries ws g wg c d end
repEnd sig _ _ _ _ (RCoNew d ts) (RCNew ld ka) LeftEnd = case lookupVal sig ld of
    Is (MkNewDecl ks _) -> Just (SynthKind kType (kArgsToKind d ts ks Refl ld ka))
repEnd sig _ (Just ws) g _ (RCoNew d ts) (RCNew ld ka) RightEnd = lifted RightEnd <$> newtypeKinds sig g d ts ws ld ka
repEnd sig _ _ g _ c@(RCoApp _ _) d@(RCApp _ _ l _) LeftEnd = case rcoEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
repEnd _ _ _ _ _ (RCoArr _ _ _ _ _) (RCArr m _ kmp1 _ _ ra1 _ _ rb1 _) LeftEnd = Just (arrowRuntime m kmp1 ra1 rb1)
repEnd _ _ _ _ _ (RCoAll _ _ _ _) (RCAll m wk kb1 _ _) LeftEnd = Just (SynthKind kType (KAll m wk kb1))
repEnd sig entries ws g wg (RCoInst c t) (RCInst d kt) LeftEnd = case rcoEnds sig g c d of
    Is2 (TAll _ _ k body) _ -> instKind sig g k body t kt <$> repEnd sig entries ws g wg c d LeftEnd
repEnd sig _ _ g _ c@(RCoApp _ _) d@(RCApp _ _ _ r) RightEnd = case rcoEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
repEnd _ _ _ _ _ (RCoArr _ _ _ _ _) (RCArr m _ _ kmp2 _ _ ra2 _ _ rb2) RightEnd = Just (arrowRuntime m kmp2 ra2 rb2)
repEnd _ _ _ _ _ (RCoAll _ _ _ _) (RCAll m wk _ kb2 _) RightEnd = Just (SynthKind kType (KAll m wk kb2))
repEnd sig entries ws g wg (RCoInst c t) (RCInst d kt) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TAll _ _ k body) -> instKind sig g k body t kt <$> repEnd sig entries ws g wg c d RightEnd
repEnd _ _ _ _ _ (RCoExists _ _) (RCExists _ (KAll _ wk a) (KAll _ wj b)) end = Just (lifted end (EndKinds (KExists wk a) (KExists wj b)))
repEnd _ _ _ _ _ (RCoAllD _ _ _ _) (RCAllD _ _ km1 _ _ wk1 _ kb1 _ _) LeftEnd = Just (SynthKind kType (KAll km1 wk1 kb1))
repEnd sig _ _ g _ (RCoAllD _ _ kco rb) (RCAllD skt _ _ km2 dk wk1 wk2 _ kb2 db) RightEnd = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
        Is2 _ b2 -> Just (SynthKind kType (KAll km2 wk2 (adjustAllBodyKind sig g k1 k2 kco b2 skt wk1 dk kb2)))
repEnd sig _ _ g _ (RCoPi tm vl _ mp a c) (RCPi _ kmp ka kb _ d) LeftEnd = case rcoEnds sig (ERet a : g) c d of
    Is2 b _ -> Just (SynthKind kType (retainedKind sig g tm vl mp a b kmp ka kb))
repEnd sig _ _ g _ (RCoPiD tm vl _ cpi c c2) (RCPiD _ dcpi kmp1 _ dc ka _ kb _ d) LeftEnd = case coEnds sig g cpi dcpi of
    Is2 mp1 _ -> case coEnds sig g c dc of
        Is2 a _ -> case rcoEnds sig (ERet a : g) c2 d of
            Is2 b _ -> Just (SynthKind kType (retainedKind sig g tm vl mp1 a b kmp1 ka kb))
repEnd sig entries ws g wg (RCoPiDom c) (RCPiDom d) LeftEnd = case rcoEnds sig g c d of
    Is2 t1 _ -> funDomain t1 RetainedFun <$> repEnd sig entries ws g wg c d LeftEnd
repEnd sig entries ws g wg (RCoFunDom c) (RCFunDom view _ d) LeftEnd = case rcoEnds sig g c d of
    Is2 t1 _ -> funDomain t1 view <$> repEnd sig entries ws g wg c d LeftEnd
repEnd sig entries ws g wg (RCoDom c) (RCDom d) LeftEnd = case rcoEnds sig g c d of
    Is2 t1 _ -> funDomain t1 OrdinaryFun <$> repEnd sig entries ws g wg c d LeftEnd
repEnd _ _ _ _ _ (RCoSoloField _) (RCSoloField ka _ _) LeftEnd = Just (SynthKind kType ka)
repEnd sig entries ws g wg (RCoCod c) (RCCod d) LeftEnd = case rcoEnds sig g c d of
    Is2 (TArr _ _ _ _ h2 _ b) _ -> arrCodomain h2 b <$> repEnd sig entries ws g wg c d LeftEnd
repEnd sig entries ws g wg (RCoRCoArrL c) (RCCoArrLR d) LeftEnd = repEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KCoArrR kt _ _)) -> Just (SynthKind kType kt)
repEnd sig entries ws g wg (RCoRCoArrR c) (RCCoArrRR d) LeftEnd = repEnd sig entries ws g wg c d LeftEnd >>=? \(SynthKind _ (KCoArrR _ kt _)) -> Just (SynthKind kType kt)
repEnd sig _ _ g _ (RCoPi tm _ vr mp a c) (RCPi _ kmp ka _ kb d) RightEnd = case rcoEnds sig (ERet a : g) c d of
    Is2 _ b -> Just (SynthKind kType (retainedKind sig g tm vr mp a b kmp ka kb))
repEnd sig _ _ g _ (RCoPiD tm _ vr cpi c c2) (RCPiD _ dcpi _ kmp2 dc ka ka' _ kb d) RightEnd = case coEnds sig g cpi dcpi of
    Is2 _ mp2 -> case coEnds sig g c dc of
        Is2 a a' -> case rcoEnds sig (ERet a : g) c2 d of
            Is2 _ b -> Just (SynthKind kType (retainedKind sig g tm vr mp2 a' (instTm (shiftTy (Succ Zero) b) (ECast (EVar Zero) (CoSym (shiftCo Zero c)))) kmp2 ka' (castBodyKind sig g a a' c b dc ka kb)))
repEnd sig entries ws g wg (RCoPiDom c) (RCPiDom d) RightEnd = case rcoEnds sig g c d of
    Is2 _ t2 -> funDomain t2 RetainedFun <$> repEnd sig entries ws g wg c d RightEnd
repEnd sig entries ws g wg (RCoFunDom c) (RCFunDom _ view d) RightEnd = case rcoEnds sig g c d of
    Is2 _ t2 -> funDomain t2 view <$> repEnd sig entries ws g wg c d RightEnd
repEnd sig entries ws g wg (RCoDom c) (RCDom d) RightEnd = case rcoEnds sig g c d of
    Is2 _ t2 -> funDomain t2 OrdinaryFun <$> repEnd sig entries ws g wg c d RightEnd
repEnd _ _ _ _ _ (RCoSoloField _) (RCSoloField _ kb _) RightEnd = Just (SynthKind kType kb)
repEnd sig entries ws g wg (RCoCod c) (RCCod d) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TArr _ _ _ _ h2 _ b) -> arrCodomain h2 b <$> repEnd sig entries ws g wg c d RightEnd
repEnd sig entries ws g wg (RCoRCoArrL c) (RCCoArrLR d) RightEnd = repEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KCoArrR kt _ _)) -> Just (SynthKind kType kt)
repEnd sig entries ws g wg (RCoRCoArrR c) (RCCoArrRR d) RightEnd = repEnd sig entries ws g wg c d RightEnd >>=? \(SynthKind _ (KCoArrR _ kt _)) -> Just (SynthKind kType kt)
repEnd sig entries ws g wg (RCoInstK c t) (RCInstK d kt) LeftEnd = case rcoEnds sig g c d of
    Is2 (TAll _ _ k1@(KTy (KClassVal _) _) b) _ ->
        let whole = repEnd sig entries ws g wg c d LeftEnd
            target = (whole >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk) <|> canonicalWfKind sig entries g wg k1
         in instantiateForall sig entries g wg k1 b (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom c))))) (castIndexKind g t c kt d target) whole
repEnd sig entries ws g wg (RCoInstK c t) (RCInstK d kt) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TAll _ _ k b) -> instantiateForall sig entries g wg k b t (Just kt) (repEnd sig entries ws g wg c d RightEnd)
repEnd sig entries ws g wg (RCoInstArr c t) (RCInstArr shk d kt) LeftEnd = case rcoEnds sig g c d of
    Is2 (TAll _ _ k b) _ -> instantiateForall sig entries g wg k b (TCast t (KCoSym (KCoAllDom c))) (Just (KCast (symSameHigherKind shk) kt (KCSym (KCAllDom d)))) (repEnd sig entries ws g wg c d LeftEnd)
repEnd sig entries ws g wg (RCoInstArr c t) (RCInstArr _ d kt) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TAll _ _ k b) -> instantiateForall sig entries g wg k b t (Just kt) (repEnd sig entries ws g wg c d RightEnd)
repEnd sig entries ws g wg (RCoFunInst c e) (RCFunInst v1 v2 d de) LeftEnd = case rcoEnds sig g c d of
    Is2 f _ -> instantiateFun sig entries g wg f v1 (ECastR e (RCoSym (RCoFunDom c))) (repEnd sig entries ws g wg c d LeftEnd) (castArgument sig entries g wg de (RCSym (RCFunDom v1 v2 d)))
repEnd sig entries ws g wg (RCoFunInst c e) (RCFunInst _ v2 d de) RightEnd = case rcoEnds sig g c d of
    Is2 _ f -> instantiateFun sig entries g wg f v2 e (repEnd sig entries ws g wg c d RightEnd) (const (Just de))
repEnd sig entries ws g wg (RCoInstR c e) (RCInstR d de) LeftEnd = case rcoEnds sig g c d of
    Is2 f _ -> instantiateFun sig entries g wg f RetainedFun (ECastR e (RCoSym (RCoPiDom c))) (repEnd sig entries ws g wg c d LeftEnd) (castArgument sig entries g wg de (RCSym (RCPiDom d)))
repEnd sig entries ws g wg (RCoInstR c e) (RCInstR d de) RightEnd = case rcoEnds sig g c d of
    Is2 _ f -> instantiateFun sig entries g wg f RetainedFun e (repEnd sig entries ws g wg c d RightEnd) (const (Just de))
repEnd sig entries ws g wg (RCoCoInst c co) (RCCoInst d dc) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArr _ _ a z b) _ -> instantiateNomCo sig entries g wg a z b (CoTrans (CoCoArrL c) (CoTrans co (CoSym (CoCoArrR c)))) (CTrans (CCoArrL d) (CTrans dc (CSym (CCoArrR d)))) (repEnd sig entries ws g wg c d LeftEnd)
repEnd sig entries ws g wg (RCoCoInst c co) (RCCoInst d dc) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArr _ _ a z b) -> instantiateNomCo sig entries g wg a z b co dc (repEnd sig entries ws g wg c d RightEnd)
repEnd sig entries ws g wg (RCoRCoInst c co) (RCCoInstR d dc) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArrR a z b) _ -> instantiateRepCo sig entries g wg a z b (RCoTrans (RCoRCoArrL c) (RCoTrans co (RCoSym (RCoRCoArrR c)))) (RCTrans (RCCoArrLR d) (RCTrans dc (RCSym (RCCoArrRR d)))) (repEnd sig entries ws g wg c d LeftEnd)
repEnd sig entries ws g wg (RCoRCoInst c co) (RCCoInstR d dc) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArrR a z b) -> instantiateRepCo sig entries g wg a z b co dc (repEnd sig entries ws g wg c d RightEnd)
repEnd sig entries (Just ws) g wg c@(RCoField _ _ xs kos es operand) h@(RCField d le _ ld lc _ _ sa ok _ _) LeftEnd = case rcoEnds sig g operand d of
    Is2 l _ -> case rcoEnds sig g c h of
        Is2 want _ -> fromField sig g l l xs kos es want ws le le ld lc sa ok (repEnd sig entries (Just ws) g wg operand d LeftEnd)
repEnd sig entries (Just ws) g wg c@(RCoField j _ xs kos es operand) h@(RCField d le re ld lc sl1 sl2 sa ok _ _) RightEnd = case rcoEnds sig g operand d of
    Is2 l r -> case rcoEnds sig g c h of
        Is2 _ want ->
            rightField
                sig
                g
                l
                r
                xs
                kos
                es
                want
                ws
                le
                re
                ld
                lc
                sa
                ok
                (repEnd sig entries (Just ws) g wg operand d LeftEnd)
                (repEnd sig entries (Just ws) g wg operand d RightEnd)
                (\(Is slots) (Is as) (Is bs) -> repProjection slots j operand as bs xs kos es d le re ld lc sl1 sl2 ok)
repEnd _ _ _ _ _ (RCoSizeArr _ _) (RCSizeArr _ _ kp1 _ kb1 _) LeftEnd = Just (SynthKind kType (KSizeArr kp1 kb1))
repEnd _ _ _ _ _ (RCoSizeArr _ _) (RCSizeArr _ _ _ kp2 _ kb2) RightEnd = Just (SynthKind kType (KSizeArr kp2 kb2))
repEnd sig entries ws g wg (RCoSizeArrCod r) (RCSizeArrCod d) LeftEnd =
    repEnd sig entries ws g wg r d LeftEnd >>=? \(SynthKind _ (KSizeArr _ kb)) -> Just (SynthKind kType kb)
repEnd sig entries ws g wg (RCoSizeArrCod r) (RCSizeArrCod d) RightEnd =
    repEnd sig entries ws g wg r d RightEnd >>=? \(SynthKind _ (KSizeArr _ kb)) -> Just (SynthKind kType kb)
repEnd _ _ _ _ _ (RCoUTuple rs _) (RCUTuple _ k1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple rs))) (KUTuple k1))
repEnd _ _ _ _ _ (RCoUTuple rs _) (RCUTuple _ _ k2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple rs))) (KUTuple k2))
repEnd sig entries ws g wg (RCoUTupleElem _ r) (RCUTupleElem d l _) LeftEnd = case rcoEnds sig g r d of
    Is2 (TUnboxedTuple rs1 ts1) _ ->
        repEnd sig entries ws g wg r d LeftEnd >>=? \(SynthKind _ (KUTuple kuts)) -> Just (kUTupleElemAt sig g rs1 ts1 l kuts)
repEnd sig entries ws g wg (RCoUTupleElem _ r) (RCUTupleElem d _ l) RightEnd = case rcoEnds sig g r d of
    Is2 _ (TUnboxedTuple rs2 ts2) ->
        repEnd sig entries ws g wg r d RightEnd >>=? \(SynthKind _ (KUTuple kuts)) -> Just (kUTupleElemAt sig g rs2 ts2 l kuts)
repEnd _ _ _ _ _ (RCoUSum rs _) (RCUSum _ k1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum rs))) (KUSum k1))
repEnd _ _ _ _ _ (RCoUSum rs _) (RCUSum _ _ k2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum rs))) (KUSum k2))
repEnd sig entries ws g wg (RCoUSumElem _ r) (RCUSumElem d l _) LeftEnd = case rcoEnds sig g r d of
    Is2 (TUnboxedSum rs1 ts1) _ ->
        repEnd sig entries ws g wg r d LeftEnd >>=? \(SynthKind _ (KUSum kuts)) -> Just (kUTupleElemAt sig g rs1 ts1 l kuts)
repEnd sig entries ws g wg (RCoUSumElem _ r) (RCUSumElem d _ l) RightEnd = case rcoEnds sig g r d of
    Is2 _ (TUnboxedSum rs2 ts2) ->
        repEnd sig entries ws g wg r d RightEnd >>=? \(SynthKind _ (KUSum kuts)) -> Just (kUTupleElemAt sig g rs2 ts2 l kuts)
repEnd _ _ _ _ _ _ _ _ = Nothing
