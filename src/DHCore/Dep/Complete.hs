{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Completeness of the two-polarity parallel rewrite relations ('ParNom' and
'ParRep') for nominal and representational coercions (Eisenberg's thesis,
section 5.10.3, Lemma C.62), and head-consistency corollaries (section
5.10.4, Lemma C.72). See Note [Two-polarity parallel reduction] in
"DHCore.Dep.Par" and Note [Erased terms] in "DHCore.Dep.Erase".
-}
module DHCore.Dep.Complete (
    completeN (..),
    completeNDevoid (..),
    completeR (..),
    completeRDevoid (..),
    completeKCo (..),
    completeKCoDevoid (..),
    completeCoKind (..),
    completeCoKindDevoid (..),
    ClosedFunSpine (..),
    closedFunSpine (..),
    OpenFunSpine (..),
    openFunSpine (..),
    tConSpineAccCast (..),
    JoinCon (..),
    openCon (..),
    openConWith (..),
    closedCon (..),
    closedConWith (..),
    absurdOpen (..),
    absurdOpenWith (..),
    absurdClosed (..),
    absurdClosedWith (..),
    proIndex (..),
    SameKindTag (..),
    kindFunFlagJoin (..),
    rOpenAllSameKind (..),
    rClosedAllSameKind (..),
    rOpenDataEq (..),
    rClosedDataEq (..),
    NonPrimHead (..),
    rOpenPrimNotHead (..),
    rClosedPrimNotHead (..),
    rOpenDataNotPrim (..),
    rClosedDataNotPrim (..),
    rOpenDataNotVarApp (..),
    rOpenPrimEq (..),
    rClosedPrimEq (..),
    rOpenDataNotArr (..),
    rClosedDataNotArr (..),
    rOpenDataNotAll (..),
    rClosedDataNotAll (..),
    rOpenDataNotExists (..),
    rClosedDataNotExists (..),
    rOpenDataNotPi (..),
    rClosedDataNotPi (..),
    rOpenCoArrRoles (..),
    rClosedCoArrRoles (..),
    rOpenDataNotCoArr (..),
    rClosedDataNotCoArr (..),
    rOpenDataNotCoArrR (..),
    rClosedDataNotCoArrR (..),
    rOpenArrNotAll (..),
    rClosedArrNotAll (..),
    rOpenArrNotCoArr (..),
    rClosedArrNotCoArr (..),
    rOpenArrNotCoArrR (..),
    rClosedArrNotCoArrR (..),
    rOpenAllNotPi (..),
    rClosedAllNotPi (..),
    rOpenAllNotCoArr (..),
    rClosedAllNotCoArr (..),
    rOpenAllNotCoArrR (..),
    rClosedAllNotCoArrR (..),
    rOpenExistsNotAll (..),
    rClosedExistsNotAll (..),
    NonMatchHead (..),
    rOpenMatchNotHead (..),
    rClosedMatchNotHead (..),
    rOpenDataNotMatch (..),
    rClosedDataNotMatch (..),
    NonMultHead (..),
    rOpenMultNotHead (..),
    rClosedMultNotHead (..),
    rOpenDataNotMult (..),
    rClosedDataNotMult (..),
    rOpenExistsNotArr (..),
    rClosedExistsNotArr (..),
    rOpenExistsNotCoArr (..),
    rClosedExistsNotCoArr (..),
    rOpenExistsNotCoArrR (..),
    rClosedExistsNotCoArrR (..),
    rOpenExistsNotPi (..),
    rClosedExistsNotPi (..),
    rOpenPiNotCoArr (..),
    rClosedPiNotCoArr (..),
    rOpenPiNotCoArrR (..),
    rClosedPiNotCoArrR (..),
    arrModeDisjointNom (..),
    arrModeDisjointRep (..),
    allModeDisjointNom (..),
    allModeDisjointRep (..),
    piModeDisjointNom (..),
    piModeDisjointRep (..),
    sizeSortTagInj (..),
    RigidNodeHead (..),
    tagEq (..),
    rOpenRigidDisjoint (..),
    rClosedRigidDisjoint (..),
    rOpenDataNotRigid (..),
    rClosedDataNotRigid (..),
    rOpenDelayedSortEq (..),
    rClosedDelayedSortEq (..),
    rOpenSizeArrLtSortEq (..),
    rClosedSizeArrLtSortEq (..),
    rOpenSizeArrLeSortEq (..),
    rClosedSizeArrLeSortEq (..),
    rOpenSizeArrLtNotLe (..),
    rClosedSizeArrLtNotLe (..),
    rOpenSizeArrLtNotSub (..),
    rClosedSizeArrLtNotSub (..),
    rOpenSizeArrLeNotSub (..),
    rClosedSizeArrLeNotSub (..),
    rOpenUTupleSameLen (..),
    rClosedUTupleSameLen (..),
    rOpenUSumSameLen (..),
    rClosedUSumSameLen (..),
) where

import DHCore.Dep.AlmostDevoid (
    DevoidCo (..),
    DevoidCos (..),
    DevoidKCo (..),
    DevoidRArg (..),
    DevoidRArgs (..),
    DevoidRCo (..),
    DevoidRCos (..),
    devoidKUnion,
    devoidUnion,
 )
import DHCore.Dep.AppendixC.ContextLemmas (relIdem)
import DHCore.Dep.AppendixC.Determinacy (kindUnique, tyUnique)
import DHCore.Dep.AppendixC.Regularity (
    CoEndKinds (..),
    KCoEndWfs (..),
    WfIdxFamilyDeclAt (..),
    algConsVal,
    coRegularity,
    kArgsFromSameLen,
    kcoRegularity,
    kindRegularity,
    paramsAnyKindExact,
    rcoRegularity,
    typeRegularity,
    unitBodyImage,
    unitBodyKind,
    wfFamilyRulesAt,
    wfIdxFamilyDeclAt,
 )
import DHCore.Dep.Complete.KindHelpers (
    FunBodyJoin (..),
    appArgKindFromFunJoin,
    appExprResultJoin,
    applyArgsTypeJoin,
    completeRigidAppL,
    declArgKindJoinNom,
    declKindJoinNom,
    eraseLowerTy,
    eraseMkRetFun,
    fieldsOfVal,
    funCodHead (..),
    hasKindArrKType,
    hasKindMkRetFunKType,
    joinFunNom,
    joinNomKTySort,
    joinNomKTyVal,
    joinNomKVal,
    kfieldsLookupKindJoin,
    sameVisClass,
    substParamsRevComp,
    tConSpineKindShape,
    unJoinNomKTySort,
    unJoinNomKTyVal,
    unJoinNomKTyValHead,
    wfFamRhsKType,
    wfIdxFamRhsKind,
 )
import DHCore.Dep.Context (
    AllAlmostDevoid,
    AllAlmostDevoidK,
    AllAlmostDevoidR,
    AllParts (..),
    CoArrFullParts (..),
    DelayedFullParts (..),
    Insert (..),
    Is (..),
    Is2 (..),
    NoCoer (..),
    ProParts (..),
    RCoArrParts (..),
    RolesDeclAt (..),
    RolesNewAt (..),
    SizeArrParts (..),
    algKinds,
    allBody,
    allParts,
    applyTyArgsAppend,
    coArrFullParts,
    coEnds,
    coEndsArgs,
    coerMask (..),
    delayedFullParts,
    devoidLookup,
    devoidLookupR,
    isConSpineVal,
    kcoEnds,
    kindOfD,
    lookupVal,
    noCoerDevoid,
    noCoerDevoidK,
    noCoerDevoidR,
    proArgs,
    rcoArgsEnds,
    rcoArrParts,
    rcoEnds,
    rolesAlgAt,
    rolesNewAt,
    sizeArrParts,
    slotVal,
    tConSpineConApp,
    tConSpineSound,
    typeOfD,
    wfAlgAt,
    wfConAt,
 )
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Ends (pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Erase
import DHCore.Dep.EraseCoerFree (CoerAt (..), coerUnusedKind, coerUnusedTy, coerUnusedWfKind)
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), patternArgs (..))
import DHCore.Dep.Family.Select (forgetIndex)
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Meta (kindedCanon, reflectKind, unreflectTyping)
import DHCore.Dep.Par
import DHCore.Dep.Preserve (
    EnvOkM (..),
    SlotPrefix (..),
    SplitAppKind (..),
    kargsToEnvOk,
    paramsKind,
    paramsSizeOrdLeftKind,
    paramsSizeSortKind,
    paramsWfKind,
    pushSlotsOkR,
    splitAppKind,
    wfKindsAt,
 )
import DHCore.Dep.Preserve.PackageAgreement
import DHCore.Dep.Preserve.PrivateAgreement (revealedAdjustedField, revealedField)
import DHCore.Dep.Prim (PrimTy (..), litLTIrrefl)
import DHCore.Dep.Regularity (lowerFreshTerm, schemaResult)
import DHCore.Dep.Rel (relWk, relWkCo, relWkKArgs, relWkKCo, relWkKind, relWkRCo, relWkRuntime, relWkSizeOrd, relWkWfKind)
import DHCore.Dep.Retained (FunView (..), RetFunView (..), SameRetVis (..), lowerFresh, mkRetFun (..), retFunView (..))
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), ListLE (..), RoleLe (..), RolesLe, inferLeastRoles, roleTableLeLookup, rolesOfLookup)
import DHCore.Dep.Sig (
    AlgEq (..),
    Decl (..),
    Eqn (..),
    Role (..),
    RoleTable,
    Slot (..),
    familyRulesAt (..),
    fieldsOfUnique,
    instSlotAt (..),
    lookupAlgUnique,
    lookupUnique,
    revRoles (..),
    rolesOf (..),
    slotOrder (..),
 )
import DHCore.Dep.Step (PackedWitness (..))
import DHCore.Dep.StepLemmas (pushEsOrdRSlotOrder, pushKosOrdRSlotOrder, pushXsOrdRSlotOrder)
import DHCore.Dep.Subst (
    HitM (..),
    SubstAtM (..),
    adjustCoLamBodyTy,
    adjustLamBodyTyFresh,
    adjustLamRBodyTy,
    adjustTLamBodyTy,
    kindSubst,
 )
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped
import DHCore.Dep.Weaken (runtimeWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Extract 'JoinNom' from 'JoinRole' at 'RNom'.
unJRNom :: JoinRole sig rt RNom a b -> JoinNom sig a b
unJRNom (JRNom j) = j

-- | Extract 'JoinRep' from 'JoinRole' at 'RRep'.
unJRRep :: JoinRole sig rt RRep a b -> JoinRep sig rt a b
unJRRep (JRRep j) = j

-- | Extract a retained payload from a 'Just' equality.
justVal :: forall t. foreach (m :: Maybe Ty) -> m :~: Just t -> Is t
justVal Nothing eq = case eq of {}
justVal (Just x) Refl = Is x

-- | Role checking of one constructor from 'RoleCons'.
roleConAt :: RoleCons rt rs cs -> Lookup cs j (MkCon slots) -> RoleSlots rt rs slots
roleConAt RCNil l = case l of {}
roleConAt (RCCons rslots _) LHere = rslots
roleConAt (RCCons _ rest) (LThere l) = roleConAt rest l

-- | Every slot role demand in 'SlotAt' is retained as a value.
slotAtRole :: SlotAt slots k f r -> Is r
slotAtRole SAExKHere = Is RNom
slotAtRole (SAExArrHere _) = Is RNom
slotAtRole (SAExTThere sa) = slotAtRole sa
slotAtRole (SAExKThere sa) = slotAtRole sa
slotAtRole (SAExArrThere _ sa) = slotAtRole sa
slotAtRole SAEqL = Is RNom
slotAtRole SAEqLRep = Is RRep
slotAtRole SAEqR = Is RNom
slotAtRole SAEqRRep = Is RRep
slotAtRole (SAEqThere sa) = slotAtRole sa
slotAtRole (SAEqThereRep sa) = slotAtRole sa
slotAtRole SAFieldHere = Is RRep
slotAtRole (SAFieldThere sa) = slotAtRole sa
slotAtRole (SAPrimThere sa) = slotAtRole sa
slotAtRole SASizeOrdL = Is RNom
slotAtRole SASizeOrdR = Is RNom
slotAtRole (SASizeOrdThere sa) = slotAtRole sa

-- | Every slot role demand in 'SlotAt' is at least representational.
slotAtGeRep :: SlotAt slots k f r -> RoleGe r RRep
slotAtGeRep SAExKHere = RGNom
slotAtGeRep (SAExArrHere _) = RGNom
slotAtGeRep (SAExTThere sa) = slotAtGeRep sa
slotAtGeRep (SAExKThere sa) = slotAtGeRep sa
slotAtGeRep (SAExArrThere _ sa) = slotAtGeRep sa
slotAtGeRep SAEqL = RGNom
slotAtGeRep SAEqLRep = RGRep
slotAtGeRep SAEqR = RGNom
slotAtGeRep SAEqRRep = RGRep
slotAtGeRep (SAEqThere sa) = slotAtGeRep sa
slotAtGeRep (SAEqThereRep sa) = slotAtGeRep sa
slotAtGeRep SAFieldHere = RGRep
slotAtGeRep (SAFieldThere sa) = slotAtGeRep sa
slotAtGeRep (SAPrimThere sa) = slotAtGeRep sa
slotAtGeRep SASizeOrdL = RGNom
slotAtGeRep SASizeOrdR = RGNom
slotAtGeRep (SASizeOrdThere sa) = slotAtGeRep sa

-- | 'KArgs' and 'RoleKinds' witness matching arity for 'sameLenU'.
kargsRoleKindsSameLen ::
    KArgs sig g ts ks env ->
    RoleKinds rt rs ks rsRev ->
    sameLenU rs (eraseTys ts) :~: True
kargsRoleKindsSameLen KArgsNil RKNil = Refl
kargsRoleKindsSameLen (KArgsCons _ rest) (RKCons _ rrest) = kargsRoleKindsSameLen rest rrest

-- | 'sameLenKinds' and 'RoleKinds' witness matching arity for 'sameLenU'.
sameLenKindsToU ::
    foreach (ks :: List Kind) (ts :: List Ty) ->
    RoleKinds rt rs ks rsRev ->
    sameLenKinds ks ts :~: True ->
    sameLenU rs (eraseTys ts) :~: True
sameLenKindsToU [] [] RKNil Refl = Refl
sameLenKindsToU (_ : ks) (_ : ts) (RKCons _ rrest) eq = sameLenKindsToU ks ts rrest eq
sameLenKindsToU [] (_ : _) RKNil eq = case eq of {}
sameLenKindsToU (_ : _) [] (RKCons _ _) eq = case eq of {}

-- | Position @p@ of two saturated role-checked erased environments joins at demand @req@.
joinRoleNthU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (p :: Nat) (req :: Role) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    Lookup rs p r ->
    RoleGe r req ->
    JoinRole sig rt req (nthU bs1 p) (nthU bs2 p)
joinRoleNthU _ _ [] [] [] _ _ Refl JRANil l _ = case l of {}
joinRoleNthU _ _ (_ : _) [] [] _ _ sl JRANil _ _ = case sl of {}
joinRoleNthU sig rt (r0 : _) (u1 : _) (u2 : _) Zero req _ (JRACons jr _) LHere ge =
    joinRoleGe sig rt r0 req u1 u2 ge jr
joinRoleNthU sig rt (_ : rs) (_ : bs1) (_ : bs2) (Succ p) req sl (JRACons _ ja) (LThere l) ge =
    joinRoleNthU sig rt rs bs1 bs2 p req sl ja l ge
joinRoleNthU _ _ (_ : _) [] (_ : _) _ _ _ ja _ _ = case ja of {}
joinRoleNthU _ _ (_ : _) (_ : _) [] _ _ _ ja _ _ = case ja of {}
joinRoleNthU _ _ [] (_ : _) _ _ _ _ ja _ _ = case ja of {}
joinRoleNthU _ _ [] _ (_ : _) _ _ _ ja _ _ = case ja of {}

-- | Role-sound 'substParamsU' on an erased kind over saturated role-joinable environments.
joinRoleSubstParamsKindU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (k :: Kind) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleKind rt rs k ->
    JoinNom sig (substParamsU bs1 (eraseKind k)) (substParamsU bs2 (eraseKind k))
joinRoleSubstParamsKindU sig rt rs bs1 bs2 (KTy KClassSort h) sl ja (RKTySort rh) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
        Zero
        [UNom (substParamsU bs1 (eraseTy h))]
        [UNom (substParamsU bs2 (eraseTy h))]
        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 h RNom sl ja rh))) ANil2)
joinRoleSubstParamsKindU sig rt rs bs1 bs2 (KTy (KClassVal h) a) sl ja (RKTyVal rh ra) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
        (Succ Zero)
        [UNom (substParamsU bs1 (eraseTy h)), UNom (substParamsU bs1 (eraseTy a))]
        [UNom (substParamsU bs2 (eraseTy h)), UNom (substParamsU bs2 (eraseTy a))]
        ( ACons2
            (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 h RNom sl ja rh)))
            (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra))) ANil2)
        )
joinRoleSubstParamsKindU sig rt rs bs1 bs2 (KFun m k1 k2) sl ja (RKFun rm rk1 rk2) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                (Succ (Succ Zero))
                [UNom (substParamsU bs1 (eraseTy m)), substParamsU bs1 (eraseKind k1), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseKind k2))]
                [UNom (substParamsU bs2 (eraseTy m)), substParamsU bs2 (eraseKind k1), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseKind k2))]
                ( ACons2
                    (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 m RNom sl ja rm)))
                    ( ACons2
                        (joinRoleSubstParamsKindU sig rt rs bs1 bs2 k1 sl ja rk1)
                        ( ACons2
                            ( joinNomBind
                                ( joinRoleSubstParamsKindU
                                    sig
                                    rt
                                    (RNom : rs)
                                    (UVar Zero : shiftUs Zero bs1)
                                    (UVar Zero : shiftUs Zero bs2)
                                    k2
                                    sl
                                    ja'
                                    rk2
                                )
                            )
                            ANil2
                        )
                    )
                )
joinRoleSubstParamsKindU sig rt rs bs1 bs2 (KCoFun t1 t2 k) sl ja (RKCoFun r1 r2 rk) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                (Succ (Succ (Succ Zero)))
                [UNom (substParamsU bs1 (eraseTy t1)), UNom (substParamsU bs1 (eraseTy t2)), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseKind k))]
                [UNom (substParamsU bs2 (eraseTy t1)), UNom (substParamsU bs2 (eraseTy t2)), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseKind k))]
                ( ACons2
                    (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t1 RNom sl ja r1)))
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t2 RNom sl ja r2)))
                        ( ACons2
                            ( joinNomBind
                                ( joinRoleSubstParamsKindU
                                    sig
                                    rt
                                    (RNom : rs)
                                    (UVar Zero : shiftUs Zero bs1)
                                    (UVar Zero : shiftUs Zero bs2)
                                    k
                                    sl
                                    ja'
                                    rk
                                )
                            )
                            ANil2
                        )
                    )
                )

-- | Lift role-joinable substitutions under an existential binder.
joinRoleExists ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (flag :: ExistsFlag) (k :: Kind) (b :: Ty) (req :: Role) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleKind rt rs k ->
    RoleTy rt (RNom : rs) b req ->
    JoinRole
        sig
        rt
        req
        (substParamsU bs1 (eraseTy (TExists flag k b)))
        (substParamsU bs2 (eraseTy (TExists flag k b)))
joinRoleExists sig rt rs bs1 bs2 flag k b req sl ja rk rb = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
            jk = joinRoleSubstParamsKindU sig rt rs bs1 bs2 k sl ja rk
            jb = joinRoleSubstParamsU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b req sl ja' rb
         in case req of
                RPhant -> JRPhant
                RNom ->
                    JRNom
                        ( joinNomNode
                            (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                            (existsFlagTag flag)
                            [substParamsU bs1 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [substParamsU bs2 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            (ACons2 jk (ACons2 (joinNomBind (unJRNom jb)) ANil2))
                        )
                RRep ->
                    JRRep
                        ( joinRepNodeSucc
                            sig
                            rt
                            (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                            (existsFlagTag flag)
                            [substParamsU bs1 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [substParamsU bs2 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            ( ACons2
                                (joinNomToRep sig rt (substParamsU bs1 (eraseKind k)) (substParamsU bs2 (eraseKind k)) jk)
                                (ACons2 (joinRepBind (unJRRep jb)) ANil2)
                            )
                        )

-- | Domain sort head of an ordinary or retained function type.
funDomHead :: Ty -> Ty
funDomHead (TArr _ _ _ h1 _ _ _) = h1
funDomHead _ = (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))

-- | Reify a function node and the actual scoped type of its codomain.
type ErasedFun :: Ty -> TermMode -> Ty -> Ty -> Ty -> Type
data ErasedFun t tm mp dom body where
    ErasedFun ::
        Is v ->
        Is m ->
        Is mp ->
        Is (funDomHead t) ->
        Is (funCodHead t) ->
        Is a ->
        Is b ->
        eraseTy t :~: funNode tm v m (eraseTy mp) (eraseTy (funDomHead t)) (eraseTy (funCodHead t)) (eraseTy a) (eraseTy b) ->
        ErasedFun t tm mp a b

-- | Recover the erased components from an ordinary or retained type.
erasedFun :: foreach (t :: Ty) -> FunView t tm mp a b -> ErasedFun t tm mp a b
erasedFun (TArr _ m mp h1 h2 a b) OrdinaryFun = case eraseShiftTy Zero b of
    Refl -> ErasedFun (Is VisibleClass) (Is (eraseTy m)) (Is mp) (Is h1) (Is h2) (Is a) (Is (shiftTy Zero b)) Refl
erasedFun (TPi _ vis mp a b) RetainedFun =
    ErasedFun (Is (retClass vis)) (Is (UCon Zero (Succ Zero) [])) (Is mp) (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (Is a) (Is b) Refl

-- | A function join relates multiplicities and sort heads (nominally), domains, and scoped bodies.
type FunJoins :: Sig -> (U -> U -> Type) -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Type
data FunJoins sig rel mp1 mp2 h1a h1b h2a h2b a b c d where
    FunJoins ::
        Is b ->
        Is d ->
        JoinNom sig (eraseTy mp1) (eraseTy mp2) ->
        JoinNom sig (eraseTy h1a) (eraseTy h2a) ->
        JoinNom sig (eraseTy h1b) (eraseTy h2b) ->
        rel (eraseTy a) (eraseTy c) ->
        rel (eraseTy b) (eraseTy d) ->
        FunJoins sig rel mp1 mp2 h1a h1b h2a h2b a b c d

-- | Invert nominal equality of ordinary or retained functions.
funJoinsNom ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    FunView t1 tm1 mp1 a b ->
    FunView t2 tm2 mp2 c d ->
    JoinNom sig (eraseTy t1) (eraseTy t2) ->
    FunJoins sig (JoinNom sig) mp1 mp2 (funDomHead t1) (funCodHead t1) (funDomHead t2) (funCodHead t2) a b c d
funJoinsNom t1 t2 v1 v2 j = case erasedFun t1 v1 of
    ErasedFun (Is vis1) (Is m1) (Is mp1) (Is h1a) (Is h1b) (Is a) (Is b) Refl -> case erasedFun t2 v2 of
        ErasedFun (Is vis2) (Is m2) (Is mp2) (Is h2a) (Is h2b) (Is c) (Is d) Refl -> case nodeJoinNom
            (funFields vis1 m1 (eraseTy mp1) (eraseTy h1a) (eraseTy h1b) (eraseTy a) (eraseTy b))
            (funFields vis2 m2 (eraseTy mp2) (eraseTy h2a) (eraseTy h2b) (eraseTy c) (eraseTy d))
            j of
            NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jpi (ACons2 jh1 (ACons2 jh2 (ACons2 ja (ACons2 jb _))))))) ->
                FunJoins (Is b) (Is d) (nomJoinNom jpi) (nomJoinNom jh1) (nomJoinNom jh2) ja (bindJoinNom jb)

-- | Invert representational equality of ordinary or retained functions.
funJoinsRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (t1 :: Ty) (t2 :: Ty) ->
    FunView t1 tm1 mp1 a b ->
    FunView t2 tm2 mp2 c d ->
    JoinRep sig rt (eraseTy t1) (eraseTy t2) ->
    FunJoins sig (JoinRep sig rt) mp1 mp2 (funDomHead t1) (funCodHead t1) (funDomHead t2) (funCodHead t2) a b c d
funJoinsRep sig rt t1 t2 v1 v2 j = case erasedFun t1 v1 of
    ErasedFun (Is vis1) (Is m1) (Is mp1) (Is h1a) (Is h1b) (Is a) (Is b) Refl -> case erasedFun t2 v2 of
        ErasedFun (Is vis2) (Is m2) (Is mp2) (Is h2a) (Is h2b) (Is c) (Is d) Refl -> case nodeJoinRepSucc
            sig
            rt
            (funFields vis1 m1 (eraseTy mp1) (eraseTy h1a) (eraseTy h1b) (eraseTy a) (eraseTy b))
            (funFields vis2 m2 (eraseTy mp2) (eraseTy h2a) (eraseTy h2b) (eraseTy c) (eraseTy d))
            j of
            NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jpi (ACons2 jh1 (ACons2 jh2 (ACons2 ja (ACons2 jb _))))))) ->
                FunJoins (Is b) (Is d) (nomJoinFromRep jpi) (nomJoinFromRep jh1) (nomJoinFromRep jh2) ja (bindJoinRep jb)

-- | Representational function equality preserves mode and can change visibility. Matchability, multiplicity, and sort heads remain nominal.
joinFunRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (tm :: TermMode) (v1 :: VisibilityClass) (v2 :: VisibilityClass) (m1 :: U) (m2 :: U) (p1 :: U) (p2 :: U) (h1a :: U) (h1b :: U) (h2a :: U) (h2b :: U) (a1 :: U) (a2 :: U) (b1 :: U) (b2 :: U) ->
    JoinNom sig m1 m2 ->
    JoinNom sig p1 p2 ->
    JoinNom sig h1a h2a ->
    JoinNom sig h1b h2b ->
    JoinRep sig rt a1 a2 ->
    JoinRep sig rt b1 b2 ->
    JoinRep sig rt (funNode tm v1 m1 p1 h1a h1b a1 b1) (funNode tm v2 m2 p2 h2a h2b a2 b2)
joinFunRep sig rt tm v1 v2 m1 m2 p1 p2 h1a h1b h2a h2b a1 a2 b1 b2 jm jp jh1 jh2 ja jb =
    joinRepNodeSucc
        sig
        rt
        Zero
        (termModeTag tm)
        (funFields v1 m1 p1 h1a h1b a1 b1)
        (funFields v2 m2 p2 h2a h2b a2 b2)
        ( ACons2
            visibilityJoinRep
            ( ACons2
                (joinRepNom jm)
                ( ACons2
                    (joinRepNom jp)
                    ( ACons2
                        (joinRepNom jh1)
                        ( ACons2
                            (joinRepNom jh2)
                            (ACons2 ja (ACons2 (joinRepBind jb) ANil2))
                        )
                    )
                )
            )
        )

-- | Role-sound 'substParamsU' on an erased type over saturated role-joinable environments.
joinRoleSubstParamsU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (f :: Ty) (req :: Role) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleTy rt rs f req ->
    JoinRole sig rt req (substParamsU bs1 (eraseTy f)) (substParamsU bs2 (eraseTy f))
joinRoleSubstParamsU _ _ _ _ _ _ RPhant _ _ _ = JRPhant
joinRoleSubstParamsU sig rt rs bs1 bs2 f RNom sl ja rty = case rty of
    RTSort -> case f of
        TSort -> JRNom joinNomRefl
    RTTypeHead rr -> case f of
        TTypeHead s r ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ Zero)))
                    (Succ (sortTag s))
                    [UNom (substParamsU bs1 (eraseTy r))]
                    [UNom (substParamsU bs2 (eraseTy r))]
                    (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 r RNom sl ja rr))) ANil2)
                )
    RTLevity -> case f of
        TLevity -> JRNom joinNomRefl
    RTLevVal -> case f of
        TLevVal _ -> JRNom joinNomRefl
    RTRuntimeRep -> case f of
        TRuntimeRep -> JRNom joinNomRefl
    RTRepBoxed rl -> case f of
        TRepBoxed l ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ Zero)))
                    (Succ (Succ (Succ Zero)))
                    [UNom (substParamsU bs1 (eraseTy l))]
                    [UNom (substParamsU bs2 (eraseTy l))]
                    (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 l RNom sl ja rl))) ANil2)
                )
    RTRepScalar -> case f of
        TRepScalar _ -> JRNom joinNomRefl
    RTRepTuple rrs -> case f of
        TRepTuple rs' ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ Zero)))
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                    (substParamsUs bs1 (eraseNomTys rs'))
                    (substParamsUs bs2 (eraseNomTys rs'))
                    (joinRoleSubstParamsNomWrappedTysU sig rt rs bs1 bs2 rs' sl ja rrs)
                )
    RTRepSum rrs -> case f of
        TRepSum rs' ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ Zero)))
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    (substParamsUs bs1 (eraseNomTys rs'))
                    (substParamsUs bs2 (eraseNomTys rs'))
                    (joinRoleSubstParamsNomWrappedTysU sig rt rs bs1 bs2 rs' sl ja rrs)
                )
    RTStatePrim rs0 -> case f of
        TStatePrim s ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy s))]
                    [UNom (substParamsU bs2 (eraseTy s))]
                    (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 s RNom sl ja rs0))) ANil2)
                )
    RTUTuple rreps rts -> case f of
        TUnboxedTuple reps ts ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))
                    Zero
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (substParamsUs bs1 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (substParamsUs bs1 (eraseTys ts))
                    ]
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (substParamsUs bs2 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (substParamsUs bs2 (eraseTys ts))
                    ]
                    ( ACons2
                        ( joinNomNom
                            ( joinNomNode
                                (Succ (Succ (Succ Zero)))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                                (substParamsUs bs1 (eraseTys reps))
                                (substParamsUs bs2 (eraseTys reps))
                                (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 reps sl ja rreps)
                            )
                        )
                        ( ACons2
                            ( joinNomNode
                                (Succ (Succ (Succ Zero)))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                (substParamsUs bs1 (eraseTys ts))
                                (substParamsUs bs2 (eraseTys ts))
                                (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 ts sl ja rts)
                            )
                            ANil2
                        )
                    )
                )
    RTUSum rreps rts -> case f of
        TUnboxedSum reps ts ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))
                    Zero
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (substParamsUs bs1 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (substParamsUs bs1 (eraseTys ts))
                    ]
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (substParamsUs bs2 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (substParamsUs bs2 (eraseTys ts))
                    ]
                    ( ACons2
                        ( joinNomNom
                            ( joinNomNode
                                (Succ (Succ (Succ Zero)))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                                (substParamsUs bs1 (eraseTys reps))
                                (substParamsUs bs2 (eraseTys reps))
                                (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 reps sl ja rreps)
                            )
                        )
                        ( ACons2
                            ( joinNomNode
                                (Succ (Succ (Succ Zero)))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                                (substParamsUs bs1 (eraseTys ts))
                                (substParamsUs bs2 (eraseTys ts))
                                (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 ts sl ja rts)
                            )
                            ANil2
                        )
                    )
                )
    RTPrim -> case f of
        TPrim _ -> JRNom joinNomRefl
    RTVar l ge -> case f of
        TVar p -> joinRoleNthU sig rt rs bs1 bs2 p RNom sl ja l ge
    RTMatchability -> JRNom joinNomRefl
    RTMultiplicity -> JRNom joinNomRefl
    RTMultOne -> JRNom joinNomRefl
    RTMultMany -> JRNom joinNomRefl
    RTMultMul rp rq -> case f of
        TMultMul p q ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy p)), UNom (substParamsU bs1 (eraseTy q))]
                    [UNom (substParamsU bs2 (eraseTy p)), UNom (substParamsU bs2 (eraseTy q))]
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 p RNom sl ja rp)))
                        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 q RNom sl ja rq))) ANil2)
                    )
                )
    RTSize -> JRNom joinNomRefl
    RTExtSize -> JRNom joinNomRefl
    RTSize0 -> JRNom joinNomRefl
    RTSolo ra -> case f of
        TSolo a ->
            JRNom
                ( joinNomNode
                    ((Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))
                    Zero
                    [substParamsU bs1 (eraseTy a)]
                    [substParamsU bs2 (eraseTy a)]
                    (ACons2 (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra)) ANil2)
                )
    RTSizeUp ri -> case f of
        TSizeUp i ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy i))]
                    [UNom (substParamsU bs2 (eraseTy i))]
                    (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri))) ANil2)
                )
    RTSizeMax ri rj -> case f of
        TSizeMax i j ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy j))]
                    [UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy j))]
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 j RNom sl ja rj))) ANil2)
                    )
                )
    RTSizeFin ri -> case f of
        TSizeFin i ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy i))]
                    [UNom (substParamsU bs2 (eraseTy i))]
                    (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri))) ANil2)
                )
    RTSizeInfty -> JRNom joinNomRefl
    RTSizeLt ri rj -> case f of
        TSizeLt s i j ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))
                    (sizeSortTag s)
                    [UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy j))]
                    [UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy j))]
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 j RNom sl ja rj))) ANil2)
                    )
                )
    RTSizeLe ri rj -> case f of
        TSizeLe s i j ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))
                    (sizeSortTag s)
                    [UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy j))]
                    [UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy j))]
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 j RNom sl ja rj))) ANil2)
                    )
                )
    RTSizeSub ra rb -> case f of
        TSizeSub a b ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy a)), UNom (substParamsU bs1 (eraseTy b))]
                    [UNom (substParamsU bs2 (eraseTy a)), UNom (substParamsU bs2 (eraseTy b))]
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra)))
                        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 b RNom sl ja rb))) ANil2)
                    )
                )
    RTDelayed rmf ri rf -> case f of
        TDelayed s mf i fn ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))
                    (sizeSortTag s)
                    [UNom (substParamsU bs1 (eraseTy mf)), UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy fn))]
                    [UNom (substParamsU bs2 (eraseTy mf)), UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy fn))]
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 mf RNom sl ja rmf)))
                        ( ACons2
                            (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                            (ACons2 (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 fn RNom sl ja rf))) ANil2)
                        )
                    )
                )
    RTSizeArr rp rb -> case f of
        TSizeArr p b ->
            JRNom
                ( joinNomNode
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy p)), substParamsU bs1 (eraseTy b)]
                    [UNom (substParamsU bs2 (eraseTy p)), substParamsU bs2 (eraseTy b)]
                    ( ACons2
                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 p RNom sl ja rp)))
                        (ACons2 (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 b RNom sl ja rb)) ANil2)
                    )
                )
    RTArr rm rpi rh1 rh2 ra rb -> case f of
        TArr tm m mp h1 h2 a b -> case paramsWeakenU bs1 (eraseTy b) of
            Refl -> case paramsWeakenU bs2 (eraseTy b) of
                Refl ->
                    let a1 = substParamsU bs1 (eraseTy a)
                        a2 = substParamsU bs2 (eraseTy a)
                        b1 = substParamsU bs1 (eraseTy b)
                        b2 = substParamsU bs2 (eraseTy b)
                     in JRNom
                            ( joinFunNom
                                tm
                                VisibleClass
                                (substParamsU bs1 (eraseTy m))
                                (substParamsU bs2 (eraseTy m))
                                (substParamsU bs1 (eraseTy mp))
                                (substParamsU bs2 (eraseTy mp))
                                (substParamsU bs1 (eraseTy h1))
                                (substParamsU bs1 (eraseTy h2))
                                (substParamsU bs2 (eraseTy h1))
                                (substParamsU bs2 (eraseTy h2))
                                a1
                                a2
                                (shiftU Zero b1)
                                (shiftU Zero b2)
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 m RNom sl ja rm))
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 mp RNom sl ja rpi))
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 h1 RNom sl ja rh1))
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 h2 RNom sl ja rh2))
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra))
                                (joinNomShift Zero b1 b2 (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 b RNom sl ja rb)))
                            )
    RTAll rm rk rb -> case f of
        TAll tm m k b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                    jm = joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 m RNom sl ja rm))
                    jk = joinRoleSubstParamsKindU sig rt rs bs1 bs2 k sl ja rk
                    jb = unJRNom (joinRoleSubstParamsU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b RNom sl ja' rb)
                 in JRNom
                        ( joinNomNode
                            (Succ (Succ Zero))
                            (termModeTag tm)
                            [UNom (substParamsU bs1 (eraseTy m)), substParamsU bs1 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [UNom (substParamsU bs2 (eraseTy m)), substParamsU bs2 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            (ACons2 jm (ACons2 jk (ACons2 (joinNomBind jb) ANil2)))
                        )
    RTExists rk rb -> case f of
        TExists flag k b -> joinRoleExists sig rt rs bs1 bs2 flag k b RNom sl ja rk rb
    RTPi rpi ra rb -> case f of
        TPi tm vis mp a b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let as = UVar Zero : shiftUs Zero bs1
                    bs = UVar Zero : shiftUs Zero bs2
                    ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                    a1 = substParamsU bs1 (eraseTy a)
                    a2 = substParamsU bs2 (eraseTy a)
                    ja0 = unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra)
                 in JRNom
                        ( joinFunNom
                            tm
                            (retClass vis)
                            (UCon Zero (Succ Zero) [])
                            (UCon Zero (Succ Zero) [])
                            (substParamsU bs1 (eraseTy mp))
                            (substParamsU bs2 (eraseTy mp))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            a1
                            a2
                            (substParamsU as (eraseTy b))
                            (substParamsU bs (eraseTy b))
                            joinNomRefl
                            (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 mp RNom sl ja rpi))
                            joinNomRefl
                            joinNomRefl
                            ja0
                            (unJRNom (joinRoleSubstParamsU sig rt (RNom : rs) as bs b RNom sl ja' rb))
                        )
    RTCoArr rk1 rk2 r1 r2 rb -> case f of
        TCoArr k1 k2 t1 t2 b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                 in JRNom
                        ( joinNomNode
                            (Succ (Succ (Succ (Succ Zero))))
                            Zero
                            [UNom (substParamsU bs1 (eraseKind k1)), UNom (substParamsU bs1 (eraseKind k2)), UNom (substParamsU bs1 (eraseTy t1)), UNom (substParamsU bs1 (eraseTy t2)), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [UNom (substParamsU bs2 (eraseKind k1)), UNom (substParamsU bs2 (eraseKind k2)), UNom (substParamsU bs2 (eraseTy t1)), UNom (substParamsU bs2 (eraseTy t2)), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            ( ACons2
                                (joinNomNom (joinRoleSubstParamsKindU sig rt rs bs1 bs2 k1 sl ja rk1))
                                ( ACons2
                                    (joinNomNom (joinRoleSubstParamsKindU sig rt rs bs1 bs2 k2 sl ja rk2))
                                    ( ACons2
                                        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t1 RNom sl ja r1)))
                                        ( ACons2
                                            (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t2 RNom sl ja r2)))
                                            ( ACons2
                                                ( joinNomBind
                                                    ( unJRNom
                                                        ( joinRoleSubstParamsU
                                                            sig
                                                            rt
                                                            (RNom : rs)
                                                            (UVar Zero : shiftUs Zero bs1)
                                                            (UVar Zero : shiftUs Zero bs2)
                                                            b
                                                            RNom
                                                            sl
                                                            ja'
                                                            rb
                                                        )
                                                    )
                                                )
                                                ANil2
                                            )
                                        )
                                    )
                                )
                            )
                        )
    RTCoArrR r1 r2 rb -> case f of
        TCoArrR t1 t2 b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                 in JRNom
                        ( joinNomNode
                            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                            Zero
                            [substParamsU bs1 (eraseTy t1), substParamsU bs1 (eraseTy t2), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [substParamsU bs2 (eraseTy t1), substParamsU bs2 (eraseTy t2), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            ( ACons2
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t1 RNom sl ja r1))
                                ( ACons2
                                    (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t2 RNom sl ja r2))
                                    ( ACons2
                                        ( joinNomBind
                                            ( unJRNom
                                                ( joinRoleSubstParamsU
                                                    sig
                                                    rt
                                                    (RNom : rs)
                                                    (UVar Zero : shiftUs Zero bs1)
                                                    (UVar Zero : shiftUs Zero bs2)
                                                    b
                                                    RNom
                                                    sl
                                                    ja'
                                                    rb
                                                )
                                            )
                                        )
                                        ANil2
                                    )
                                )
                            )
                        )
    RTCon -> case f of
        TCon _ -> JRNom joinNomRefl
    RTApp rf ra -> case f of
        TApp g a ->
            JRNom
                ( joinNomTyApp
                    (substParamsU bs1 (eraseTy g))
                    (substParamsU bs2 (eraseTy g))
                    (substParamsU bs1 (eraseTy a))
                    (substParamsU bs2 (eraseTy a))
                    (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 g RNom sl ja rf))
                    (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra))
                )
    RTCApp rf -> case f of
        TCApp g _ ->
            JRNom
                ( joinNomTyApp
                    (substParamsU bs1 (eraseTy g))
                    (substParamsU bs2 (eraseTy g))
                    (nthU [] Zero)
                    (nthU [] Zero)
                    (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 g RNom sl ja rf))
                    joinNomRefl
                )
    RTDApp l rargs -> case conPartsRoleArgs l (Is f) rargs of
        Is2 d us -> case eraseTConApp d us of
            Refl -> case substParamsApplyTyU bs1 (UNode Zero d []) (eraseTys us) of
                Refl -> case substParamsApplyTyU bs2 (UNode Zero d []) (eraseTys us) of
                    Refl ->
                        JRNom
                            ( joinNomConApp
                                d
                                (substParamsUs bs1 (eraseTys us))
                                (substParamsUs bs2 (eraseTys us))
                                (joinRoleSubstParamsNomArgsU sig rt rs bs1 bs2 us sl ja rargs)
                            )
    RTCast rt0 -> case f of
        TCast u _ -> joinRoleSubstParamsU sig rt rs bs1 bs2 u RNom sl ja rt0
    RTFamily ra -> case f of
        TFam fam args -> JRNom (joinNomFamily fam (substParamsUs bs1 (eraseTys args)) (substParamsUs bs2 (eraseTys args)) (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 args sl ja ra))
    RTPro _ rfs -> case f of
        TPro d i _ fs ->
            JRNom
                ( joinNomCon
                    (Succ d)
                    i
                    (substParamsUs bs1 (eraseTys fs))
                    (substParamsUs bs2 (eraseTys fs))
                    (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 fs sl ja rfs)
                )
    RTHidden rp -> case f of
        THidden p -> JRNom (joinNomProjection (UVar (Succ Zero)) (joinRoleSubstParamsEU sig rt rs bs1 bs2 p sl ja rp))
    RTTm re -> case f of
        TTm e -> JRNom (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
joinRoleSubstParamsU sig rt rs bs1 bs2 f RRep sl ja rty = case rty of
    RTSort -> case f of
        TSort -> JRRep joinRepRefl
    RTTypeHead rr -> case f of
        TTypeHead s r ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ Zero))
                    (Succ (sortTag s))
                    [UNom (substParamsU bs1 (eraseTy r))]
                    [UNom (substParamsU bs2 (eraseTy r))]
                    (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 r RNom sl ja rr))) ANil2)
                )
    RTLevity -> case f of
        TLevity -> JRRep joinRepRefl
    RTLevVal -> case f of
        TLevVal _ -> JRRep joinRepRefl
    RTRuntimeRep -> case f of
        TRuntimeRep -> JRRep joinRepRefl
    RTRepBoxed rl -> case f of
        TRepBoxed l ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ Zero))
                    (Succ (Succ (Succ Zero)))
                    [UNom (substParamsU bs1 (eraseTy l))]
                    [UNom (substParamsU bs2 (eraseTy l))]
                    (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 l RNom sl ja rl))) ANil2)
                )
    RTRepScalar -> case f of
        TRepScalar _ -> JRRep joinRepRefl
    RTRepTuple rrs -> case f of
        TRepTuple rs' ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ Zero))
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                    (substParamsUs bs1 (eraseNomTys rs'))
                    (substParamsUs bs2 (eraseNomTys rs'))
                    (joinRoleSubstParamsRepWrappedNomTysU sig rt rs bs1 bs2 rs' sl ja rrs)
                )
    RTRepSum rrs -> case f of
        TRepSum rs' ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ Zero))
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    (substParamsUs bs1 (eraseNomTys rs'))
                    (substParamsUs bs2 (eraseNomTys rs'))
                    (joinRoleSubstParamsRepWrappedNomTysU sig rt rs bs1 bs2 rs' sl ja rrs)
                )
    RTStatePrim rs0 -> case f of
        TStatePrim s ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy s))]
                    [UNom (substParamsU bs2 (eraseTy s))]
                    (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 s RNom sl ja rs0))) ANil2)
                )
    RTUTuple rreps rts -> case f of
        TUnboxedTuple reps ts ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))
                    Zero
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (substParamsUs bs1 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (substParamsUs bs1 (eraseTys ts))
                    ]
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (substParamsUs bs2 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (substParamsUs bs2 (eraseTys ts))
                    ]
                    ( ACons2
                        ( joinRepNom
                            ( joinNomNode
                                (Succ (Succ (Succ Zero)))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                                (substParamsUs bs1 (eraseTys reps))
                                (substParamsUs bs2 (eraseTys reps))
                                (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 reps sl ja rreps)
                            )
                        )
                        ( ACons2
                            ( joinRepNodeSucc
                                sig
                                rt
                                (Succ (Succ Zero))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                (substParamsUs bs1 (eraseTys ts))
                                (substParamsUs bs2 (eraseTys ts))
                                (joinRoleSubstParamsRepTysU sig rt rs bs1 bs2 ts sl ja rts)
                            )
                            ANil2
                        )
                    )
                )
    RTUSum rreps rts -> case f of
        TUnboxedSum reps ts ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))
                    Zero
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (substParamsUs bs1 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (substParamsUs bs1 (eraseTys ts))
                    ]
                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (substParamsUs bs2 (eraseTys reps)))
                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (substParamsUs bs2 (eraseTys ts))
                    ]
                    ( ACons2
                        ( joinRepNom
                            ( joinNomNode
                                (Succ (Succ (Succ Zero)))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                                (substParamsUs bs1 (eraseTys reps))
                                (substParamsUs bs2 (eraseTys reps))
                                (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 reps sl ja rreps)
                            )
                        )
                        ( ACons2
                            ( joinRepNodeSucc
                                sig
                                rt
                                (Succ (Succ Zero))
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                                (substParamsUs bs1 (eraseTys ts))
                                (substParamsUs bs2 (eraseTys ts))
                                (joinRoleSubstParamsRepTysU sig rt rs bs1 bs2 ts sl ja rts)
                            )
                            ANil2
                        )
                    )
                )
    RTPrim -> case f of
        TPrim _ -> JRRep joinRepRefl
    RTVar l ge -> case f of
        TVar p -> joinRoleNthU sig rt rs bs1 bs2 p RRep sl ja l ge
    RTMatchability -> JRRep joinRepRefl
    RTMultiplicity -> JRRep joinRepRefl
    RTMultOne -> JRRep joinRepRefl
    RTMultMany -> JRRep joinRepRefl
    RTMultMul rp rq -> case f of
        TMultMul p q ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy p)), UNom (substParamsU bs1 (eraseTy q))]
                    [UNom (substParamsU bs2 (eraseTy p)), UNom (substParamsU bs2 (eraseTy q))]
                    ( ACons2
                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 p RNom sl ja rp)))
                        (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 q RNom sl ja rq))) ANil2)
                    )
                )
    RTSize -> JRRep joinRepRefl
    RTExtSize -> JRRep joinRepRefl
    RTSize0 -> JRRep joinRepRefl
    RTSolo ra -> case f of
        TSolo a ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    ((Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))
                    Zero
                    [substParamsU bs1 (eraseTy a)]
                    [substParamsU bs2 (eraseTy a)]
                    (ACons2 (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 a RRep sl ja ra)) ANil2)
                )
    RTSizeUp ri -> case f of
        TSizeUp i ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy i))]
                    [UNom (substParamsU bs2 (eraseTy i))]
                    (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri))) ANil2)
                )
    RTSizeMax ri rj -> case f of
        TSizeMax i j ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy j))]
                    [UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy j))]
                    ( ACons2
                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                        (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 j RNom sl ja rj))) ANil2)
                    )
                )
    RTSizeFin ri -> case f of
        TSizeFin i ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy i))]
                    [UNom (substParamsU bs2 (eraseTy i))]
                    (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri))) ANil2)
                )
    RTSizeInfty -> JRRep joinRepRefl
    RTSizeLt ri rj -> case f of
        TSizeLt s i j ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))
                    (sizeSortTag s)
                    [UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy j))]
                    [UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy j))]
                    ( ACons2
                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                        (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 j RNom sl ja rj))) ANil2)
                    )
                )
    RTSizeLe ri rj -> case f of
        TSizeLe s i j ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))
                    (sizeSortTag s)
                    [UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy j))]
                    [UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy j))]
                    ( ACons2
                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                        (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 j RNom sl ja rj))) ANil2)
                    )
                )
    RTSizeSub ra rb -> case f of
        TSizeSub a b ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy a)), UNom (substParamsU bs1 (eraseTy b))]
                    [UNom (substParamsU bs2 (eraseTy a)), UNom (substParamsU bs2 (eraseTy b))]
                    ( ACons2
                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra)))
                        (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 b RNom sl ja rb))) ANil2)
                    )
                )
    RTDelayed rmf ri rf -> case f of
        TDelayed s mf i fn ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))
                    (sizeSortTag s)
                    [UNom (substParamsU bs1 (eraseTy mf)), UNom (substParamsU bs1 (eraseTy i)), UNom (substParamsU bs1 (eraseTy fn))]
                    [UNom (substParamsU bs2 (eraseTy mf)), UNom (substParamsU bs2 (eraseTy i)), UNom (substParamsU bs2 (eraseTy fn))]
                    ( ACons2
                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 mf RNom sl ja rmf)))
                        ( ACons2
                            (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 i RNom sl ja ri)))
                            (ACons2 (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 fn RNom sl ja rf))) ANil2)
                        )
                    )
                )
    RTSizeArr rp rb -> case f of
        TSizeArr p b ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))
                    Zero
                    [UNom (substParamsU bs1 (eraseTy p)), substParamsU bs1 (eraseTy b)]
                    [UNom (substParamsU bs2 (eraseTy p)), substParamsU bs2 (eraseTy b)]
                    ( ACons2
                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 p RNom sl ja rp)))
                        (ACons2 (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 b RRep sl ja rb)) ANil2)
                    )
                )
    RTArr rm rpi rh1 rh2 ra rb -> case f of
        TArr tm m mp h1 h2 a b -> case paramsWeakenU bs1 (eraseTy b) of
            Refl -> case paramsWeakenU bs2 (eraseTy b) of
                Refl ->
                    let a1 = substParamsU bs1 (eraseTy a)
                        a2 = substParamsU bs2 (eraseTy a)
                        b1 = substParamsU bs1 (eraseTy b)
                        b2 = substParamsU bs2 (eraseTy b)
                     in JRRep
                            ( joinFunRep
                                sig
                                rt
                                tm
                                VisibleClass
                                VisibleClass
                                (substParamsU bs1 (eraseTy m))
                                (substParamsU bs2 (eraseTy m))
                                (substParamsU bs1 (eraseTy mp))
                                (substParamsU bs2 (eraseTy mp))
                                (substParamsU bs1 (eraseTy h1))
                                (substParamsU bs1 (eraseTy h2))
                                (substParamsU bs2 (eraseTy h1))
                                (substParamsU bs2 (eraseTy h2))
                                a1
                                a2
                                (shiftU Zero b1)
                                (shiftU Zero b2)
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 m RNom sl ja rm))
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 mp RNom sl ja rpi))
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 h1 RNom sl ja rh1))
                                (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 h2 RNom sl ja rh2))
                                (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 a RRep sl ja ra))
                                (joinRepShift sig rt Zero b1 b2 (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 b RRep sl ja rb)))
                            )
    RTAll rm rk rb -> case f of
        TAll tm m k b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                    jm = joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 m RNom sl ja rm))
                    jk = joinRoleSubstParamsKindU sig rt rs bs1 bs2 k sl ja rk
                    jb = unJRRep (joinRoleSubstParamsU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b RRep sl ja' rb)
                 in JRRep
                        ( joinRepNodeSucc
                            sig
                            rt
                            (Succ Zero)
                            (termModeTag tm)
                            [UNom (substParamsU bs1 (eraseTy m)), substParamsU bs1 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [UNom (substParamsU bs2 (eraseTy m)), substParamsU bs2 (eraseKind k), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            (ACons2 jm (ACons2 (joinNomToRep sig rt (substParamsU bs1 (eraseKind k)) (substParamsU bs2 (eraseKind k)) jk) (ACons2 (joinRepBind jb) ANil2)))
                        )
    RTExists rk rb -> case f of
        TExists flag k b -> joinRoleExists sig rt rs bs1 bs2 flag k b RRep sl ja rk rb
    RTPi rpi ra rb -> case f of
        TPi tm vis mp a b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let as = UVar Zero : shiftUs Zero bs1
                    bs = UVar Zero : shiftUs Zero bs2
                    ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                    a1 = substParamsU bs1 (eraseTy a)
                    a2 = substParamsU bs2 (eraseTy a)
                    ja0 = unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra)
                 in JRRep
                        ( joinFunRep
                            sig
                            rt
                            tm
                            (retClass vis)
                            (retClass vis)
                            (UCon Zero (Succ Zero) [])
                            (UCon Zero (Succ Zero) [])
                            (substParamsU bs1 (eraseTy mp))
                            (substParamsU bs2 (eraseTy mp))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            a1
                            a2
                            (substParamsU as (eraseTy b))
                            (substParamsU bs (eraseTy b))
                            joinNomRefl
                            (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 mp RNom sl ja rpi))
                            joinNomRefl
                            joinNomRefl
                            (joinNomToRep sig rt a1 a2 ja0)
                            (unJRRep (joinRoleSubstParamsU sig rt (RNom : rs) as bs b RRep sl ja' rb))
                        )
    RTCoArr rk1 rk2 r1 r2 rb -> case f of
        TCoArr k1 k2 t1 t2 b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                 in JRRep
                        ( joinRepNodeSucc
                            sig
                            rt
                            (Succ (Succ (Succ Zero)))
                            Zero
                            [UNom (substParamsU bs1 (eraseKind k1)), UNom (substParamsU bs1 (eraseKind k2)), UNom (substParamsU bs1 (eraseTy t1)), UNom (substParamsU bs1 (eraseTy t2)), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [UNom (substParamsU bs2 (eraseKind k1)), UNom (substParamsU bs2 (eraseKind k2)), UNom (substParamsU bs2 (eraseTy t1)), UNom (substParamsU bs2 (eraseTy t2)), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            ( ACons2
                                (joinRepNom (joinRoleSubstParamsKindU sig rt rs bs1 bs2 k1 sl ja rk1))
                                ( ACons2
                                    (joinRepNom (joinRoleSubstParamsKindU sig rt rs bs1 bs2 k2 sl ja rk2))
                                    ( ACons2
                                        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t1 RNom sl ja r1)))
                                        ( ACons2
                                            (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t2 RNom sl ja r2)))
                                            ( ACons2
                                                ( joinRepBind
                                                    ( unJRRep
                                                        ( joinRoleSubstParamsU
                                                            sig
                                                            rt
                                                            (RNom : rs)
                                                            (UVar Zero : shiftUs Zero bs1)
                                                            (UVar Zero : shiftUs Zero bs2)
                                                            b
                                                            RRep
                                                            sl
                                                            ja'
                                                            rb
                                                        )
                                                    )
                                                )
                                                ANil2
                                            )
                                        )
                                    )
                                )
                            )
                        )
    RTCoArrR r1 r2 rb -> case f of
        TCoArrR t1 t2 b -> case sameLenUShift Zero rs bs1 of
            Refl ->
                let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                 in JRRep
                        ( joinRepNodeSucc
                            sig
                            rt
                            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                            Zero
                            [substParamsU bs1 (eraseTy t1), substParamsU bs1 (eraseTy t2), UBind (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseTy b))]
                            [substParamsU bs2 (eraseTy t1), substParamsU bs2 (eraseTy t2), UBind (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseTy b))]
                            ( ACons2
                                (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 t1 RRep sl ja r1))
                                ( ACons2
                                    (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 t2 RRep sl ja r2))
                                    ( ACons2
                                        ( joinRepBind
                                            ( unJRRep
                                                ( joinRoleSubstParamsU
                                                    sig
                                                    rt
                                                    (RNom : rs)
                                                    (UVar Zero : shiftUs Zero bs1)
                                                    (UVar Zero : shiftUs Zero bs2)
                                                    b
                                                    RRep
                                                    sl
                                                    ja'
                                                    rb
                                                )
                                            )
                                        )
                                        ANil2
                                    )
                                )
                            )
                        )
    RTCon -> case f of
        TCon _ -> JRRep joinRepRefl
    RTApp rf ra -> case f of
        TApp g a ->
            JRRep
                ( joinRepTyApp
                    sig
                    rt
                    (substParamsU bs1 (eraseTy g))
                    (substParamsU bs2 (eraseTy g))
                    (substParamsU bs1 (eraseTy a))
                    (substParamsU bs2 (eraseTy a))
                    (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 g RRep sl ja rf))
                    (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 a RNom sl ja ra))
                )
    RTCApp rf -> case f of
        TCApp g _ ->
            JRRep
                ( joinRepTyApp
                    sig
                    rt
                    (substParamsU bs1 (eraseTy g))
                    (substParamsU bs2 (eraseTy g))
                    (nthU [] Zero)
                    (nthU [] Zero)
                    (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 g RRep sl ja rf))
                    joinNomRefl
                )
    RTDApp l rargs -> case conPartsRoleArgs l (Is f) rargs of
        Is2 d us -> case eraseTConApp d us of
            Refl -> case substParamsApplyTyU bs1 (UNode Zero d []) (eraseTys us) of
                Refl -> case substParamsApplyTyU bs2 (UNode Zero d []) (eraseTys us) of
                    Refl -> case rolesOfLookup rt l of
                        Refl ->
                            JRRep
                                ( joinRepCon
                                    sig
                                    rt
                                    d
                                    (substParamsUs bs1 (eraseTys us))
                                    (substParamsUs bs2 (eraseTys us))
                                    (joinRoleSubstParamsRepArgsU sig rt rs bs1 bs2 us (rolesOf rt d) sl ja rargs)
                                )
    RTCast rt0 -> case f of
        TCast u _ -> joinRoleSubstParamsU sig rt rs bs1 bs2 u RRep sl ja rt0
    RTFamily ra -> case f of
        TFam fam args -> JRRep (joinNomToRep sig rt (UFam fam (substParamsUs bs1 (eraseTys args))) (UFam fam (substParamsUs bs2 (eraseTys args))) (joinNomFamily fam (substParamsUs bs1 (eraseTys args)) (substParamsUs bs2 (eraseTys args)) (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 args sl ja ra)))
    RTPro _ rfs -> case f of
        TPro d i _ fs ->
            JRRep
                ( joinNomToRep
                    sig
                    rt
                    (UCon (Succ d) i (substParamsUs bs1 (eraseTys fs)))
                    (UCon (Succ d) i (substParamsUs bs2 (eraseTys fs)))
                    ( joinNomCon
                        (Succ d)
                        i
                        (substParamsUs bs1 (eraseTys fs))
                        (substParamsUs bs2 (eraseTys fs))
                        (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 fs sl ja rfs)
                    )
                )
    RTHidden rp -> case f of
        THidden p -> JRRep (joinNomToRep sig rt (UOpen (substParamsU bs1 (eraseE p)) (UVar (Succ Zero))) (UOpen (substParamsU bs2 (eraseE p)) (UVar (Succ Zero))) (joinNomProjection (UVar (Succ Zero)) (joinRoleSubstParamsEU sig rt rs bs1 bs2 p sl ja rp)))
    RTTm re -> case f of
        TTm e ->
            JRRep
                ( joinNomToRep
                    sig
                    rt
                    (substParamsU bs1 (eraseE e))
                    (substParamsU bs2 (eraseE e))
                    (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
                )

-- | 'joinRoleSubstParamsU' on an expression at 'RNom' demand.
joinRoleSubstParamsEU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (e :: Expr) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleExpr rt rs e ->
    JoinNom sig (substParamsU bs1 (eraseE e)) (substParamsU bs2 (eraseE e))
joinRoleSubstParamsEU _ _ _ _ _ (ELit _) _ _ RELit = joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EVar p) sl ja (REVar l ge) =
    unJRNom (joinRoleNthU sig rt rs bs1 bs2 p RNom sl ja l ge)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ELam _ _ _ b) sl ja (RELam _ _ rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ELamR _ _ _ _ b) sl ja (RELamR _ _ rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EIntAdd _ f a) sl ja (REIntAdd rf ra) =
    joinNomIntAdd
        (substParamsU bs1 (eraseE f))
        (substParamsU bs2 (eraseE f))
        (substParamsU bs1 (eraseE a))
        (substParamsU bs2 (eraseE a))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 f sl ja rf)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 a sl ja ra)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EPrimOp1 _ _ a) sl ja (REPrimOp1 ra) =
    joinNomPrimOp1 (joinRoleSubstParamsEU sig rt rs bs1 bs2 a sl ja ra)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EPrimOp2 _ _ a b) sl ja (REPrimOp2 ra rb) =
    joinNomPrimOp2
        (substParamsU bs1 (eraseE a))
        (substParamsU bs2 (eraseE a))
        (substParamsU bs1 (eraseE b))
        (substParamsU bs2 (eraseE b))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 a sl ja ra)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 b sl ja rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EUTuple _ _ es) sl ja (REUTuple _ _ res) =
    case substParamsApplyU (UVar Zero : shiftUs Zero bs1) (UVar Zero) (shiftUs Zero (eraseEs es)) of
        Refl -> case substParamsApplyU (UVar Zero : shiftUs Zero bs2) (UVar Zero) (shiftUs Zero (eraseEs es)) of
            Refl -> case paramsWeakenUs bs1 (eraseEs es) of
                Refl -> case paramsWeakenUs bs2 (eraseEs es) of
                    Refl ->
                        joinNomLam
                            ( joinNomApply
                                (UVar Zero)
                                (shiftUs Zero (substParamsUs bs1 (eraseEs es)))
                                (shiftUs Zero (substParamsUs bs2 (eraseEs es)))
                                (joinArgsNomShift Zero (substParamsUs bs1 (eraseEs es)) (substParamsUs bs2 (eraseEs es)) (joinRoleSubstParamsEsU sig rt rs bs1 bs2 es sl ja res))
                            )
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECaseUTuple e _ arm) sl ja (RECaseUTuple re _ rarm) =
    joinNomApp
        (substParamsU bs1 (eraseE e))
        (substParamsU bs2 (eraseE e))
        (substParamsU bs1 (eraseE arm))
        (substParamsU bs2 (eraseE arm))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 arm sl ja rarm)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EUSum _ _ _ e) sl ja (REUSum _ _ re) =
    joinNomUSum (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECaseUSum e _ arms) sl ja (RECaseUSum re _ rarms) =
    joinNomCaseUSum
        (substParamsU bs1 (eraseE e))
        (substParamsU bs2 (eraseE e))
        (substParamsUs bs1 (eraseEs arms))
        (substParamsUs bs2 (eraseEs arms))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        (joinRoleSubstParamsEsU sig rt rs bs1 bs2 arms sl ja rarms)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESolo e) sl ja (RESolo re) = case paramsWeakenU bs1 (eraseE e) of
    Refl -> case paramsWeakenU bs2 (eraseE e) of
        Refl ->
            let a = substParamsU bs1 (eraseE e)
                b = substParamsU bs2 (eraseE e)
                field = joinNomShift Zero a b (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
             in joinNomLam (joinNomApp (UVar Zero) (UVar Zero) (shiftU Zero a) (shiftU Zero b) joinNomRefl field)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECaseSolo f a) sl ja (RECaseSolo rf ra) =
    joinNomApp
        (substParamsU bs1 (eraseE f))
        (substParamsU bs2 (eraseE f))
        (substParamsU bs1 (eraseE a))
        (substParamsU bs2 (eraseE a))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 f sl ja rf)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 a sl ja ra)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EApp f a) sl ja (REApp rf ra) =
    joinNomApp
        (substParamsU bs1 (eraseE f))
        (substParamsU bs2 (eraseE f))
        (substParamsU bs1 (eraseE a))
        (substParamsU bs2 (eraseE a))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 f sl ja rf)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 a sl ja ra)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ETLam _ _ b) sl ja (RETLam _ rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ETApp e t) sl ja (RETApp re rt0) =
    joinNomApp
        (substParamsU bs1 (eraseE e))
        (substParamsU bs2 (eraseE e))
        (substParamsU bs1 (eraseTy t))
        (substParamsU bs2 (eraseTy t))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t RNom sl ja rt0))
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECoLam _ _ b) sl ja (RECoLam _ _ rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECoLamR _ _ b) sl ja (RECoLamR _ _ rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECoApp f _) sl ja (RECoApp rf) =
    joinNomApp
        (substParamsU bs1 (eraseE f))
        (substParamsU bs2 (eraseE f))
        (nthU [] Zero)
        (nthU [] Zero)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 f sl ja rf)
        joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECoAppR f _) sl ja (RECoAppR rf) =
    joinNomApp
        (substParamsU bs1 (eraseE f))
        (substParamsU bs2 (eraseE f))
        (nthU [] Zero)
        (nthU [] Zero)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 f sl ja rf)
        joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECast e _) sl ja (RECast re) =
    joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECastR e _) sl ja (RECastR re _) =
    joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESubMult e _) sl ja (RESubMult re _) =
    joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EPack _ w e) sl ja (REPack _ rw re) =
    joinNomPack
        (substParamsU bs1 (eraseTy w))
        (substParamsU bs2 (eraseTy w))
        (substParamsU bs1 (eraseE e))
        (substParamsU bs2 (eraseE e))
        (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 w RNom sl ja rw))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EObservedField _ p _) sl ja (REObservedField rp _) = joinNomProjection (UVar Zero) (joinRoleSubstParamsEU sig rt rs bs1 bs2 p sl ja rp)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EPrivateField _ _ p) sl ja (REPrivateField _ _ rp) = joinNomProjection (UVar Zero) (joinRoleSubstParamsEU sig rt rs bs1 bs2 p sl ja rp)
joinRoleSubstParamsEU sig rt rs bs cs (EObservedCase _ p q _ arms) sl ja (REObservedCase _ rp rq _ ra) =
    let x = UOpen (eraseE p) (UVar Zero)
        w = UOpen (eraseE q) (UVar (Succ Zero))
        xb = substParamsU bs x
        xc = substParamsU cs x
        wb = substParamsU bs w
        wc = substParamsU cs w
        jq = joinRoleSubstParamsEU sig rt rs bs cs q sl ja rq
        jx = joinNomProjection (UVar Zero) (joinRoleSubstParamsEU sig rt rs bs cs p sl ja rp)
        jw = joinNomProjection (UVar (Succ Zero)) jq
     in case paramsObservedArms bs w x (eraseEs arms) of
            Refl -> case paramsObservedArms cs w x (eraseEs arms) of
                Refl ->
                    joinNomCase
                        (UOpen (substParamsU bs (eraseE q)) (UVar Zero))
                        (UOpen (substParamsU cs (eraseE q)) (UVar Zero))
                        (substParamsUs (xb : wb : bs) (eraseEs arms))
                        (substParamsUs (xc : wc : cs) (eraseEs arms))
                        (joinNomProjection (UVar Zero) jq)
                        (joinRoleSubstParamsEsU sig rt (RNom : RNom : rs) (xb : wb : bs) (xc : wc : cs) arms sl (JRACons (JRNom jx) (JRACons (JRNom jw) ja)) ra)
joinRoleSubstParamsEU sig rt rs bs cs (EUnpackNested _ pkg _ arms) sl ja (REUnpackNested _ rp _ ra) =
    let bs1 = UVar Zero : shiftUs Zero bs
        cs1 = UVar Zero : shiftUs Zero cs
        bs2 = UVar Zero : shiftUs Zero bs1
        cs2 = UVar Zero : shiftUs Zero cs1
        es = eraseEs arms
        js1 = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs cs ja)
        js2 = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero (RNom : rs) bs1 cs1 js1)
     in case sameLenUShift Zero rs bs of
            Refl -> case sameLenUShift Zero (RNom : rs) bs1 of
                Refl -> case paramsWeakenUs (UVar Zero : shiftUs Zero bs2) (shiftUs (Succ Zero) es) of
                    Refl -> case paramsWeakenUs (UVar Zero : shiftUs Zero cs2) (shiftUs (Succ Zero) es) of
                        Refl -> case paramsWeakenInnerArms bs1 es of
                            Refl -> case paramsWeakenInnerArms cs1 es of
                                Refl ->
                                    let as = substParamsUs bs2 es
                                        ds = substParamsUs cs2 es
                                        as1 = shiftUs (Succ Zero) as
                                        ds1 = shiftUs (Succ Zero) ds
                                        b1 = UCase (UVar Zero) (shiftUs Zero as1)
                                        b2 = UCase (UVar Zero) (shiftUs Zero ds1)
                                        js = joinRoleSubstParamsEsU sig rt (RNom : RNom : rs) bs2 cs2 arms sl js2 ra
                                        jb =
                                            joinNomCase
                                                (UVar Zero)
                                                (UVar Zero)
                                                (shiftUs Zero as1)
                                                (shiftUs Zero ds1)
                                                joinNomRefl
                                                (joinArgsNomShift Zero as1 ds1 (joinArgsNomShift (Succ Zero) as ds js))
                                     in joinNomOpen
                                            (substParamsU bs (eraseE pkg))
                                            (substParamsU cs (eraseE pkg))
                                            (UOpen (UVar Zero) b1)
                                            (UOpen (UVar Zero) b2)
                                            (joinRoleSubstParamsEU sig rt rs bs cs pkg sl ja rp)
                                            (joinNomOpen (UVar Zero) (UVar Zero) b1 b2 joinNomRefl jb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EUnpackCase _ pkg _ arms) sl ja (REUnpackCase _ rp _ ra) =
    case sameLenUShift Zero rs bs1 of
        Refl ->
            let ws1 = UVar Zero : shiftUs Zero bs1
                ws2 = UVar Zero : shiftUs Zero bs2
                js = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                as1 = substParamsUs ws1 (eraseEs arms)
                as2 = substParamsUs ws2 (eraseEs arms)
             in case paramsWeakenUs ws1 (eraseEs arms) of
                    Refl -> case paramsWeakenUs ws2 (eraseEs arms) of
                        Refl ->
                            joinNomOpen
                                (substParamsU bs1 (eraseE pkg))
                                (substParamsU bs2 (eraseE pkg))
                                (UCase (UVar Zero) (shiftUs Zero as1))
                                (UCase (UVar Zero) (shiftUs Zero as2))
                                (joinRoleSubstParamsEU sig rt rs bs1 bs2 pkg sl ja rp)
                                ( joinNomCase
                                    (UVar Zero)
                                    (UVar Zero)
                                    (shiftUs Zero as1)
                                    (shiftUs Zero as2)
                                    joinNomRefl
                                    (joinArgsNomShift Zero as1 as2 (joinRoleSubstParamsEsU sig rt (RNom : rs) ws1 ws2 arms sl js ra))
                                )
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EUnpack _ _ pkg _ body) sl ja (REUnpack _ _ rp rb) =
    case paramsOpenU bs1 (UOpen (eraseE pkg) (UVar (Succ Zero))) (eraseE body) of
        Refl -> case paramsOpenU bs2 (UOpen (eraseE pkg) (UVar (Succ Zero))) (eraseE body) of
            Refl -> case sameLenUShift Zero rs bs1 of
                Refl ->
                    let w1 = substParamsU bs1 (UOpen (eraseE pkg) (UVar (Succ Zero)))
                        w2 = substParamsU bs2 (UOpen (eraseE pkg) (UVar (Succ Zero)))
                        as = UVar Zero : shiftU Zero w1 : shiftUs Zero bs1
                        bs = UVar Zero : shiftU Zero w2 : shiftUs Zero bs2
                        jw = joinNomProjection (UVar (Succ Zero)) (joinRoleSubstParamsEU sig rt rs bs1 bs2 pkg sl ja rp)
                        js = JRACons (JRNom joinNomRefl) (JRACons (JRNom (joinNomShift Zero w1 w2 jw)) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja))
                     in joinNomApp
                            (ULam (substParamsU as (eraseE body)))
                            (ULam (substParamsU bs (eraseE body)))
                            (substParamsU bs1 (UOpen (eraseE pkg) (UVar Zero)))
                            (substParamsU bs2 (UOpen (eraseE pkg) (UVar Zero)))
                            (joinNomLam (joinRoleSubstParamsEU sig rt (RNom : RNom : rs) as bs body sl js rb))
                            (joinNomProjection (UVar Zero) (joinRoleSubstParamsEU sig rt rs bs1 bs2 pkg sl ja rp))
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EUnpackPack _ _ w payload body) sl ja (REUnpackPack _ _ rw re rb) =
    case paramsOpenU bs1 (eraseTy w) (eraseE body) of
        Refl -> case paramsOpenU bs2 (eraseTy w) (eraseE body) of
            Refl -> case sameLenUShift Zero rs bs1 of
                Refl ->
                    let w1 = substParamsU bs1 (eraseTy w)
                        w2 = substParamsU bs2 (eraseTy w)
                        as = UVar Zero : shiftU Zero w1 : shiftUs Zero bs1
                        bs = UVar Zero : shiftU Zero w2 : shiftUs Zero bs2
                        jw = unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 w RNom sl ja rw)
                        js = JRACons (JRNom joinNomRefl) (JRACons (JRNom (joinNomShift Zero w1 w2 jw)) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja))
                     in joinNomApp
                            (ULam (substParamsU as (eraseE body)))
                            (ULam (substParamsU bs (eraseE body)))
                            (substParamsU bs1 (eraseE payload))
                            (substParamsU bs2 (eraseE payload))
                            (joinNomLam (joinRoleSubstParamsEU sig rt (RNom : RNom : rs) as bs body sl js rb))
                            (joinRoleSubstParamsEU sig rt rs bs1 bs2 payload sl ja re)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECon d i _ ord xs kos es) sl ja (RECon _ rxs res) =
    joinNomCon
        (Succ d)
        i
        (substParamsUs bs1 (conArgsUOrd ord xs kos es))
        (substParamsUs bs2 (conArgsUOrd ord xs kos es))
        (joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 ord xs kos es sl ja rxs res)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECaseMatch e _ m u) sl ja (RECaseMatch re _ rm ru) =
    joinNomCase
        (substParamsU bs1 (eraseE e))
        (substParamsU bs2 (eraseE e))
        [substParamsU bs1 (eraseE m), substParamsU bs1 (eraseE u)]
        [substParamsU bs2 (eraseE m), substParamsU bs2 (eraseE u)]
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        ( ACons2
            (joinRoleSubstParamsEU sig rt rs bs1 bs2 m sl ja rm)
            (ACons2 (joinRoleSubstParamsEU sig rt rs bs1 bs2 u sl ja ru) ANil2)
        )
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECase _ e _ alts) sl ja (RECase _ re _ ralts) =
    joinNomCase
        (substParamsU bs1 (eraseE e))
        (substParamsU bs2 (eraseE e))
        (substParamsUs bs1 (eraseEs alts))
        (substParamsUs bs2 (eraseEs alts))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        (joinRoleSubstParamsEsU sig rt rs bs1 bs2 alts sl ja ralts)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECaseLit e _ _ alts def) sl ja (RECaseLit re _ ra rd) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let as = UVar Zero : shiftUs Zero bs1
            bs = UVar Zero : shiftUs Zero bs2
            ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomCaseLit
                (substParamsU bs1 (eraseE e))
                (substParamsU bs2 (eraseE e))
                (substParamsUs as (eraseEs alts))
                (substParamsUs bs (eraseEs alts))
                (substParamsU as (eraseE def))
                (substParamsU bs (eraseE def))
                (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
                (joinRoleSubstParamsEsU sig rt (RNom : rs) as bs alts sl ja' ra)
                (joinRoleSubstParamsEU sig rt (RNom : rs) as bs def sl ja' rd)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECaseR _ _ e _ _ alts) sl ja (RECaseR _ _ re _ ralts) =
    joinNomCaseR
        (substParamsU bs1 (eraseE e))
        (substParamsU bs2 (eraseE e))
        (substParamsUs bs1 (eraseEs alts))
        (substParamsUs bs2 (eraseEs alts))
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        (joinRoleSubstParamsEsU sig rt rs bs1 bs2 alts sl ja ralts)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ELet _ _ a b) sl ja (RELet _ _ ra rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomApp
                (ULam (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseE b)))
                (ULam (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseE b)))
                (substParamsU bs1 (eraseE a))
                (substParamsU bs2 (eraseE a))
                (joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb))
                (joinRoleSubstParamsEU sig rt rs bs1 bs2 a sl ja ra)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EFix _ e) sl ja (REFix _ re) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomFix (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) e sl ja' re)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ETy t) sl ja (RETy rt0) =
    unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 t RNom sl ja rt0)
joinRoleSubstParamsEU _ _ _ _ _ (EMatch _) _ _ REMatch = joinNomRefl
joinRoleSubstParamsEU _ _ _ _ _ EMultOne _ _ REMultOne = joinNomRefl
joinRoleSubstParamsEU _ _ _ _ _ EMultMany _ _ REMultMany = joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EMultMul p q) sl ja (REMultMul rp rq) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
        Zero
        [UNom (substParamsU bs1 (eraseE p)), UNom (substParamsU bs1 (eraseE q))]
        [UNom (substParamsU bs2 (eraseE p)), UNom (substParamsU bs2 (eraseE q))]
        ( ACons2
            (joinNomNom (joinRoleSubstParamsEU sig rt rs bs1 bs2 p sl ja rp))
            (ACons2 (joinNomNom (joinRoleSubstParamsEU sig rt rs bs1 bs2 q sl ja rq)) ANil2)
        )
joinRoleSubstParamsEU _ _ _ _ _ (EAbsurd _ _) _ _ (REAbsurd _) = joinNomRefl
joinRoleSubstParamsEU _ _ _ _ _ ESize0 _ _ RESize0 = joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESizeUp i) sl ja (RESizeUp ri) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
        Zero
        [UNom (substParamsU bs1 (eraseE i))]
        [UNom (substParamsU bs2 (eraseE i))]
        (ACons2 (joinNomNom (joinRoleSubstParamsEU sig rt rs bs1 bs2 i sl ja ri)) ANil2)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESizeMax i j) sl ja (RESizeMax ri rj) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
        Zero
        [UNom (substParamsU bs1 (eraseE i)), UNom (substParamsU bs1 (eraseE j))]
        [UNom (substParamsU bs2 (eraseE i)), UNom (substParamsU bs2 (eraseE j))]
        ( ACons2
            (joinNomNom (joinRoleSubstParamsEU sig rt rs bs1 bs2 i sl ja ri))
            (ACons2 (joinNomNom (joinRoleSubstParamsEU sig rt rs bs1 bs2 j sl ja rj)) ANil2)
        )
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESizeFin i) sl ja (RESizeFin ri) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
        Zero
        [UNom (substParamsU bs1 (eraseE i))]
        [UNom (substParamsU bs2 (eraseE i))]
        (ACons2 (joinNomNom (joinRoleSubstParamsEU sig rt rs bs1 bs2 i sl ja ri)) ANil2)
joinRoleSubstParamsEU _ _ _ _ _ ESizeInfty _ _ RESizeInfty = joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESizeOrdLam _ b) sl ja (RESizeOrdLam _ rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESizeSubLam _ _ b) sl ja (RESizeSubLam _ _ rb) = case sameLenUShift Zero rs bs1 of
    Refl ->
        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
         in joinNomLam (joinRoleSubstParamsEU sig rt (RNom : rs) (UVar Zero : shiftUs Zero bs1) (UVar Zero : shiftUs Zero bs2) b sl ja' rb)
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESizeOrdApp f _) sl ja (RESizeOrdApp rf) =
    joinNomApp
        (substParamsU bs1 (eraseE f))
        (substParamsU bs2 (eraseE f))
        (nthU [] Zero)
        (nthU [] Zero)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 f sl ja rf)
        joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ESizeSubApp f _) sl ja (RESizeSubApp rf) =
    joinNomApp
        (substParamsU bs1 (eraseE f))
        (substParamsU bs2 (eraseE f))
        (nthU [] Zero)
        (nthU [] Zero)
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 f sl ja rf)
        joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EDelay _ _ _ g) sl ja (REDelay _ _ rg) =
    joinRoleSubstParamsEU sig rt rs bs1 bs2 g sl ja rg
joinRoleSubstParamsEU sig rt rs bs1 bs2 (EForce j _ d) sl ja (REForce rj rd) =
    joinNomApp
        (UApp (substParamsU bs1 (eraseE d)) (substParamsU bs1 (eraseTy j)))
        (UApp (substParamsU bs2 (eraseE d)) (substParamsU bs2 (eraseTy j)))
        (nthU [] Zero)
        (nthU [] Zero)
        ( joinNomApp
            (substParamsU bs1 (eraseE d))
            (substParamsU bs2 (eraseE d))
            (substParamsU bs1 (eraseTy j))
            (substParamsU bs2 (eraseTy j))
            (joinRoleSubstParamsEU sig rt rs bs1 bs2 d sl ja rd)
            (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 j RNom sl ja rj))
        )
        joinNomRefl
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECoerceSize e _) sl ja (RECoerceSize re _) =
    joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re
joinRoleSubstParamsEU sig rt rs bs1 bs2 (ECloseCo tgt body) sl ja (RECloseCo _ rb) =
    case sameLenUShift Zero rs bs1 of
        Refl -> case paramsEraseCloseCoU bs1 tgt (eraseE body) of
            Refl -> case paramsEraseCloseCoU bs2 tgt (eraseE body) of
                Refl ->
                    let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs bs1 bs2 ja)
                     in joinNomCloseCoU
                            tgt
                            (substParamsU (UVar Zero : shiftUs Zero bs1) (eraseE body))
                            (substParamsU (UVar Zero : shiftUs Zero bs2) (eraseE body))
                            ( joinRoleSubstParamsEU
                                sig
                                rt
                                (RNom : rs)
                                (UVar Zero : shiftUs Zero bs1)
                                (UVar Zero : shiftUs Zero bs2)
                                body
                                sl
                                ja'
                                rb
                            )

-- | 'joinRoleSubstParamsEU' on a list of expressions.
joinRoleSubstParamsEsU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (es :: List Expr) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleExprs rt rs es ->
    JoinArgsNom sig (substParamsUs bs1 (eraseEs es)) (substParamsUs bs2 (eraseEs es))
joinRoleSubstParamsEsU _ _ _ _ _ [] _ _ REsNil = ANil2
joinRoleSubstParamsEsU sig rt rs bs1 bs2 (e : es) sl ja (REsCons re rest) =
    ACons2
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        (joinRoleSubstParamsEsU sig rt rs bs1 bs2 es sl ja rest)

-- | 'joinRoleSubstParamsU' on constructor arguments in telescope order.
joinRoleSubstParamsConArgsU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleTys rt rs xs RNom ->
    RoleExprs rt rs es ->
    JoinArgsNom sig (substParamsUs bs1 (conArgsUOrd ord xs kos es)) (substParamsUs bs2 (conArgsUOrd ord xs kos es))
joinRoleSubstParamsConArgsU _ _ _ _ _ [] _ _ _ _ _ _ _ = ANil2
joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 (TagTy : ord) (x : xs) kos es sl ja (RTysCons rx rxs) res =
    ACons2
        (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 x RNom sl ja rx))
        (joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 ord xs kos es sl ja rxs res)
joinRoleSubstParamsConArgsU _ _ _ _ _ (TagTy : _) [] _ _ _ _ _ _ = ANil2
joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 (TagTyK : ord) (x : xs) kos es sl ja (RTysCons rx rxs) res =
    ACons2
        (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 x RNom sl ja rx))
        (joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 ord xs kos es sl ja rxs res)
joinRoleSubstParamsConArgsU _ _ _ _ _ (TagTyK : _) [] _ _ _ _ _ _ = ANil2
joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 (TagTyArr : ord) (x : xs) kos es sl ja (RTysCons rx rxs) res =
    ACons2
        (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 x RNom sl ja rx))
        (joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 ord xs kos es sl ja rxs res)
joinRoleSubstParamsConArgsU _ _ _ _ _ (TagTyArr : _) [] _ _ _ _ _ _ = ANil2
joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 (TagCo : ord) xs (_ : kos) es sl ja rxs res =
    ACons2 joinNomRefl (joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 ord xs kos es sl ja rxs res)
joinRoleSubstParamsConArgsU _ _ _ _ _ (TagCo : _) _ [] _ _ _ _ _ = ANil2
joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 (TagTm : ord) xs kos (e : es) sl ja rxs (REsCons re res) =
    ACons2
        (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)
        (joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 ord xs kos es sl ja rxs res)
joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 (TagPrim : ord) xs kos (e : es) sl ja rxs (REsCons re res) = case paramsWeakenU bs1 (eraseE e) of
    Refl -> case paramsWeakenU bs2 (eraseE e) of
        Refl ->
            ACons2
                (joinNomLam (joinNomShift Zero (substParamsU bs1 (eraseE e)) (substParamsU bs2 (eraseE e)) (joinRoleSubstParamsEU sig rt rs bs1 bs2 e sl ja re)))
                (joinRoleSubstParamsConArgsU sig rt rs bs1 bs2 ord xs kos es sl ja rxs res)
joinRoleSubstParamsConArgsU _ _ _ _ _ (TagTm : _) _ _ [] _ _ _ _ = ANil2
joinRoleSubstParamsConArgsU _ _ _ _ _ (TagPrim : _) _ _ [] _ _ _ _ = ANil2

-- | 'joinRoleSubstParamsU' on 'RoleArgs' at 'RNom' demand.
joinRoleSubstParamsNomArgsU ::
    forall drs.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (us :: List Ty) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleArgs rt rs us drs RNom ->
    JoinArgsNom sig (substParamsUs bs1 (eraseTys us)) (substParamsUs bs2 (eraseTys us))
joinRoleSubstParamsNomArgsU _ _ _ _ _ [] _ _ RANil = ANil2
joinRoleSubstParamsNomArgsU sig rt rs bs1 bs2 (u : us) sl ja (RACons ru rest) =
    ACons2
        (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 u RNom sl ja ru))
        (joinRoleSubstParamsNomArgsU sig rt rs bs1 bs2 us sl ja rest)

-- | 'joinRoleSubstParamsU' on 'RoleArgs' at 'RRep' demand.
joinRoleSubstParamsRepArgsU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (us :: List Ty) (drs :: List Role) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleArgs rt rs us drs RRep ->
    JoinRoleArgs sig rt drs (substParamsUs bs1 (eraseTys us)) (substParamsUs bs2 (eraseTys us))
joinRoleSubstParamsRepArgsU _ _ _ _ _ [] _ _ _ RANil = JRANil
joinRoleSubstParamsRepArgsU sig rt rs bs1 bs2 (u : us) (r : drs) sl ja (RACons ru rest) =
    JRACons
        (joinRoleSubstParamsU sig rt rs bs1 bs2 u r sl ja ru)
        (joinRoleSubstParamsRepArgsU sig rt rs bs1 bs2 us drs sl ja rest)
joinRoleSubstParamsRepArgsU _ _ _ _ _ (_ : _) [] _ _ r = case r of {}

-- | 'joinRoleSubstParamsU' on 'RoleTys' at 'RNom' demand.
joinRoleSubstParamsNomTysU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (us :: List Ty) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleTys rt rs us RNom ->
    JoinArgsNom sig (substParamsUs bs1 (eraseTys us)) (substParamsUs bs2 (eraseTys us))
joinRoleSubstParamsNomTysU _ _ _ _ _ [] _ _ RTysNil = ANil2
joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 (u : us) sl ja (RTysCons ru rest) =
    ACons2
        (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 u RNom sl ja ru))
        (joinRoleSubstParamsNomTysU sig rt rs bs1 bs2 us sl ja rest)

-- | 'joinRoleSubstParamsU' on 'RoleTys' at 'RNom' demand wrapped in 'UNom'.
joinRoleSubstParamsNomWrappedTysU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (us :: List Ty) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleTys rt rs us RNom ->
    JoinArgsNom sig (substParamsUs bs1 (eraseNomTys us)) (substParamsUs bs2 (eraseNomTys us))
joinRoleSubstParamsNomWrappedTysU _ _ _ _ _ [] _ _ RTysNil = ANil2
joinRoleSubstParamsNomWrappedTysU sig rt rs bs1 bs2 (u : us) sl ja (RTysCons ru rest) =
    ACons2
        (joinNomNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 u RNom sl ja ru)))
        (joinRoleSubstParamsNomWrappedTysU sig rt rs bs1 bs2 us sl ja rest)

-- | 'joinRoleSubstParamsU' on 'RoleTys' at 'RNom' demand wrapped in 'UNom' for representational joins.
joinRoleSubstParamsRepWrappedNomTysU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (us :: List Ty) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleTys rt rs us RNom ->
    JoinArgsRep sig rt (substParamsUs bs1 (eraseNomTys us)) (substParamsUs bs2 (eraseNomTys us))
joinRoleSubstParamsRepWrappedNomTysU _ _ _ _ _ [] _ _ RTysNil = ANil2
joinRoleSubstParamsRepWrappedNomTysU sig rt rs bs1 bs2 (u : us) sl ja (RTysCons ru rest) =
    ACons2
        (joinRepNom (unJRNom (joinRoleSubstParamsU sig rt rs bs1 bs2 u RNom sl ja ru)))
        (joinRoleSubstParamsRepWrappedNomTysU sig rt rs bs1 bs2 us sl ja rest)

-- | 'joinRoleSubstParamsU' on 'RoleTys' at 'RRep' demand.
joinRoleSubstParamsRepTysU ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (bs1 :: List U) (bs2 :: List U) (us :: List Ty) ->
    sameLenU rs bs1 :~: True ->
    JoinRoleArgs sig rt rs bs1 bs2 ->
    RoleTys rt rs us RRep ->
    JoinArgsRep sig rt (substParamsUs bs1 (eraseTys us)) (substParamsUs bs2 (eraseTys us))
joinRoleSubstParamsRepTysU _ _ _ _ _ [] _ _ RTysNil = ANil2
joinRoleSubstParamsRepTysU sig rt rs bs1 bs2 (u : us) sl ja (RTysCons ru rest) =
    ACons2
        (unJRRep (joinRoleSubstParamsU sig rt rs bs1 bs2 u RRep sl ja ru))
        (joinRoleSubstParamsRepTysU sig rt rs bs1 bs2 us sl ja rest)

-- | Role-sound 'substParamsKind' over saturated role-joinable environments.
joinRoleSubstParamsKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Arg) (env2 :: List Arg) (k :: Kind) ->
    sameLenU rs (eraseArgs env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseArgs env1) (eraseArgs env2) ->
    RoleKind rt rs k ->
    JoinNom sig (eraseKind (substParamsKindD Zero env1 k)) (eraseKind (substParamsKindD Zero env2 k))
joinRoleSubstParamsKind sig rt rs env1 env2 k sl ja rk = case eraseSubstParamsKindD Zero env1 k of
    Refl -> case eraseSubstParamsKindD Zero env2 k of
        Refl -> joinRoleSubstParamsKindU sig rt rs (eraseArgs env1) (eraseArgs env2) k sl ja rk

-- | Role-sound 'substParams' over saturated role-joinable environments.
joinRoleSubstParams ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Arg) (env2 :: List Arg) (f :: Ty) (req :: Role) ->
    sameLenU rs (eraseArgs env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseArgs env1) (eraseArgs env2) ->
    RoleTy rt rs f req ->
    JoinRole sig rt req (eraseTy (substParamsD Zero env1 f)) (eraseTy (substParamsD Zero env2 f))
joinRoleSubstParams sig rt rs env1 env2 f req sl ja rty = case eraseSubstParamsD Zero env1 f of
    Refl -> case eraseSubstParamsD Zero env2 f of
        Refl -> joinRoleSubstParamsU sig rt rs (eraseArgs env1) (eraseArgs env2) f req sl ja rty

-- | Representational push preserves erased existential types for a well-typed constructor telescope.
erasePushXsR ::
    forall em sig g env.
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (m :: Nat) (xs0 :: List Ty) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    SlotsOkM em sig g slots xs kos es env ->
    eraseTys xs :~: eraseTys (pushXsOrdR (slotOrder slots) j rco xs m xs0 kos0 es0)
erasePushXsR [] _ _ [] _ _ [] [] _ _ SlotsNil = Refl
erasePushXsR (SEx (KTy KClassSort h) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case isLiftedTypeHead h of
        True -> case erasePushXsR slots j rco xs m xs0 kos es kos0 es0 rest of
            Refl -> Refl
        False -> case erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
            Refl -> Refl
erasePushXsR (SEx (KTy (KClassVal _) _) : slots) j rco (x : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case eraseUnreflect x of
        Refl -> case erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
            Refl -> Refl
erasePushXsR (SEx (KFun _ _ _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushXsR (SEx (KCoFun _ _ _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushXsR (SEq _ _ _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsEq _ rest) =
    erasePushXsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushXsR (SEqR _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsEqR _ rest) =
    erasePushXsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushXsR (SField _ _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsField _ _ rest) =
    erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushXsR (SPrimField _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsPrim _ rest) =
    erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushXsR (SSizeOrd _ _ _ _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsSizeOrd _ rest) =
    erasePushXsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest

-- | Representational push preserves erased field expressions for a well-typed constructor telescope.
erasePushEsR ::
    forall em sig g env.
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (m :: Nat) (xs0 :: List Ty) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    SlotsOkM em sig g slots xs kos es env ->
    eraseEs es :~: eraseEs (pushEsOrdR (slotOrder slots) j rco xs0 m kos es kos0 es0)
erasePushEsR [] _ _ [] _ _ [] [] _ _ SlotsNil = Refl
erasePushEsR (SEx (KTy KClassSort h) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case isLiftedTypeHead h of
        True -> erasePushEsR slots j rco xs m xs0 kos es kos0 es0 rest
        False -> erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEsR (SEx (KTy (KClassVal _) _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEsR (SEx (KFun _ _ _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEsR (SEx (KCoFun _ _ _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEsR (SEq _ _ _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsEq _ rest) =
    erasePushEsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushEsR (SEqR _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsEqR _ rest) =
    erasePushEsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushEsR (SField _ _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsField _ _ rest) =
    case erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushEsR (SPrimField _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsPrim _ rest) =
    case erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushEsR (SSizeOrd _ _ _ _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsSizeOrd _ rest) =
    erasePushEsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest

-- | Role-sound completeness along 'RoleSlots', 'SlotAt', and 'instSlotAt'.
completeSlotRoleEnv ::
    forall k f r t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (slots :: List Slot) (env1 :: List Arg) (env2 :: List Arg) (xs1 :: List Ty) (xs2 :: List Ty) (kos1 :: List RArg) (kos2 :: List RArg) (es1 :: List Expr) (es2 :: List Expr) ->
    sameLenU rs (eraseArgs env1) :~: True ->
    RoleSlots rt rs slots ->
    SlotAt slots k f r ->
    JoinRoleArgs sig rt rs (eraseArgs env1) (eraseArgs env2) ->
    eraseTys xs1 :~: eraseTys xs2 ->
    eraseEs es1 :~: eraseEs es2 ->
    instSlotAt slots k env1 xs1 kos1 es1 :~: Just t1 ->
    instSlotAt slots k env2 xs2 kos2 es2 :~: Just t2 ->
    JoinRole sig rt r (eraseTy t1) (eraseTy t2)
completeSlotRoleEnv sig rt rs (SEx (KTy (KClassVal _) f) : _) env1 env2 _ _ _ _ _ _ sl (RSEx (RKTyVal _ rf) _) SAExKHere ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 f RNom sl ja rf
completeSlotRoleEnv sig rt rs (SEx k : _) env1 env2 _ _ _ _ _ _ sl (RSEx rk _) (SAExArrHere hk) ja _ _ eq1 eq2 =
    case hk of
        HKType Refl -> case (eq1, eq2) of
            (Refl, Refl) ->
                JRNom
                    ( joinNomNode
                        (Succ (Succ Zero))
                        Zero
                        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind (substParamsKindD Zero env1 k), UBind (eraseTy unitBody)]
                        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind (substParamsKindD Zero env2 k), UBind (eraseTy unitBody)]
                        (ACons2 joinNomRefl (ACons2 (joinRoleSubstParamsKind sig rt rs env1 env2 k sl ja rk) (ACons2 joinNomRefl ANil2)))
                    )
        HKFun -> case (eq1, eq2) of
            (Refl, Refl) ->
                JRNom
                    ( joinNomNode
                        (Succ (Succ Zero))
                        Zero
                        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind (substParamsKindD Zero env1 k), UBind (eraseTy unitBody)]
                        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind (substParamsKindD Zero env2 k), UBind (eraseTy unitBody)]
                        (ACons2 joinNomRefl (ACons2 (joinRoleSubstParamsKind sig rt rs env1 env2 k sl ja rk) (ACons2 joinNomRefl ANil2)))
                    )
        HKCoFun -> case (eq1, eq2) of
            (Refl, Refl) ->
                JRNom
                    ( joinNomNode
                        (Succ (Succ Zero))
                        Zero
                        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind (substParamsKindD Zero env1 k), UBind (eraseTy unitBody)]
                        [UNom (eraseTy (TTm (EMatch Unmatchable))), eraseKind (substParamsKindD Zero env2 k), UBind (eraseTy unitBody)]
                        (ACons2 joinNomRefl (ACons2 (joinRoleSubstParamsKind sig rt rs env1 env2 k sl ja rk) (ACons2 joinNomRefl ANil2)))
                    )
completeSlotRoleEnv sig rt rs (SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : slots) env1 env2 (x1 : xs1) (x2 : xs2) kos1 kos2 es1 es2 sl (RSEx _ rest) (SAExTThere sa) ja Refl eqEs eq1 eq2 =
    completeSlotRoleEnv sig rt (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
completeSlotRoleEnv _ _ _ (SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : _) _ _ [] _ _ _ _ _ _ (RSEx _ _) (SAExTThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : _) _ _ (_ : _) [] _ _ _ _ _ (RSEx _ _) (SAExTThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv sig rt rs (SEx (KTy (KClassVal _) _) : slots) env1 env2 (x1 : xs1) (x2 : xs2) kos1 kos2 es1 es2 sl (RSEx _ rest) (SAExKThere sa) ja Refl eqEs eq1 eq2 =
    completeSlotRoleEnv sig rt (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
completeSlotRoleEnv _ _ _ (SEx (KTy (KClassVal _) _) : _) _ _ [] _ _ _ _ _ _ (RSEx _ _) (SAExKThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEx (KTy (KClassVal _) _) : _) _ _ (_ : _) [] _ _ _ _ _ (RSEx _ _) (SAExKThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv sig rt rs (SEx _ : slots) env1 env2 (x1 : xs1) (x2 : xs2) kos1 kos2 es1 es2 sl (RSEx _ rest) (SAExArrThere hk sa) ja Refl eqEs eq1 eq2 =
    case hk of
        HKType Refl -> completeSlotRoleEnv sig rt (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
        HKFun -> completeSlotRoleEnv sig rt (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
        HKCoFun -> completeSlotRoleEnv sig rt (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
completeSlotRoleEnv _ _ _ (SEx _ : _) _ _ [] _ _ _ _ _ _ (RSEx _ _) (SAExArrThere hk _) _ _ _ eq1 _ =
    case hk of
        HKType Refl -> case eq1 of {}
        HKFun -> case eq1 of {}
        HKCoFun -> case eq1 of {}
completeSlotRoleEnv _ _ _ (SEx _ : _) _ _ (_ : _) [] _ _ _ _ _ (RSEx _ _) (SAExArrThere hk _) _ _ _ _ eq2 =
    case hk of
        HKType Refl -> case eq2 of {}
        HKFun -> case eq2 of {}
        HKCoFun -> case eq2 of {}
completeSlotRoleEnv sig rt rs (SEq _ _ (MkEqn l _) : _) env1 env2 _ _ _ _ _ _ sl (RSEq _ _ rl _ _) SAEqL ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 l RNom sl ja rl
completeSlotRoleEnv sig rt rs (SEqR (MkEqn l _) : _) env1 env2 _ _ _ _ _ _ sl (RSEqR rl _ _) SAEqLRep ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 l RRep sl ja rl
completeSlotRoleEnv sig rt rs (SEq _ _ (MkEqn _ rt0) : _) env1 env2 _ _ _ _ _ _ sl (RSEq _ _ _ rr _) SAEqR ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 rt0 RNom sl ja rr
completeSlotRoleEnv sig rt rs (SEqR (MkEqn _ rt0) : _) env1 env2 _ _ _ _ _ _ sl (RSEqR _ rr _) SAEqRRep ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 rt0 RRep sl ja rr
completeSlotRoleEnv sig rt rs (SEq _ _ (MkEqn _ _) : slots) env1 env2 xs1 xs2 (RANom ko1 : kos1) (RANom ko2 : kos2) es1 es2 sl (RSEq _ _ _ _ rest) (SAEqThere sa) ja eqXs eqEs eq1 eq2 =
    completeSlotRoleEnv sig rt (RNom : rs) slots (ArgCo ko1 : env1) (ArgCo ko2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) eqXs eqEs eq1 eq2
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ [] _ _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RARep _ : _) _ _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RAPhant _ _ : _) _ _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RASizeOrd _ : _) _ _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RASizeSub _ : _) _ _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RANom _ : _) [] _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RANom _ : _) (RARep _ : _) _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RANom _ : _) (RAPhant _ _ : _) _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RANom _ : _) (RASizeOrd _ : _) _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv _ _ _ (SEq _ _ (MkEqn _ _) : _) _ _ _ _ (RANom _ : _) (RASizeSub _ : _) _ _ _ (RSEq _ _ _ _ _) (SAEqThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv sig rt rs (SEqR (MkEqn _ _) : slots) env1 env2 xs1 xs2 (_ : kos1) (_ : kos2) es1 es2 sl (RSEqR _ _ rest) (SAEqThereRep sa) ja eqXs eqEs eq1 eq2 =
    completeSlotRoleEnv sig rt rs slots env1 env2 xs1 xs2 kos1 kos2 es1 es2 sl rest sa ja eqXs eqEs eq1 eq2
completeSlotRoleEnv _ _ _ (SEqR (MkEqn _ _) : _) _ _ _ _ [] _ _ _ _ (RSEqR _ _ _) (SAEqThereRep _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SEqR (MkEqn _ _) : _) _ _ _ _ (_ : _) [] _ _ _ (RSEqR _ _ _) (SAEqThereRep _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv sig rt rs (SSizeOrd _ _ l _ : _) env1 env2 _ _ _ _ _ _ sl (RSSizeOrd rl _ _) SASizeOrdL ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 l RNom sl ja rl
completeSlotRoleEnv sig rt rs (SSizeOrd _ _ _ rt0 : _) env1 env2 _ _ _ _ _ _ sl (RSSizeOrd _ rr _) SASizeOrdR ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 rt0 RNom sl ja rr
completeSlotRoleEnv sig rt rs (SSizeOrd _ _ _ _ : slots) env1 env2 xs1 xs2 (_ : kos1) (_ : kos2) es1 es2 sl (RSSizeOrd _ _ rest) (SASizeOrdThere sa) ja eqXs eqEs eq1 eq2 =
    completeSlotRoleEnv sig rt rs slots env1 env2 xs1 xs2 kos1 kos2 es1 es2 sl rest sa ja eqXs eqEs eq1 eq2
completeSlotRoleEnv _ _ _ (SSizeOrd _ _ _ _ : _) _ _ _ _ [] _ _ _ _ (RSSizeOrd _ _ _) (SASizeOrdThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SSizeOrd _ _ _ _ : _) _ _ _ _ (_ : _) [] _ _ _ (RSSizeOrd _ _ _) (SASizeOrdThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv sig rt rs (SField _ f : slots) env1 env2 _ _ _ _ _ _ sl (RSField _ rf _) SAFieldHere ja _ _ Refl Refl =
    joinRoleGe
        sig
        rt
        (fieldSlotRole slots)
        RRep
        (eraseTy (substParamsD Zero env1 f))
        (eraseTy (substParamsD Zero env2 f))
        (fieldSlotRoleGeRep slots)
        (joinRoleSubstParams sig rt rs env1 env2 f (fieldSlotRole slots) sl ja rf)
completeSlotRoleEnv sig rt rs (SField _ _ : slots) env1 env2 xs1 xs2 kos1 kos2 (e1 : es1) (e2 : es2) sl (RSField _ _ rest) (SAFieldThere sa) ja eqXs Refl eq1 eq2 =
    case eraseReflect e1 of
        Refl -> case eraseReflect e2 of
            Refl ->
                completeSlotRoleEnv
                    sig
                    rt
                    (RNom : rs)
                    slots
                    (ArgTy (reflect e1) : env1)
                    (ArgTy (reflect e2) : env2)
                    xs1
                    xs2
                    kos1
                    kos2
                    es1
                    es2
                    sl
                    rest
                    sa
                    (JRACons (JRNom joinNomRefl) ja)
                    eqXs
                    Refl
                    eq1
                    eq2
completeSlotRoleEnv sig rt rs (SPrimField _ : slots) env1 env2 xs1 xs2 kos1 kos2 (_ : es1) (_ : es2) sl (RSPrim rest) (SAPrimThere sa) ja eqXs Refl eq1 eq2 =
    completeSlotRoleEnv sig rt rs slots env1 env2 xs1 xs2 kos1 kos2 es1 es2 sl rest sa ja eqXs Refl eq1 eq2
completeSlotRoleEnv _ _ _ (SField _ _ : _) _ _ _ _ _ _ [] _ _ (RSField _ _ _) (SAFieldThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SPrimField _ : _) _ _ _ _ _ _ [] _ _ (RSPrim _) (SAPrimThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRoleEnv _ _ _ (SField _ _ : _) _ _ _ _ _ _ (_ : _) [] _ (RSField _ _ _) (SAFieldThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRoleEnv _ _ _ (SPrimField _ : _) _ _ _ _ _ _ (_ : _) [] _ (RSPrim _) (SAPrimThere _) _ _ _ _ eq2 = case eq2 of {}

-- | 'completeSlotRoleEnv' at environments of type entries.
completeSlotRole ::
    forall k f r t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (slots :: List Slot) (env1 :: List Ty) (env2 :: List Ty) (xs1 :: List Ty) (xs2 :: List Ty) (kos1 :: List RArg) (kos2 :: List RArg) (es1 :: List Expr) (es2 :: List Expr) ->
    sameLenU rs (eraseTys env1) :~: True ->
    RoleSlots rt rs slots ->
    SlotAt slots k f r ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    eraseTys xs1 :~: eraseTys xs2 ->
    eraseEs es1 :~: eraseEs es2 ->
    instSlotAt slots k (tyArgs env1) xs1 kos1 es1 :~: Just t1 ->
    instSlotAt slots k (tyArgs env2) xs2 kos2 es2 :~: Just t2 ->
    JoinRole sig rt r (eraseTy t1) (eraseTy t2)
completeSlotRole sig rt rs slots env1 env2 xs1 xs2 kos1 kos2 es1 es2 sl rsl sa ja eqXs eqEs eq1 eq2 = case eraseTyArgs env1 of
    Refl -> case eraseTyArgs env2 of
        Refl -> completeSlotRoleEnv sig rt rs slots (tyArgs env1) (tyArgs env2) xs1 xs2 kos1 kos2 es1 es2 sl rsl sa ja eqXs eqEs eq1 eq2

-- | Completeness for nominal coercions almost devoid of every coercion variable in @g@.
completeNDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoid g co ->
    CoHas sig g co t1 t2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2)
completeNDevoid _ _ _ (CoRefl _) _ _ _ _ (CRefl _) = joinNomRefl
completeNDevoid sig rt g (CoSym co) ws lr wg (DCSym ad) (CSym c) = joinNomSym (completeNDevoid sig rt g co ws lr wg ad c)
completeNDevoid sig rt g (CoTrans c1 c2) ws lr wg (DCTrans ad1 ad2) (CTrans d1 d2) = case coEnds sig g c1 d1 of
    Is2 _ m -> joinNomTrans sig (eraseTy m) (completeNDevoid sig rt g c1 ws lr wg ad1 d1) (completeNDevoid sig rt g c2 ws lr wg ad2 d2)
completeNDevoid _ _ g (CoVar _) _ _ _ (DCVar eq) (CVar l) = devoidLookup g l eq
completeNDevoid sig _ _ (CoFamily _ _ ts _) _ _ _ _ (CFamily l li _ sel) = case lookupVal sig l of
    Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule _ ps rhs) -> case familyRulesAt sig l of
            Refl -> case eraseSubstParams (revTys ts) rhs of
                Refl -> joinNomStep (PNFamilyBeta (Is (executableRules mode rules)) (Is rhs) (Is (eraseTys (revTys ts))) (forgetIndex sel) (parNomRefls (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps)))) (forgetIndex sel))
completeNDevoid sig rt g (CoFamilyCong f cs) ws lr wg (DCFamilyCong ads) (CFamilyCong _ ds _ _) = case coEndsArgs sig g cs ds of
    Is2 as bs -> joinNomFamily f (eraseTys as) (eraseTys bs) (completeNArgsDevoid sig rt g cs ws lr wg ads ds)
completeNDevoid sig _ _ (CoFamily _ _ ts _) _ _ _ _ (CFamilyIdx l li _ sel) = case lookupVal sig l of
    Is (MkIdxFamilyDecl _ _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule _ ps rhs) -> case idxFamilyRulesAt sig l of
            Refl -> case eraseSubstParams (revTys ts) rhs of
                Refl -> joinNomStep (PNFamilyBeta (Is (executableRules mode rules)) (Is rhs) (Is (eraseTys (revTys ts))) (forgetIndex sel) (parNomRefls (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps)))) (forgetIndex sel))
completeNDevoid sig rt g (CoFamilyCong f cs) ws lr wg (DCFamilyCong ads) (CFamilyIdxCong _ ds _ _ _ _) = case coEndsArgs sig g cs ds of
    Is2 as bs -> joinNomFamily f (eraseTys as) (eraseTys bs) (completeNArgsDevoid sig rt g cs ws lr wg ads ds)
completeNDevoid sig rt g (CoCon d kos) ws lr wg (DCCon ads) (CCon cs _ _) = case coEndsArgs sig g kos cs of
    Is2 ts1 ts2 -> case eraseTConApp d ts1 of
        Refl -> case eraseTConApp d ts2 of
            Refl -> joinNomConApp d (eraseTys ts1) (eraseTys ts2) (completeNArgsDevoid sig rt g kos ws lr wg ads cs)
completeNDevoid sig rt g (CoApp c1 c2) ws lr wg (DCApp ad1 ad2) (CApp d1 d2 _ _) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            joinNomTyApp
                (eraseTy f1)
                (eraseTy f2)
                (eraseTy a1)
                (eraseTy a2)
                (completeNDevoid sig rt g c1 ws lr wg ad1 d1)
                (completeNDevoid sig rt g c2 ws lr wg ad2 d2)
completeNDevoid sig rt g (CoAppE c1 c2) ws lr wg (DCAppE ad1 ad2) (CAppE d1 d2 _ _) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 -> case eraseUnreflect f1 of
            Refl -> case eraseUnreflect f2 of
                Refl -> case eraseUnreflect a1 of
                    Refl -> case eraseUnreflect a2 of
                        Refl ->
                            joinNomApp
                                (eraseTy f1)
                                (eraseTy f2)
                                (eraseTy a1)
                                (eraseTy a2)
                                (completeNDevoid sig rt g c1 ws lr wg ad1 d1)
                                (completeNDevoid sig rt g c2 ws lr wg ad2 d2)
completeNDevoid sig rt g (CoCApp c0 _ _) ws lr wg (DCCApp ad0 _ _) (CCApp d0 _ _) = case coEnds sig g c0 d0 of
    Is2 f1 f2 ->
        joinNomTyApp
            (eraseTy f1)
            (eraseTy f2)
            (nthU [] Zero)
            (nthU [] Zero)
            (completeNDevoid sig rt g c0 ws lr wg ad0 d0)
            joinNomRefl
completeNDevoid sig rt g (CoAppL co) ws lr wg (DCAppL ad) (CAppL _ d) = case coEnds sig g co d of
    Is2 u1 u2 -> case u1 of
        TApp _ _ -> case u2 of
            TApp _ _ -> case tyAppJoinNom (completeNDevoid sig rt g co ws lr wg ad d) of
                TyAppJoinNom jf _ -> jf
completeNDevoid sig rt g (CoAppR co) ws lr wg (DCAppR ad) (CAppR _ d) = case coEnds sig g co d of
    Is2 u1 u2 -> case u1 of
        TApp _ _ -> case u2 of
            TApp _ _ -> case tyAppJoinNom (completeNDevoid sig rt g co ws lr wg ad d) of
                TyAppJoinNom _ ja -> ja
completeNDevoid sig rt g (CoPro d i _ kos) ws lr wg (DCPro ads) (CPro cs _ _) = case coEndsArgs sig g kos cs of
    Is2 fs1 fs2 -> joinNomCon (Succ d) i (eraseTys fs1) (eraseTys fs2) (completeNArgsDevoid sig rt g kos ws lr wg ads cs)
completeNDevoid sig _ _ (CoStep e e') _ _ _ _ (CStep st _ _) = case eraseReflect e' of
    Refl -> joinNomStar (stepParNom sig e st)
completeNDevoid sig rt g (CoNth k co) ws lr wg (DCNth ad) (CNthCon c eq1 eq2 l1 l2) = case coEnds sig g co c of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
        Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) eq2 of
            Is2 d2 ts2 -> case tConSpineSound u1 eq1 of
                Refl -> case tConSpineSound u2 eq2 of
                    Refl -> case eraseTConApp d1 ts1 of
                        Refl -> case eraseTConApp d2 ts2 of
                            Refl -> case conAppJoinNom d1 d2 (eraseTys ts1) (eraseTys ts2) (completeNDevoid sig rt g co ws lr wg ad c) of
                                ConAppJoinNom ja -> case lookupErase l1 of
                                    Refl -> case lookupErase l2 of
                                        Refl -> joinNomNth ja k
completeNDevoid sig rt g (CoNth k co) ws lr wg (DCNth ad) (CNthPro c l1 l2) = case coEnds sig g co c of
    Is2 u1 u2 -> case proArgs (Is u1) of
        Is ts1 -> case proArgs (Is u2) of
            Is ts2 -> case conJoinNom (eraseTys ts1) (eraseTys ts2) (completeNDevoid sig rt g co ws lr wg ad c) of
                ConJoinNom ja -> case lookupErase l1 of
                    Refl -> case lookupErase l2 of
                        Refl -> joinNomNth ja k
completeNDevoid sig rt g (CoCaseR _ _ _ _ _ s ks) ws lr wg (DCCaseR _ _ _ _ ads adks) (CCaseR _ _ ds dks _ _) = case coEnds sig g s ds of
    Is2 s1 s2 -> case coEndsArgs sig g ks dks of
        Is2 as bs -> case eraseUnreflect s1 of
            Refl -> case eraseUnreflect s2 of
                Refl -> case eraseUnreflects as of
                    Refl -> case eraseUnreflects bs of
                        Refl ->
                            joinNomCaseR
                                (eraseTy s1)
                                (eraseTy s2)
                                (eraseTys as)
                                (eraseTys bs)
                                (completeNDevoid sig rt g s ws lr wg ads ds)
                                (completeNArgsDevoid sig rt g ks ws lr wg adks dks)
completeNDevoid sig rt g (CoCase _ _ s ks) ws lr wg (DCCase _ ads adks) (CCase _ ds dks _ _) = case coEnds sig g s ds of
    Is2 s1 s2 -> case coEndsArgs sig g ks dks of
        Is2 as bs -> case eraseUnreflect s1 of
            Refl -> case eraseUnreflect s2 of
                Refl -> case eraseUnreflects as of
                    Refl -> case eraseUnreflects bs of
                        Refl ->
                            joinNomCase
                                (eraseTy s1)
                                (eraseTy s2)
                                (eraseTys as)
                                (eraseTys bs)
                                (completeNDevoid sig rt g s ws lr wg ads ds)
                                (completeNArgsDevoid sig rt g ks ws lr wg adks dks)
completeNDevoid sig rt g (CoCall f kos) ws lr wg (DCCall ads) (CCall cs _ _) = case coEndsArgs sig g kos cs of
    Is2 us1 us2 -> case callErase f us1 of
        Refl -> case callErase f us2 of
            Refl -> joinNomApply (eraseE f) (eraseTys us1) (eraseTys us2) (completeNArgsDevoid sig rt g kos ws lr wg ads cs)
completeNDevoid sig rt g (CoMultMul c1 c2) ws lr wg (DCMultMul ad1 ad2) (CMultMul d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 q1 q2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
                Zero
                [UNom (eraseTy p1), UNom (eraseTy q1)]
                [UNom (eraseTy p2), UNom (eraseTy q2)]
                ( ACons2
                    (joinNomNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                    (ACons2 (joinNomNom (completeNDevoid sig rt g c2 ws lr wg ad2 d2)) ANil2)
                )
completeNDevoid sig rt g (CoSelMult co) ws lr wg (DCSelMult ad) (CSelMult v1 v2 c) = case coEnds sig g co c of
    Is2 u1 u2 -> case funJoinsNom u1 u2 v1 v2 (completeNDevoid sig rt g co ws lr wg ad c) of
        FunJoins _ _ jpi _ _ _ _ -> jpi
completeNDevoid sig rt g (CoSelMultR rco) ws lr wg (DCSelMultR ad) (CSelMultR v1 v2 r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case funJoinsRep sig rt u1 u2 v1 v2 (completeRDevoid sig rt g rco ws lr wg ad r) of
        FunJoins _ _ jpi _ _ _ _ -> jpi
completeNDevoid sig rt g (CoArr tm m cpi c1 c2) ws lr wg (DCArr adpi ad1 ad2) (CArr _ dpi _ _ d1 (RuntimeType _ ka1) (RuntimeType _ ka2) d2 (RuntimeType _ kb1) (RuntimeType _ kb2)) = case coEnds sig g cpi dpi of
    Is2 p1 p2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig g c2 d2 of
            Is2 b1 b2 -> case kindOfD sig g a1 ka1 of
                Is (KTy KClassSort h1a) -> case kindOfD sig g a2 ka2 of
                    Is (KTy KClassSort h2a) -> case kindOfD sig g b1 kb1 of
                        Is (KTy KClassSort h1b) -> case kindOfD sig g b2 kb2 of
                            Is (KTy KClassSort h2b) ->
                                let jh1 = unJoinNomKTySort h1a h2a (completeCoKindDevoid sig rt g c1 ws lr wg ad1 d1 (relWkKind g ka1) (relWkKind g ka2))
                                    jh2 = unJoinNomKTySort h1b h2b (completeCoKindDevoid sig rt g c2 ws lr wg ad2 d2 (relWkKind g kb1) (relWkKind g kb2))
                                 in joinFunNom
                                        tm
                                        VisibleClass
                                        (eraseTy m)
                                        (eraseTy m)
                                        (eraseTy p1)
                                        (eraseTy p2)
                                        (eraseTy h1a)
                                        (eraseTy h1b)
                                        (eraseTy h2a)
                                        (eraseTy h2b)
                                        (eraseTy a1)
                                        (eraseTy a2)
                                        (shiftU Zero (eraseTy b1))
                                        (shiftU Zero (eraseTy b2))
                                        joinNomRefl
                                        (completeNDevoid sig rt g cpi ws lr wg adpi dpi)
                                        jh1
                                        jh2
                                        (completeNDevoid sig rt g c1 ws lr wg ad1 d1)
                                        (joinNomShift Zero (eraseTy b1) (eraseTy b2) (completeNDevoid sig rt g c2 ws lr wg ad2 d2))
completeNDevoid sig rt g (CoAllD tm cm kco cb) ws lr wg (DCAllD adm adk adb) (CAllD _ dm _ _ dk wk1 _ _ _ db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 b1 b2 -> case eraseAdjustAllBody k1 kco b2 of
                Refl ->
                    joinNomNode
                        (Succ (Succ Zero))
                        (termModeTag tm)
                        [UNom (eraseTy mf1), eraseKind k1, UBind (eraseTy b1)]
                        [UNom (eraseTy mf2), eraseKind k2, UBind (eraseTy b2)]
                        ( ACons2
                            (joinNomNom (completeNDevoid sig rt g cm ws lr wg adm dm))
                            ( ACons2
                                (completeKCoDevoid sig rt g kco ws lr wg adk dk)
                                (ACons2 (joinNomBind (completeNDevoid sig rt (EType k1 : g) cb ws lr (ExtendCtx (TypeEntry wk1) wg) adb db)) ANil2)
                            )
                        )
completeNDevoid sig rt g (CoAll tm m k co) ws lr wg (DCAll ad) (CAll _ wk _ _ d) = case coEnds sig (EType k : g) co d of
    Is2 b1 b2 ->
        joinNomNode
            (Succ (Succ Zero))
            (termModeTag tm)
            [UNom (eraseTy m), eraseKind k, UBind (eraseTy b1)]
            [UNom (eraseTy m), eraseKind k, UBind (eraseTy b2)]
            (ACons2 joinNomRefl (ACons2 joinNomRefl (ACons2 (joinNomBind (completeNDevoid sig rt (EType k : g) co ws lr (ExtendCtx (TypeEntry wk) wg) ad d)) ANil2)))
completeNDevoid sig rt g (CoExists flag co) ws lr wg (DCExists ad) (CExists d _ _) = case coEnds sig g co d of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 ->
                case nodeJoinNom [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)] [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)] (completeNDevoid sig rt g co ws lr wg ad d) of
                    NodeJoinNom (ACons2 _ args) -> joinNomNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (existsFlagTag flag) [eraseKind k1, UBind (eraseTy b1)] [eraseKind k2, UBind (eraseTy b2)] args
completeNDevoid sig rt g (CoPi tm vl vr mp a co) ws lr wg (DCPi ad) (CPi sameVis _ ka _ _ d) = case coEnds sig (ERet a : g) co d of
    Is2 b1 b2 -> case eraseMkRetFun tm vl mp a b1 of
        Refl -> case eraseMkRetFun tm vr mp a b2 of
            Refl ->
                case sameVisClass sameVis of
                    Refl ->
                        joinFunNom
                            tm
                            (retClass vl)
                            (UCon Zero (Succ Zero) [])
                            (UCon Zero (Succ Zero) [])
                            (eraseTy mp)
                            (eraseTy mp)
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                            (eraseTy a)
                            (eraseTy a)
                            (eraseTy b1)
                            (eraseTy b2)
                            joinNomRefl
                            joinNomRefl
                            joinNomRefl
                            joinNomRefl
                            joinNomRefl
                            (completeNDevoid sig rt (ERet a : g) co ws lr (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) ad d)
completeNDevoid sig rt g (CoPiD tm vl vr cpi c1 c2) ws lr wg (DCPiD adpi ad1 ad2) (CPiD sameVis dpi _ _ d1 ka1 _ _ _ d2) = case coEnds sig g cpi dpi of
    Is2 p1 p2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 ->
                let arg = ECast (EVar Zero) (CoSym (shiftCo Zero c1))
                 in case eraseMkRetFun tm vl p1 a1 b1 of
                        Refl -> case eraseMkRetFun tm vr p2 a2 (instTm (shiftTy (Succ Zero) b2) arg) of
                            Refl -> case eraseInstTm (shiftTy (Succ Zero) b2) arg of
                                Refl -> case eraseShiftTy (Succ Zero) b2 of
                                    Refl -> case substSelfShiftU Zero (eraseTy b2) of
                                        Refl ->
                                            case sameVisClass sameVis of
                                                Refl ->
                                                    joinFunNom
                                                        tm
                                                        (retClass vl)
                                                        (UCon Zero (Succ Zero) [])
                                                        (UCon Zero (Succ Zero) [])
                                                        (eraseTy p1)
                                                        (eraseTy p2)
                                                        (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                        (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                        (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                        (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                        (eraseTy a1)
                                                        (eraseTy a2)
                                                        (eraseTy b1)
                                                        (eraseTy b2)
                                                        joinNomRefl
                                                        (completeNDevoid sig rt g cpi ws lr wg adpi dpi)
                                                        joinNomRefl
                                                        joinNomRefl
                                                        (completeNDevoid sig rt g c1 ws lr wg ad1 d1)
                                                        (completeNDevoid sig rt (ERet a1 : g) c2 ws lr (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) ad2 d2)
completeNDevoid sig rt g (CoCoArr e1 e2 b) ws lr wg (DCCoArr ad1 ad2 adb) (CCoArr kt1 ks1 kt2 ks2 _ kb2 d1 d2 db adZero) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) b db of
            Is2 b1 b2 -> case kindOfD sig g t1 kt1 of
                Is k1 -> case kindOfD sig g s1 ks1 of
                    Is k1' -> case kindOfD sig g t2 kt2 of
                        Is k2 -> case kindOfD sig g s2 ks2 of
                            Is k2' ->
                                let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                                    adb' = devoidUnion (True : []) (False : coerMask g) b adZero adb
                                    jk1 = completeCoKindDevoid sig rt g e1 ws lr wg ad1 d1 (relWkKind g kt1) (relWkKind g kt2)
                                    jk2 = completeCoKindDevoid sig rt g e2 ws lr wg ad2 d2 (relWkKind g ks1) (relWkKind g ks2)
                                 in case eraseInstCo (shiftTy (Succ Zero) b2) eta of
                                        Refl -> case eraseShiftTy (Succ Zero) b2 of
                                            Refl -> case coerUnusedKind @_ @_ @_ @(nthU [] Zero) sig Zero CAHere kb2 of
                                                Refl ->
                                                    joinNomNode
                                                        (Succ (Succ (Succ (Succ Zero))))
                                                        Zero
                                                        [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy s1), UBind (eraseTy b1)]
                                                        [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy t2), UNom (eraseTy s2), UBind (eraseTy b2)]
                                                        ( ACons2
                                                            (joinNomNom jk1)
                                                            ( ACons2
                                                                (joinNomNom jk2)
                                                                ( ACons2
                                                                    (joinNomNom (completeNDevoid sig rt g e1 ws lr wg ad1 d1))
                                                                    ( ACons2
                                                                        (joinNomNom (completeNDevoid sig rt g e2 ws lr wg ad2 d2))
                                                                        ( ACons2
                                                                            (joinNomBind (completeNDevoid sig rt (ECoer t1 s1 : g) b ws lr (ExtendCtx (NomEntry kt1 ks1) wg) adb' db))
                                                                            ANil2
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
completeNDevoid sig rt g (CoPiDom co) ws lr wg (DCPiDom ad) (CPiDom c) = case coEnds sig g co c of
    Is2 u1 u2 -> case funJoinsNom u1 u2 RetainedFun RetainedFun (completeNDevoid sig rt g co ws lr wg ad c) of
        FunJoins _ _ _ _ _ ja _ -> ja
completeNDevoid sig rt g (CoDom co) ws lr wg (DCDom ad) (CDom v1 v2 c) = case coEnds sig g co c of
    Is2 u1 u2 -> case funJoinsNom u1 u2 v1 v2 (completeNDevoid sig rt g co ws lr wg ad c) of
        FunJoins _ _ _ _ _ ja _ -> ja
completeNDevoid sig rt g (CoCod co) ws lr wg (DCCod ad) (CCod c) = case coEnds sig g co c of
    Is2 (TArr tm1 m1 p1 h1a h2a a1 b1) (TArr tm2 m2 p2 h1b h2b a2 b2) -> case funJoinsNom (TArr tm1 m1 p1 h1a h2a a1 b1) (TArr tm2 m2 p2 h1b h2b a2 b2) OrdinaryFun OrdinaryFun (completeNDevoid sig rt g co ws lr wg ad c) of
        FunJoins _ _ _ _ _ _ jb -> case eraseShiftTy Zero b1 of
            Refl -> case eraseShiftTy Zero b2 of
                Refl -> case substShiftU Zero (UVar Zero) (eraseTy b1) of
                    Refl -> case substShiftU Zero (UVar Zero) (eraseTy b2) of
                        Refl -> joinNomSubst Zero (UVar Zero) (shiftU Zero (eraseTy b1)) (shiftU Zero (eraseTy b2)) jb
completeNDevoid sig rt g (CoInst co arg) ws lr wg (DCInst ad adarg) (CInst d darg _ _) = case coEnds sig g co d of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 -> case coEnds sig g arg darg of
                Is2 t1 t2 ->
                    case nodeJoinNom [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)] [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)] (completeNDevoid sig rt g co ws lr wg ad d) of
                        NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jb _))) -> case eraseInstTy b1 t1 of
                            Refl -> case eraseInstTy b2 t2 of
                                Refl -> joinNomSubst2 Zero (eraseTy t1) (eraseTy t2) (eraseTy b1) (eraseTy b2) (completeNDevoid sig rt g arg ws lr wg adarg darg) (bindJoinNom jb)
completeNDevoid sig rt g (CoInstR co arg) ws lr wg (DCInstR ad adarg) (CInstR d darg _ _) = case coEnds sig g co d of
    Is2 u1 u2 -> case funJoinsNom u1 u2 RetainedFun RetainedFun (completeNDevoid sig rt g co ws lr wg ad d) of
        FunJoins (Is b1) (Is b2) _ _ _ _ jb -> case coEnds sig g arg darg of
            Is2 t1 t2 -> case eraseInstTy b1 t1 of
                Refl -> case eraseInstTy b2 t2 of
                    Refl -> joinNomSubst2 Zero (eraseTy t1) (eraseTy t2) (eraseTy b1) (eraseTy b2) (completeNDevoid sig rt g arg ws lr wg adarg darg) jb
completeNDevoid sig rt g (CoCoInst co c1 c2) ws lr wg (DCCoInst ad _ _) (CCoInst d _ _) = case coEnds sig g co d of
    Is2 u1 u2 -> case coArrFullParts (Is u1) of
        CoArrFullParts k1 k1' t1 t2 b1 -> case coArrFullParts (Is u2) of
            CoArrFullParts k2 k2' v1 v2 b2 ->
                case nodeJoinNom [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)] [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)] (completeNDevoid sig rt g co ws lr wg ad d) of
                    NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 jb _))))) -> case eraseInstCo b1 c1 of
                        Refl -> case eraseInstCo b2 c2 of
                            Refl -> joinNomSubst Zero (nthU [] Zero) (eraseTy b1) (eraseTy b2) (bindJoinNom jb)
completeNDevoid _ _ _ (CoGReflFun _ _) _ _ _ _ (CGReflFun _) = joinNomRefl
completeNDevoid _ _ _ (CoGRefl t _) _ _ _ _ (CGRefl _ _ _) = case eraseUnreflect t of
    Refl -> joinNomRefl
completeNDevoid sig rt g (CoFieldR j _ xs kos es rco) ws lr wg (DCFieldR _ adrco) (CFieldR r eq1 eq2 ld lc slK _ sa slotsOk eqL eqR) =
    completeFieldNomDevoid sig rt g j xs kos es rco ws lr wg adrco r eq1 eq2 ld lc slK sa slotsOk eqL eqR
completeNDevoid sig rt g (CoCoArrL rco) ws lr wg (DCCoArrL adrco) (CCoArrL r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case coArrFullParts (Is u1) of
        CoArrFullParts k1 k1' t1 t2 b1 -> case coArrFullParts (Is u2) of
            CoArrFullParts k2 k2' v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                    [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg adrco r) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 j1 _))) -> nomJoinFromRep j1
completeNDevoid sig rt g (CoCoArrR rco) ws lr wg (DCCoArrR adrco) (CCoArrR r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case coArrFullParts (Is u1) of
        CoArrFullParts k1 k1' t1 t2 b1 -> case coArrFullParts (Is u2) of
            CoArrFullParts k2 k2' v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                    [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg adrco r) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 j2 _)))) -> nomJoinFromRep j2
completeNDevoid sig rt g (CoKindDom kco) ws lr wg (DCKindDom adk) (CKindDom dk) = case kcoEnds sig g kco dk of
    Is2 (KTy (KClassVal h1) a1) (KTy (KClassVal h2) a2) ->
        unJoinNomKTyVal h1 h2 a1 a2 (completeKCoDevoid sig rt g kco ws lr wg adk dk)
completeNDevoid sig rt g (CoKindDom kco) ws lr wg (DCKindDom adk) (CKindDomSort dk) = case kcoEnds sig g kco dk of
    Is2 (KTy KClassSort h1) (KTy KClassSort h2) ->
        unJoinNomKTySort h1 h2 (completeKCoDevoid sig rt g kco ws lr wg adk dk)
completeNDevoid sig rt g (CoLam _ _ ca cb) ws lr wg (DCLam _ adb) (CLam _ da icr1 _ ka1 _ db _ _ _ _ _ _) = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case eraseAdjustLamBody ca (unreflect u2) of
            Refl -> case eraseUnreflect u1 of
                Refl -> case eraseUnreflect u2 of
                    Refl -> joinNomLam (completeNDevoid sig rt (ETerm a1 : g) cb ws lr (ExtendCtx (TermEntry (SomeRuntimeType (RuntimeType (isConcreteRepKind icr1) ka1))) wg) adb db)
completeNDevoid sig rt g (CoLamR _ _ _ _ ca cb) ws lr wg (DCLamR _ adb) (CLamR _ _ da ka1 _ db _ _ _ _) = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ERet a1 : g) cb db of
        Is2 u1 u2 -> case eraseAdjustLamBody ca (unreflect u2) of
            Refl -> case eraseUnreflect u1 of
                Refl -> case eraseUnreflect u2 of
                    Refl -> joinNomLam (completeNDevoid sig rt (ERet a1 : g) cb ws lr (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) adb db)
completeNDevoid sig rt g (CoTLam _ kco cb) ws lr wg (DCTLam _ adb) (CTLam _ dk wk1 _ db _ _ _ _) = case kcoEnds sig g kco dk of
    Is2 k1 _ -> case coEnds sig (EType k1 : g) cb db of
        Is2 u1 u2 -> case eraseAdjustTLamBody k1 kco (unreflect u2) of
            Refl -> case eraseUnreflect u1 of
                Refl -> case eraseUnreflect u2 of
                    Refl -> joinNomLam (completeNDevoid sig rt (EType k1 : g) cb ws lr (ExtendCtx (TypeEntry wk1) wg) adb db)
completeNDevoid sig rt g (CoCoLam e1 e2 cb) ws lr wg (DCCoLam _ _ adb) (CCoLam kt1 ks1 _ _ d1 d2 db adZero _ _ _ du2) = case coEnds sig g e1 d1 of
    Is2 t1 _ -> case coEnds sig g e2 d2 of
        Is2 s1 _ -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 u1 u2 ->
                let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                    adb' = devoidUnion (True : []) (False : coerMask g) cb adZero adb
                 in case eraseInstCoE (shiftE (Succ Zero) (unreflect u2)) eta of
                        Refl -> case eraseShiftE (Succ Zero) (unreflect u2) of
                            Refl -> case coerUnusedTy @_ @_ @_ @_ @(nthU [] Zero) sig Zero CAHere du2 of
                                Refl -> case eraseUnreflect u1 of
                                    Refl -> case eraseUnreflect u2 of
                                        Refl -> joinNomLam (completeNDevoid sig rt (ECoer t1 s1 : g) cb ws lr (ExtendCtx (NomEntry kt1 ks1) wg) adb' db)
completeNDevoid sig rt g (CoFix ca cb) ws lr wg (DCFix _ adb) (CFix da ka1 _ db _ _) = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case eraseAdjustFixBody ca (unreflect u2) of
            Refl -> case eraseUnreflect u1 of
                Refl -> case eraseUnreflect u2 of
                    Refl -> joinNomFix (completeNDevoid sig rt (ETerm a1 : g) cb ws lr (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka1))) wg) adb db)
completeNDevoid sig rt g (CoLet _ ca ce cb) ws lr wg (DCLet _ ade adb) (CLet _ da ka1 _ de _ _ db _ _ _ _ _ _) = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig g ce de of
        Is2 v1 v2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 u2 -> case eraseAdjustLamBody ca (unreflect u2) of
                Refl -> case eraseUnreflect v1 of
                    Refl -> case eraseUnreflect v2 of
                        Refl -> case eraseUnreflect u1 of
                            Refl -> case eraseUnreflect u2 of
                                Refl ->
                                    joinNomApp
                                        (ULam (eraseTy u1))
                                        (ULam (eraseTy u2))
                                        (eraseTy v1)
                                        (eraseTy v2)
                                        (joinNomLam (completeNDevoid sig rt (ETerm a1 : g) cb ws lr (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka1))) wg) adb db))
                                        (completeNDevoid sig rt g ce ws lr wg ade de)
completeNDevoid _ _ _ (CoAbsurd _ _ _) _ _ _ _ (CAbsurd _ _ _ _ _ _ _) = joinNomRefl
completeNDevoid sig rt g (CoTypeHead s cr) ws lr wg (DCTypeHead ad) (CTypeHead dr _ _) = case coEnds sig g cr dr of
    Is2 r1 r2 ->
        joinNomNode
            (Succ (Succ (Succ Zero)))
            (Succ (sortTag s))
            [UNom (eraseTy r1)]
            [UNom (eraseTy r2)]
            (ACons2 (joinNomNom (completeNDevoid sig rt g cr ws lr wg ad dr)) ANil2)
completeNDevoid sig rt g (CoTypeHeadRep co) ws lr wg (DCTypeHeadRep ad) (CTypeHeadRep d) = case coEnds sig g co d of
    Is2 (TTypeHead _ r1) (TTypeHead _ r2) ->
        case nodeJoinNom [UNom (eraseTy r1)] [UNom (eraseTy r2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 jr _) -> nomJoinNom jr
completeNDevoid sig rt g (CoRepBoxed cl) ws lr wg (DCRepBoxed ad) (CRepBoxed dl _ _) = case coEnds sig g cl dl of
    Is2 l1 l2 ->
        joinNomNode
            (Succ (Succ (Succ Zero)))
            (Succ (Succ (Succ Zero)))
            [UNom (eraseTy l1)]
            [UNom (eraseTy l2)]
            (ACons2 (joinNomNom (completeNDevoid sig rt g cl ws lr wg ad dl)) ANil2)
completeNDevoid sig rt g (CoRepBoxedLev co) ws lr wg (DCRepBoxedLev ad) (CRepBoxedLev d) = case coEnds sig g co d of
    Is2 (TRepBoxed l1) (TRepBoxed l2) ->
        case nodeJoinNom [UNom (eraseTy l1)] [UNom (eraseTy l2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 jl _) -> nomJoinNom jl
completeNDevoid sig rt g (CoRepTuple cs) ws lr wg (DCRepTuple ads) (CRepTuple dcs _ _) = case coEndsArgs sig g cs dcs of
    Is2 rs1 rs2 ->
        joinNomNode
            (Succ (Succ (Succ Zero)))
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
            (eraseNomTys rs1)
            (eraseNomTys rs2)
            (completeNNomArgsDevoid sig rt g cs ws lr wg ads dcs)
completeNDevoid sig rt g (CoRepTupleNth k co) ws lr wg (DCRepTupleNth ad) (CRepTupleNth d l1 l2) = case coEnds sig g co d of
    Is2 (TRepTuple rs1) (TRepTuple rs2) ->
        case nodeJoinNom (eraseNomTys rs1) (eraseNomTys rs2) (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom ja -> case lookupEraseNom l1 of
                Refl -> case lookupEraseNom l2 of
                    Refl -> nomJoinNom (joinNomNth ja k)
completeNDevoid sig rt g (CoRepSum cs) ws lr wg (DCRepSum ads) (CRepSum dcs _ _) = case coEndsArgs sig g cs dcs of
    Is2 rs1 rs2 ->
        joinNomNode
            (Succ (Succ (Succ Zero)))
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            (eraseNomTys rs1)
            (eraseNomTys rs2)
            (completeNNomArgsDevoid sig rt g cs ws lr wg ads dcs)
completeNDevoid sig rt g (CoRepSumNth k co) ws lr wg (DCRepSumNth ad) (CRepSumNth d l1 l2) = case coEnds sig g co d of
    Is2 (TRepSum rs1) (TRepSum rs2) ->
        case nodeJoinNom (eraseNomTys rs1) (eraseNomTys rs2) (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom ja -> case lookupEraseNom l1 of
                Refl -> case lookupEraseNom l2 of
                    Refl -> nomJoinNom (joinNomNth ja k)
completeNDevoid sig rt g (CoStatePrim cs) ws lr wg (DCStatePrim ad) (CStatePrim ds _ _) = case coEnds sig g cs ds of
    Is2 s1 s2 ->
        joinNomNode
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))
            Zero
            [UNom (eraseTy s1)]
            [UNom (eraseTy s2)]
            (ACons2 (joinNomNom (completeNDevoid sig rt g cs ws lr wg ad ds)) ANil2)
completeNDevoid sig rt g (CoStatePrimDom co) ws lr wg (DCStatePrimDom ad) (CStatePrimDom d) = case coEnds sig g co d of
    Is2 (TStatePrim s1) (TStatePrim s2) ->
        case nodeJoinNom [UNom (eraseTy s1)] [UNom (eraseTy s2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 js _) -> nomJoinNom js
completeNDevoid sig rt g (CoUTuple crs cts) ws lr wg (DCUTuple adrs adts) (CUTuple drs dts _ _) = case coEndsArgs sig g crs drs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dts of
        Is2 ts1 ts2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))
                Zero
                [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs1))
                , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts1)
                ]
                [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs2))
                , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts2)
                ]
                ( ACons2
                    ( joinNomNom
                        ( joinNomNode
                            (Succ (Succ (Succ Zero)))
                            (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                            (eraseTys rs1)
                            (eraseTys rs2)
                            (completeNArgsDevoid sig rt g crs ws lr wg adrs drs)
                        )
                    )
                    ( ACons2
                        ( joinNomNode
                            (Succ (Succ (Succ Zero)))
                            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                            (eraseTys ts1)
                            (eraseTys ts2)
                            (completeNArgsDevoid sig rt g cts ws lr wg adts dts)
                        )
                        ANil2
                    )
                )
completeNDevoid sig rt g (CoUTupleRepNth k co) ws lr wg (DCUTupleRepNth ad) (CUTupleRepNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        case nodeJoinNom
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts2)
            ]
            (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 jr _) ->
                case nodeJoinNom (eraseTys rs1) (eraseTys rs2) (nomJoinNom jr) of
                    NodeJoinNom ja -> case lookupErase l1 of
                        Refl -> case lookupErase l2 of
                            Refl -> joinNomNth ja k
completeNDevoid sig rt g (CoUTupleElemNth k co) ws lr wg (DCUTupleElemNth ad) (CUTupleElemNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        case nodeJoinNom
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts2)
            ]
            (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 _ (ACons2 jt _)) ->
                case nodeJoinNom (eraseTys ts1) (eraseTys ts2) jt of
                    NodeJoinNom ja -> case lookupErase l1 of
                        Refl -> case lookupErase l2 of
                            Refl -> joinNomNth ja k
completeNDevoid sig rt g (CoUSum crs cts) ws lr wg (DCUSum adrs adts) (CUSum drs dts _ _) = case coEndsArgs sig g crs drs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dts of
        Is2 ts1 ts2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))
                Zero
                [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs1))
                , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts1)
                ]
                [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs2))
                , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts2)
                ]
                ( ACons2
                    ( joinNomNom
                        ( joinNomNode
                            (Succ (Succ (Succ Zero)))
                            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                            (eraseTys rs1)
                            (eraseTys rs2)
                            (completeNArgsDevoid sig rt g crs ws lr wg adrs drs)
                        )
                    )
                    ( ACons2
                        ( joinNomNode
                            (Succ (Succ (Succ Zero)))
                            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                            (eraseTys ts1)
                            (eraseTys ts2)
                            (completeNArgsDevoid sig rt g cts ws lr wg adts dts)
                        )
                        ANil2
                    )
                )
completeNDevoid sig rt g (CoUSumRepNth k co) ws lr wg (DCUSumRepNth ad) (CUSumRepNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        case nodeJoinNom
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts2)
            ]
            (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 jr _) ->
                case nodeJoinNom (eraseTys rs1) (eraseTys rs2) (nomJoinNom jr) of
                    NodeJoinNom ja -> case lookupErase l1 of
                        Refl -> case lookupErase l2 of
                            Refl -> joinNomNth ja k
completeNDevoid sig rt g (CoUSumElemNth k co) ws lr wg (DCUSumElemNth ad) (CUSumElemNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        case nodeJoinNom
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts2)
            ]
            (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 _ (ACons2 jt _)) ->
                case nodeJoinNom (eraseTys ts1) (eraseTys ts2) jt of
                    NodeJoinNom ja -> case lookupErase l1 of
                        Refl -> case lookupErase l2 of
                            Refl -> joinNomNth ja k
completeNDevoid sig rt g (CoSizeUp co) ws lr wg (DCSizeUp ad) (CSizeUp d _ _) = case coEnds sig g co d of
    Is2 i1 i2 ->
        joinNomNode
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
            Zero
            [UNom (eraseTy i1)]
            [UNom (eraseTy i2)]
            (ACons2 (joinNomNom (completeNDevoid sig rt g co ws lr wg ad d)) ANil2)
completeNDevoid sig rt g (CoSizeUpDom co) ws lr wg (DCSizeUpDom ad) (CSizeUpDom d) = case coEnds sig g co d of
    Is2 (TSizeUp i1) (TSizeUp i2) ->
        case nodeJoinNom [UNom (eraseTy i1)] [UNom (eraseTy i2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 ji _) -> nomJoinNom ji
completeNDevoid sig rt g (CoSizeMax c1 c2) ws lr wg (DCSizeMax ad1 ad2) (CSizeMax d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
                Zero
                [UNom (eraseTy i1), UNom (eraseTy j1)]
                [UNom (eraseTy i2), UNom (eraseTy j2)]
                ( ACons2
                    (joinNomNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                    (ACons2 (joinNomNom (completeNDevoid sig rt g c2 ws lr wg ad2 d2)) ANil2)
                )
completeNDevoid sig rt g (CoSizeFin co) ws lr wg (DCSizeFin ad) (CSizeFin d _ _) = case coEnds sig g co d of
    Is2 i1 i2 ->
        joinNomNode
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
            Zero
            [UNom (eraseTy i1)]
            [UNom (eraseTy i2)]
            (ACons2 (joinNomNom (completeNDevoid sig rt g co ws lr wg ad d)) ANil2)
completeNDevoid sig rt g (CoSizeFinDom co) ws lr wg (DCSizeFinDom ad) (CSizeFinDom d) = case coEnds sig g co d of
    Is2 (TSizeFin i1) (TSizeFin i2) ->
        case nodeJoinNom [UNom (eraseTy i1)] [UNom (eraseTy i2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 ji _) -> nomJoinNom ji
completeNDevoid sig rt g (CoSizeLt s c1 c2) ws lr wg (DCSizeLt ad1 ad2) (CSizeLt d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))
                (sizeSortTag s)
                [UNom (eraseTy i1), UNom (eraseTy j1)]
                [UNom (eraseTy i2), UNom (eraseTy j2)]
                ( ACons2
                    (joinNomNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                    (ACons2 (joinNomNom (completeNDevoid sig rt g c2 ws lr wg ad2 d2)) ANil2)
                )
completeNDevoid sig rt g (CoSizeLe s c1 c2) ws lr wg (DCSizeLe ad1 ad2) (CSizeLe d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))
                (sizeSortTag s)
                [UNom (eraseTy i1), UNom (eraseTy j1)]
                [UNom (eraseTy i2), UNom (eraseTy j2)]
                ( ACons2
                    (joinNomNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                    (ACons2 (joinNomNom (completeNDevoid sig rt g c2 ws lr wg ad2 d2)) ANil2)
                )
completeNDevoid sig rt g (CoSizeOrdL co) ws lr wg (DCSizeOrdL ad) (CSizeOrdLtL d) = case coEnds sig g co d of
    Is2 (TSizeLt _ i1 j1) (TSizeLt _ i2 j2) ->
        case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 ji _) -> nomJoinNom ji
completeNDevoid sig rt g (CoSizeOrdL co) ws lr wg (DCSizeOrdL ad) (CSizeOrdLeL d) = case coEnds sig g co d of
    Is2 (TSizeLe _ i1 j1) (TSizeLe _ i2 j2) ->
        case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 ji _) -> nomJoinNom ji
completeNDevoid sig rt g (CoSizeOrdR co) ws lr wg (DCSizeOrdR ad) (CSizeOrdLtR d) = case coEnds sig g co d of
    Is2 (TSizeLt _ i1 j1) (TSizeLt _ i2 j2) ->
        case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 _ (ACons2 jj _)) -> nomJoinNom jj
completeNDevoid sig rt g (CoSizeOrdR co) ws lr wg (DCSizeOrdR ad) (CSizeOrdLeR d) = case coEnds sig g co d of
    Is2 (TSizeLe _ i1 j1) (TSizeLe _ i2 j2) ->
        case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 _ (ACons2 jj _)) -> nomJoinNom jj
completeNDevoid sig rt g (CoSizeSub c1 c2) ws lr wg (DCSizeSub ad1 ad2) (CSizeSub d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))
                Zero
                [UNom (eraseTy a1), UNom (eraseTy b1)]
                [UNom (eraseTy a2), UNom (eraseTy b2)]
                ( ACons2
                    (joinNomNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                    (ACons2 (joinNomNom (completeNDevoid sig rt g c2 ws lr wg ad2 d2)) ANil2)
                )
completeNDevoid sig rt g (CoSizeSubL co) ws lr wg (DCSizeSubL ad) (CSizeSubL d) = case coEnds sig g co d of
    Is2 (TSizeSub a1 b1) (TSizeSub a2 b2) ->
        case nodeJoinNom [UNom (eraseTy a1), UNom (eraseTy b1)] [UNom (eraseTy a2), UNom (eraseTy b2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 ja _) -> nomJoinNom ja
completeNDevoid sig rt g (CoSizeSubR co) ws lr wg (DCSizeSubR ad) (CSizeSubR d) = case coEnds sig g co d of
    Is2 (TSizeSub a1 b1) (TSizeSub a2 b2) ->
        case nodeJoinNom [UNom (eraseTy a1), UNom (eraseTy b1)] [UNom (eraseTy a2), UNom (eraseTy b2)] (completeNDevoid sig rt g co ws lr wg ad d) of
            NodeJoinNom (ACons2 _ (ACons2 jb _)) -> nomJoinNom jb
completeNDevoid sig rt g (CoDelayed s c1 c2) ws lr wg (DCDelayed ad1 ad2) (CDelayed d1 d2 _ _ _ _ kf1 kf2) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 f1 f2 -> case kindOfD sig g f1 kf1 of
            Is (KFun mf1 _ _) -> case kindOfD sig g f2 kf2 of
                Is (KFun mf2 _ _) ->
                    case nodeJoinNom
                        [UNom (eraseTy mf1), eraseKind (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize), UBind (eraseKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))]
                        [UNom (eraseTy mf2), eraseKind (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize), UBind (eraseKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))]
                        (completeCoKindDevoid sig rt g c2 ws lr wg ad2 d2 (relWkKind g kf1) (relWkKind g kf2)) of
                        NodeJoinNom (ACons2 jmf _) ->
                            joinNomNode
                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))
                                (sizeSortTag s)
                                [UNom (eraseTy mf1), UNom (eraseTy i1), UNom (eraseTy f1)]
                                [UNom (eraseTy mf2), UNom (eraseTy i2), UNom (eraseTy f2)]
                                ( ACons2
                                    jmf
                                    ( ACons2
                                        (joinNomNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                                        (ACons2 (joinNomNom (completeNDevoid sig rt g c2 ws lr wg ad2 d2)) ANil2)
                                    )
                                )
completeNDevoid sig rt g (CoDelayedSize rco) ws lr wg (DCDelayedSize ad) (CDelayedSize d) = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case delayedFullParts (Is u1) of
        DelayedFullParts _ mf1 i1 f1 -> case delayedFullParts (Is u2) of
            DelayedFullParts _ mf2 i2 f2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy mf1), UNom (eraseTy i1), UNom (eraseTy f1)]
                    [UNom (eraseTy mf2), UNom (eraseTy i2), UNom (eraseTy f2)]
                    (completeRDevoid sig rt g rco ws lr wg ad d) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 ji _)) -> nomJoinFromRep ji
completeNDevoid sig rt g (CoDelayedFn rco) ws lr wg (DCDelayedFn ad) (CDelayedFn d) = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case delayedFullParts (Is u1) of
        DelayedFullParts _ mf1 i1 f1 -> case delayedFullParts (Is u2) of
            DelayedFullParts _ mf2 i2 f2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy mf1), UNom (eraseTy i1), UNom (eraseTy f1)]
                    [UNom (eraseTy mf2), UNom (eraseTy i2), UNom (eraseTy f2)]
                    (completeRDevoid sig rt g rco ws lr wg ad d) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jf _))) -> nomJoinFromRep jf
completeNDevoid sig rt g (CoSizeArr c1 c2) ws lr wg (DCSizeArr ad1 ad2) (CSizeArr d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 ->
            joinNomNode
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))
                Zero
                [UNom (eraseTy p1), eraseTy b1]
                [UNom (eraseTy p2), eraseTy b2]
                ( ACons2
                    (joinNomNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                    (ACons2 (completeNDevoid sig rt g c2 ws lr wg ad2 d2) ANil2)
                )
completeNDevoid sig rt g (CoSizeArrDom rco) ws lr wg (DCSizeArrDom ad) (CSizeArrDom d) = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case sizeArrParts (Is u1) of
        SizeArrParts p1 b1 -> case sizeArrParts (Is u2) of
            SizeArrParts p2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy p1), eraseTy b1]
                    [UNom (eraseTy p2), eraseTy b2]
                    (completeRDevoid sig rt g rco ws lr wg ad d) of
                    NodeJoinRepSucc (ACons2 jp _) -> nomJoinFromRep jp
completeNDevoid sig rt g (CoSizeArrCod co) ws lr wg (DCSizeArrCod ad) (CSizeArrCod d) = case coEnds sig g co d of
    Is2 u1 u2 -> case sizeArrParts (Is u1) of
        SizeArrParts p1 b1 -> case sizeArrParts (Is u2) of
            SizeArrParts p2 b2 ->
                case nodeJoinNom
                    [UNom (eraseTy p1), eraseTy b1]
                    [UNom (eraseTy p2), eraseTy b2]
                    (completeNDevoid sig rt g co ws lr wg ad d) of
                    NodeJoinNom (ACons2 _ (ACons2 jb _)) -> jb

-- | Completeness for kind coercions almost devoid of every coercion variable in @g@.
completeKCoDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kco :: KCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoidK g kco ->
    KCoHas sig g kco k1 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeKCoDevoid _ _ _ (KCoRefl _) _ _ _ _ (KCRefl _) = joinNomRefl
completeKCoDevoid sig rt g (KCoSym kc) ws lr wg (DKCSym ad) (KCSym d) =
    joinNomSym (completeKCoDevoid sig rt g kc ws lr wg ad d)
completeKCoDevoid sig rt g (KCoTrans kc1 kc2) ws lr wg (DKCTrans ad1 ad2) (KCTrans d1 d2) = case kcoEnds sig g kc1 d1 of
    Is2 _ km ->
        joinNomTrans
            sig
            (eraseKind km)
            (completeKCoDevoid sig rt g kc1 ws lr wg ad1 d1)
            (completeKCoDevoid sig rt g kc2 ws lr wg ad2 d2)
completeKCoDevoid sig rt g (KCoTy co) ws lr wg (DKCTy ad) (KCTy (WfKTy _ ha1) (WfKTy _ ha2) d) = case coEnds sig g co d of
    Is2 a1 a2 -> case kindOfD sig g a1 ha1 of
        Is (KTy KClassSort h1) -> case kindOfD sig g a2 ha2 of
            Is (KTy KClassSort h2) ->
                joinNomKTyVal
                    h1
                    h2
                    a1
                    a2
                    (unJoinNomKTySort h1 h2 (completeCoKindDevoid sig rt g co ws lr wg ad d (relWkKind g ha1) (relWkKind g ha2)))
                    (completeNDevoid sig rt g co ws lr wg ad d)
completeKCoDevoid sig rt g (KCoTy co) ws lr wg (DKCTy ad) (KCTySort _ _ d) = case coEnds sig g co d of
    Is2 h1 h2 -> joinNomKTySort h1 h2 (completeNDevoid sig rt g co ws lr wg ad d)
completeKCoDevoid sig rt g (KCoFunK cm kc1 kc2) ws lr wg (DKCFun adm ad1 ad2) (KCFun _ dm _ _ d1 wk1a _ _ _ _ _ d2) = case coEnds sig g cm dm of
    Is2 m1 m2 -> case kcoEnds sig g kc1 d1 of
        Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 d2 of
            Is2 k1b k2b -> case eraseAdjustFunKind k1a kc1 k2b of
                Refl ->
                    joinNomNode
                        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                        (Succ (Succ Zero))
                        [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)]
                        [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)]
                        ( ACons2
                            (joinNomNom (completeNDevoid sig rt g cm ws lr wg adm dm))
                            ( ACons2
                                (completeKCoDevoid sig rt g kc1 ws lr wg ad1 d1)
                                (ACons2 (joinNomBind (completeKCoDevoid sig rt (EType k1a : g) kc2 ws lr (ExtendCtx (TypeEntry wk1a) wg) ad2 d2)) ANil2)
                            )
                        )
completeKCoDevoid sig rt g (KCoCoFun e1 e2 kc) ws lr wg (DKCCoFun ad1 ad2 adk) (KCCoFun kt1 ks1 _ _ _ wkb2 _ _ d1 d2 dk adZero) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case kcoEnds sig (ECoer t1 s1 : g) kc dk of
            Is2 kb1 kb2 ->
                let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                    adk' = devoidKUnion (True : []) (False : coerMask g) kc adZero adk
                 in case eraseInstKindCo (shiftKind (Succ Zero) kb2) eta of
                        Refl -> case eraseShiftKind (Succ Zero) kb2 of
                            Refl -> case coerUnusedWfKind @_ @_ @(nthU [] Zero) sig Zero CAHere wkb2 of
                                Refl ->
                                    joinNomNode
                                        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                                        (Succ (Succ (Succ Zero)))
                                        [UNom (eraseTy t1), UNom (eraseTy s1), UBind (eraseKind kb1)]
                                        [UNom (eraseTy t2), UNom (eraseTy s2), UBind (eraseKind kb2)]
                                        ( ACons2
                                            (joinNomNom (completeNDevoid sig rt g e1 ws lr wg ad1 d1))
                                            ( ACons2
                                                (joinNomNom (completeNDevoid sig rt g e2 ws lr wg ad2 d2))
                                                (ACons2 (joinNomBind (completeKCoDevoid sig rt (ECoer t1 s1 : g) kc ws lr (ExtendCtx (NomEntry kt1 ks1) wg) adk' dk)) ANil2)
                                            )
                                        )
completeKCoDevoid sig rt g (KCoAllDom rco) ws lr wg (DKCAllDom adrco) (KCAllDom r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
                    [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg adrco r) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 jk _)) -> kindJoinNomFromRep sig rt k1 k2 jk
completeKCoDevoid sig rt g (KCoKind co) ws lr wg (DKCKind ad) (KCKind ht1 ht2 _ _ d) =
    completeCoKindDevoid sig rt g co ws lr wg ad d (relWkKind g ht1) (relWkKind g ht2)

-- | Completeness for kind coercions in any well-formed context with no coercion variables.
completeKCo ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kco :: KCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    KCoHas sig g kco k1 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeKCo sig rt g kco ws lr wg nc = completeKCoDevoid sig rt g kco ws lr wg (noCoerDevoidK g nc kco)

-- | Completeness for nominal coercions in any well-formed context with no coercion variables.
completeN ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2)
completeN sig rt g co ws lr wg nc = completeNDevoid sig rt g co ws lr wg (noCoerDevoid g nc co)

-- | 'completeNDevoid' on each coercion of a list.
completeNArgsDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kos :: List Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    DevoidCos (coerMask g) kos ->
    CoArgs sig g kos ts1 ts2 ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2)
completeNArgsDevoid _ _ _ [] _ _ _ DCsNil CoArgsNil = ANil2
completeNArgsDevoid sig rt g (co : kos) ws lr wg (DCsCons ad ads) (CoArgsCons c cs) =
    ACons2 (completeNDevoid sig rt g co ws lr wg ad c) (completeNArgsDevoid sig rt g kos ws lr wg ads cs)

-- | 'completeNDevoid' on each coercion of a list, wrapped in 'UNom'.
completeNNomArgsDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kos :: List Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    DevoidCos (coerMask g) kos ->
    CoArgs sig g kos ts1 ts2 ->
    JoinArgsNom sig (eraseNomTys ts1) (eraseNomTys ts2)
completeNNomArgsDevoid _ _ _ [] _ _ _ DCsNil CoArgsNil = ANil2
completeNNomArgsDevoid sig rt g (co : kos) ws lr wg (DCsCons ad ads) (CoArgsCons c cs) =
    ACons2 (joinNomNom (completeNDevoid sig rt g co ws lr wg ad c)) (completeNNomArgsDevoid sig rt g kos ws lr wg ads cs)

-- | Lookup in 'eraseNomTys' returns the 'UNom'-wrapped erasure.
lookupEraseNom :: Lookup ts k t -> nthU (eraseNomTys ts) k :~: UNom (eraseTy t)
lookupEraseNom LHere = Refl
lookupEraseNom (LThere l) = lookupEraseNom l

-- | Extract element kinding from 'KRepTys'.
krepTysLookup :: KRepTys sig g rs -> Lookup rs k r -> HasKind sig g r (KVal TRuntimeRep)
krepTysLookup KRepTysNil l = case l of {}
krepTysLookup (KRepTysCons kr _) LHere = kr
krepTysLookup (KRepTysCons _ rest) (LThere l) = krepTysLookup rest l

-- | Extract representation kinding from 'KUTupleTys'.
kutupleRepLookup :: KUTupleTys sig g rs ts -> Lookup rs k r -> HasKind sig g r (KVal TRuntimeRep)
kutupleRepLookup KUTupleTysNil l = case l of {}
kutupleRepLookup (KUTupleTysCons kr _ _) LHere = kr
kutupleRepLookup (KUTupleTysCons _ _ rest) (LThere l) = kutupleRepLookup rest l

-- | Element kinding paired with its representation lookup from 'KUTupleTys'.
type KUTupleElemAt :: Sig -> List Entry -> List Ty -> Nat -> Ty -> Type
data KUTupleElemAt sig g rs k t where
    KUTupleElemAt ::
        Is r ->
        Lookup rs k r ->
        HasKind sig g t (KTy KClassSort (TTypeHead SortType r)) ->
        KUTupleElemAt sig g rs k t

-- | Extract element kinding and corresponding representation lookup from 'KUTupleTys'.
kutupleElemLookup ::
    foreach (rs :: List Ty) (ts :: List Ty) ->
    KUTupleTys sig g rs ts ->
    Lookup ts k t ->
    KUTupleElemAt sig g rs k t
kutupleElemLookup [] [] KUTupleTysNil l = case l of {}
kutupleElemLookup (r : _) (_ : _) (KUTupleTysCons _ kt _) LHere = KUTupleElemAt (Is r) LHere kt
kutupleElemLookup (_ : rs) (_ : ts) (KUTupleTysCons _ _ rest) (LThere l) = case kutupleElemLookup rs ts rest l of
    KUTupleElemAt ir lr kt -> KUTupleElemAt ir (LThere lr) kt

-- | Role-sound endpoint-kind completeness along 'WfSlots', 'RoleSlots', 'SlotAt', and 'instSlotAt'.
completeSlotRoleKindEnv ::
    forall k f t1 t2 ka1 ka2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (ps :: List Entry) (rs :: List Role) (slots :: List Slot) (env1 :: List Arg) (env2 :: List Arg) (xs1 :: List Ty) (xs2 :: List Ty) (kos1 :: List RArg) (kos2 :: List RArg) (es1 :: List Expr) (es2 :: List Expr) ->
    sameLenU rs (eraseArgs env1) :~: True ->
    WfSlots sig ps slots ->
    EnvOkM Irrel sig g ps env1 ->
    EnvOkM Irrel sig g ps env2 ->
    SlotsOkM Irrel sig g slots xs1 kos1 es1 env1 ->
    SlotsOkM Irrel sig g slots xs2 kos2 es2 env2 ->
    RoleSlots rt rs slots ->
    SlotAt slots k f RNom ->
    JoinRoleArgs sig rt rs (eraseArgs env1) (eraseArgs env2) ->
    eraseTys xs1 :~: eraseTys xs2 ->
    eraseEs es1 :~: eraseEs es2 ->
    instSlotAt slots k env1 xs1 kos1 es1 :~: Just t1 ->
    instSlotAt slots k env2 xs2 kos2 es2 :~: Just t2 ->
    HasKind sig g t1 ka1 ->
    HasKind sig g t2 ka2 ->
    JoinNom sig (eraseKind ka1) (eraseKind ka2)
completeSlotRoleKindEnv _ _ _ _ _ [] _ _ _ _ _ _ _ _ _ WfSlotsNil _ _ SlotsNil SlotsNil RSNil sa _ _ _ _ _ _ _ = case sa of {}
completeSlotRoleKindEnv sig rt g ps rs (SEx (KTy (KClassVal h) a) : _) env1 env2 _ _ _ _ _ _ sl (WfSlotsEx wk scK _) eok1 eok2 (SlotsEx _ _) (SlotsEx _ _) (RSEx (RKTyVal rh _) _) SAExKHere ja _ _ Refl Refl h1 h2 =
    case (paramsWfKind sig g ps env1 (KTy (KClassVal h) a) eok1 scK wk, paramsWfKind sig g ps env2 (KTy (KClassVal h) a) eok2 scK wk) of
        (WfKTy _ ha1, WfKTy _ ha2) ->
            case (kindUnique h1 ha1, kindUnique h2 ha2) of
                (Refl, Refl) ->
                    joinNomKTySort
                        (substParamsD Zero env1 h)
                        (substParamsD Zero env2 h)
                        (unJRNom (joinRoleSubstParams sig rt rs env1 env2 h RNom sl ja rh))
completeSlotRoleKindEnv _ _ _ _ _ (SEx _ : _) _ _ _ _ _ _ _ _ _ (WfSlotsEx _ _ _) _ _ (SlotsEx _ _) (SlotsEx _ _) _ (SAExArrHere hk) _ _ _ eq1 eq2 h1 h2 =
    case hk of
        HKType Refl -> case (eq1, eq2) of
            (Refl, Refl) -> case (h1, h2) of
                (KAll{}, KAll{}) -> joinNomRefl
        HKFun -> case (eq1, eq2) of
            (Refl, Refl) -> case (h1, h2) of
                (KAll{}, KAll{}) -> joinNomRefl
        HKCoFun -> case (eq1, eq2) of
            (Refl, Refl) -> case (h1, h2) of
                (KAll{}, KAll{}) -> joinNomRefl
completeSlotRoleKindEnv sig rt g ps rs (SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : slots) env1 env2 (x1 : xs1) (x2 : xs2) kos1 kos2 es1 es2 sl (WfSlotsEx _ scK wf) eok1 eok2 (SlotsEx kx1 r1) (SlotsEx kx2 r2) (RSEx _ rrest) (SAExTThere sa) ja Refl eqEs eq1 eq2 h1 h2 =
    completeSlotRoleKindEnv sig rt g (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : ps) (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl wf (EnvType kx1 scK eok1) (EnvType kx2 scK eok2) r1 r2 rrest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2 h1 h2
completeSlotRoleKindEnv sig rt g ps rs (SEx (KTy (KClassVal h) a) : slots) env1 env2 (x1 : xs1) (x2 : xs2) kos1 kos2 es1 es2 sl (WfSlotsEx _ scK wf) eok1 eok2 (SlotsEx kx1 r1) (SlotsEx kx2 r2) (RSEx _ rrest) (SAExKThere sa) ja Refl eqEs eq1 eq2 h1 h2 =
    completeSlotRoleKindEnv sig rt g (EType (KTy (KClassVal h) a) : ps) (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl wf (EnvType kx1 scK eok1) (EnvType kx2 scK eok2) r1 r2 rrest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2 h1 h2
completeSlotRoleKindEnv sig rt g ps rs (SEx k0 : slots) env1 env2 (x1 : xs1) (x2 : xs2) kos1 kos2 es1 es2 sl (WfSlotsEx _ scK wf) eok1 eok2 (SlotsEx kx1 r1) (SlotsEx kx2 r2) (RSEx _ rrest) (SAExArrThere hk sa) ja Refl eqEs eq1 eq2 h1 h2 =
    case hk of
        HKType Refl -> completeSlotRoleKindEnv sig rt g (EType k0 : ps) (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl wf (EnvType kx1 scK eok1) (EnvType kx2 scK eok2) r1 r2 rrest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2 h1 h2
        HKFun -> completeSlotRoleKindEnv sig rt g (EType k0 : ps) (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl wf (EnvType kx1 scK eok1) (EnvType kx2 scK eok2) r1 r2 rrest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2 h1 h2
        HKCoFun -> completeSlotRoleKindEnv sig rt g (EType k0 : ps) (RNom : rs) slots (ArgTy x1 : env1) (ArgTy x2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl wf (EnvType kx1 scK eok1) (EnvType kx2 scK eok2) r1 r2 rrest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2 h1 h2
completeSlotRoleKindEnv sig rt g ps rs (SEq k1 _ (MkEqn l _) : _) env1 env2 _ _ _ _ _ _ sl (WfSlotsEq wrk1 _ kl _ scK1 _ scL _ _) eok1 eok2 (SlotsEq _ _) (SlotsEq _ _) (RSEq rk1 _ _ _ _) SAEqL ja _ _ Refl Refl h1 h2 =
    let hk1 = paramsAnyKindExact sig g ps env1 l k1 eok1 scK1 scL wrk1 kl
        hk2 = paramsAnyKindExact sig g ps env2 l k1 eok2 scK1 scL wrk1 kl
     in case (kindUnique h1 hk1, kindUnique h2 hk2) of
            (Refl, Refl) -> joinRoleSubstParamsKind sig rt rs env1 env2 k1 sl ja rk1
completeSlotRoleKindEnv sig rt g ps rs (SEq _ k2 (MkEqn _ rt0) : _) env1 env2 _ _ _ _ _ _ sl (WfSlotsEq _ wrk2 _ kr _ scK2 _ scR _) eok1 eok2 (SlotsEq _ _) (SlotsEq _ _) (RSEq _ rk2 _ _ _) SAEqR ja _ _ Refl Refl h1 h2 =
    let hk1 = paramsAnyKindExact sig g ps env1 rt0 k2 eok1 scK2 scR wrk2 kr
        hk2 = paramsAnyKindExact sig g ps env2 rt0 k2 eok2 scK2 scR wrk2 kr
     in case (kindUnique h1 hk1, kindUnique h2 hk2) of
            (Refl, Refl) -> joinRoleSubstParamsKind sig rt rs env1 env2 k2 sl ja rk2
completeSlotRoleKindEnv sig rt g ps rs (SEq _ _ (MkEqn l rt0) : slots) env1 env2 xs1 xs2 (RANom c1 : kos1) (RANom c2 : kos2) es1 es2 sl (WfSlotsEq _ _ _ _ _ _ scL scR wf) eok1 eok2 (SlotsEq dc1 r1) (SlotsEq dc2 r2) (RSEq _ _ _ _ rrest) (SAEqThere sa) ja eqXs eqEs eq1 eq2 h1 h2 =
    completeSlotRoleKindEnv sig rt g (ECoer l rt0 : ps) (RNom : rs) slots (ArgCo c1 : env1) (ArgCo c2 : env2) xs1 xs2 kos1 kos2 es1 es2 sl wf (EnvCo (Is c1) dc1 scL scR eok1) (EnvCo (Is c2) dc2 scL scR eok2) r1 r2 rrest sa (JRACons (JRNom joinNomRefl) ja) eqXs eqEs eq1 eq2 h1 h2
completeSlotRoleKindEnv sig rt g ps rs (SEqR _ : slots) env1 env2 xs1 xs2 (_ : kos1) (_ : kos2) es1 es2 sl (WfSlotsEqR _ _ _ _ wf) eok1 eok2 (SlotsEqR _ r1) (SlotsEqR _ r2) (RSEqR _ _ rrest) (SAEqThereRep sa) ja eqXs eqEs eq1 eq2 h1 h2 =
    completeSlotRoleKindEnv sig rt g ps rs slots env1 env2 xs1 xs2 kos1 kos2 es1 es2 sl wf eok1 eok2 r1 r2 rrest sa ja eqXs eqEs eq1 eq2 h1 h2
completeSlotRoleKindEnv sig _ g ps _ (SSizeOrd rel s l _ : _) env1 env2 _ _ _ _ _ _ _ (WfSlotsSizeOrd kl _ scL _ _) eok1 eok2 (SlotsSizeOrd _ _) (SlotsSizeOrd _ _) _ SASizeOrdL _ _ _ Refl Refl h1 h2 =
    case (kindUnique h1 (paramsSizeOrdLeftKind sig g ps env1 l rel s eok1 scL kl), kindUnique h2 (paramsSizeOrdLeftKind sig g ps env2 l rel s eok2 scL kl)) of
        (Refl, Refl) -> joinNomRefl
completeSlotRoleKindEnv sig _ g ps _ (SSizeOrd _ s _ rt0 : _) env1 env2 _ _ _ _ _ _ _ (WfSlotsSizeOrd _ kr _ scR _) eok1 eok2 (SlotsSizeOrd _ _) (SlotsSizeOrd _ _) _ SASizeOrdR _ _ _ Refl Refl h1 h2 =
    case (kindUnique h1 (paramsSizeSortKind sig g ps env1 rt0 s eok1 scR kr), kindUnique h2 (paramsSizeSortKind sig g ps env2 rt0 s eok2 scR kr)) of
        (Refl, Refl) -> joinNomRefl
completeSlotRoleKindEnv sig rt g ps rs (SSizeOrd _ _ _ _ : slots) env1 env2 xs1 xs2 (_ : kos1) (_ : kos2) es1 es2 sl (WfSlotsSizeOrd _ _ _ _ wf) eok1 eok2 (SlotsSizeOrd _ r1) (SlotsSizeOrd _ r2) (RSSizeOrd _ _ rrest) (SASizeOrdThere sa) ja eqXs eqEs eq1 eq2 h1 h2 =
    completeSlotRoleKindEnv sig rt g ps rs slots env1 env2 xs1 xs2 kos1 kos2 es1 es2 sl wf eok1 eok2 r1 r2 rrest sa ja eqXs eqEs eq1 eq2 h1 h2
completeSlotRoleKindEnv sig rt g ps rs (SField _ f0 : slots) env1 env2 xs1 xs2 kos1 kos2 (e1 : es1) (e2 : es2) sl (WfSlotsField _ _ _ scF wf) eok1 eok2 (SlotsField _ de1 r1) (SlotsField _ de2 r2) (RSField _ _ rrest) (SAFieldThere sa) ja eqXs Refl eq1 eq2 h1 h2 =
    case eraseReflect e1 of
        Refl -> case eraseReflect e2 of
            Refl ->
                completeSlotRoleKindEnv
                    sig
                    rt
                    g
                    (ERet f0 : ps)
                    (RNom : rs)
                    slots
                    (ArgTy (reflect e1) : env1)
                    (ArgTy (reflect e2) : env2)
                    xs1
                    xs2
                    kos1
                    kos2
                    es1
                    es2
                    sl
                    wf
                    (EnvRet (Is e1) de1 scF eok1)
                    (EnvRet (Is e2) de2 scF eok2)
                    r1
                    r2
                    rrest
                    sa
                    (JRACons (JRNom joinNomRefl) ja)
                    eqXs
                    Refl
                    eq1
                    eq2
                    h1
                    h2
completeSlotRoleKindEnv sig rt g ps rs (SPrimField _ : slots) env1 env2 xs1 xs2 kos1 kos2 (_ : es1) (_ : es2) sl (WfSlotsPrim wf) eok1 eok2 (SlotsPrim _ r1) (SlotsPrim _ r2) (RSPrim rrest) (SAPrimThere sa) ja eqXs Refl eq1 eq2 h1 h2 =
    completeSlotRoleKindEnv sig rt g ps rs slots env1 env2 xs1 xs2 kos1 kos2 es1 es2 sl wf eok1 eok2 r1 r2 rrest sa ja eqXs Refl eq1 eq2 h1 h2

-- | Relax constructor slot typing into 'relCtx g' at 'Irrel' mode.
relWkSlotsOkM :: foreach (g :: List Entry) -> SlotsOkM m sig g slots xs kos es env -> SlotsOkM Irrel sig (relCtx g) slots xs kos es env
relWkSlotsOkM _ SlotsNil = SlotsNil
relWkSlotsOkM g (SlotsEx kx rest) = SlotsEx (relWkKind g kx) (relWkSlotsOkM g rest)
relWkSlotsOkM g (SlotsEq dk rest) = SlotsEq (relWkCo g dk) (relWkSlotsOkM g rest)
relWkSlotsOkM g (SlotsEqR dk rest) = SlotsEqR (relWkRCo g dk) (relWkSlotsOkM g rest)
relWkSlotsOkM g (SlotsField kf de rest) = SlotsField (relWkKind (relCtx g) kf) (relWk g de) (relWkSlotsOkM g rest)
relWkSlotsOkM g (SlotsPrim de rest) = SlotsPrim (relWk g de) (relWkSlotsOkM g rest)
relWkSlotsOkM g (SlotsSizeOrd dev rest) = SlotsSizeOrd (relWkSizeOrd g dev) (relWkSlotsOkM g rest)

-- | Endpoint-kind completeness helper for 'CFieldR'.
completeFieldKindDevoid ::
    forall d ks cs slots k f u1 u2 ts1 ts2 t1 t2 ka1 ka2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoidR g rco ->
    RCoHas sig g rco u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    sameLenKinds ks ts1 :~: True ->
    sameLenKinds ks ts2 :~: True ->
    SlotAt slots k f RNom ->
    SlotsOkM Irrel sig g slots xs kos es (tyArgs (revTys ts1)) ->
    instSlotAt slots k (tyArgs (revTys ts1)) xs kos es :~: Just t1 ->
    instSlotAt
        slots
        k
        (tyArgs (revTys ts2))
        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        :~: Just t2 ->
    HasKind sig (relCtx g) t1 ka1 ->
    HasKind sig (relCtx g) t2 ka2 ->
    JoinNom sig (eraseKind ka1) (eraseKind ka2)
completeFieldKindDevoid sig rt g j xs kos es rco ws lr@(MkLeastRoles rsig _) wg ad d eqSp1 eqSp2 ld lc sl1 sl2 sa slotsOk eq1 eq2 h1 h2 =
    case rcoEnds sig g rco d of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
            Is2 d' ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
                Is2 _ ts2 -> case tConSpineSound u1 eqSp1 of
                    Refl -> case tConSpineSound u2 eqSp2 of
                        Refl -> case eraseTConApp d' ts1 of
                            Refl -> case eraseTConApp d' ts2 of
                                Refl -> case algKinds sig ld of
                                    Is ks' -> case algConsVal sig ld of
                                        Is cs' -> case lookupVal cs' lc of
                                            Is (MkCon slots') -> case eraseRevTys ts1 of
                                                Refl -> case eraseRevTys ts2 of
                                                    Refl -> case eraseTyArgs (revTys ts1) of
                                                        Refl -> case eraseTyArgs (revTys ts2) of
                                                            Refl -> case rolesAlgAt rsig ld of
                                                                RolesDeclAt lrs rks rcons -> case rolesOfLookup rt lrs of
                                                                    Refl ->
                                                                        let slU = sameLenKindsToU ks' ts1 rks sl1
                                                                         in case nodeJoinRepData
                                                                                sig
                                                                                rt
                                                                                d'
                                                                                d'
                                                                                (eraseTys ts1)
                                                                                (eraseTys ts2)
                                                                                ld
                                                                                ld
                                                                                (completeRDevoid sig rt g rco ws lr wg ad d) of
                                                                                NodeJoinRepData jaParams ->
                                                                                    case rcoRegularity sig g rco ws wg d of
                                                                                        CoEndKinds hu1 hu2 ->
                                                                                            case wfConAt (wfAlgAt ws ld) lc of
                                                                                                WfCon wfSlots ->
                                                                                                    let wfKs = wfKindsAt ws ld
                                                                                                        ka1 = kArgsFromSameLen d' ks' ts1 ld sl1 hu1
                                                                                                        ka2 = kArgsFromSameLen d' ks' ts2 ld sl2 hu2
                                                                                                        eok1 = kargsToEnvOk @Irrel @sig @(relCtx g) [] ks' wfKs EnvNil ka1
                                                                                                        eok2 = kargsToEnvOk @Irrel @sig @(relCtx g) [] ks' wfKs EnvNil ka2
                                                                                                        okRel = relWkSlotsOkM g slotsOk
                                                                                                        drcoRel = relWkRCo g d
                                                                                                     in case pushXsOrdRSlotOrder slots' j rco xs Zero xs kos es of
                                                                                                            Refl -> case pushKosOrdRSlotOrder slots' j rco xs Zero kos es kos es of
                                                                                                                Refl -> case pushEsOrdRSlotOrder slots' j rco xs Zero kos es kos es of
                                                                                                                    Refl ->
                                                                                                                        let ok2 =
                                                                                                                                pushSlotsOkR
                                                                                                                                    sig
                                                                                                                                    (relCtx g)
                                                                                                                                    slots'
                                                                                                                                    slots'
                                                                                                                                    xs
                                                                                                                                    kos
                                                                                                                                    es
                                                                                                                                    xs
                                                                                                                                    kos
                                                                                                                                    es
                                                                                                                                    (tyArgs (revTys ts1))
                                                                                                                                    (tyArgs (revTys ts2))
                                                                                                                                    (paramCtx ks')
                                                                                                                                    Zero
                                                                                                                                    ts1
                                                                                                                                    ts2
                                                                                                                                    rco
                                                                                                                                    j
                                                                                                                                    okRel
                                                                                                                                    drcoRel
                                                                                                                                    (tConSpineConApp d' ts1)
                                                                                                                                    (tConSpineConApp d' ts2)
                                                                                                                                    ld
                                                                                                                                    lc
                                                                                                                                    sl1
                                                                                                                                    sl2
                                                                                                                                    SPZ
                                                                                                                                    SPZ
                                                                                                                                    eok2
                                                                                                                                    wfSlots
                                                                                                                                    okRel
                                                                                                                         in completeSlotRoleKindEnv
                                                                                                                                sig
                                                                                                                                rt
                                                                                                                                (relCtx g)
                                                                                                                                (paramCtx ks')
                                                                                                                                (revRoles (rolesOf rt d'))
                                                                                                                                slots'
                                                                                                                                (tyArgs (revTys ts1))
                                                                                                                                (tyArgs (revTys ts2))
                                                                                                                                xs
                                                                                                                                (pushXsOrdR (slotOrder slots') j rco xs Zero xs kos es)
                                                                                                                                kos
                                                                                                                                (pushKosOrdR (slotOrder slots') j rco xs Zero kos es kos es)
                                                                                                                                es
                                                                                                                                (pushEsOrdR (slotOrder slots') j rco xs Zero kos es kos es)
                                                                                                                                (sameLenURev (rolesOf rt d') (eraseTys ts1) slU)
                                                                                                                                wfSlots
                                                                                                                                eok1
                                                                                                                                eok2
                                                                                                                                okRel
                                                                                                                                ok2
                                                                                                                                (roleConAt rcons lc)
                                                                                                                                sa
                                                                                                                                (joinRoleArgsRev (rolesOf rt d') slU jaParams)
                                                                                                                                (erasePushXsR slots' j rco xs Zero xs kos es kos es slotsOk)
                                                                                                                                (erasePushEsR slots' j rco xs Zero xs kos es kos es slotsOk)
                                                                                                                                eq1
                                                                                                                                eq2
                                                                                                                                h1
                                                                                                                                h2
                                                                                NodeJoinRepDataOver eqF1 _ ->
                                                                                    case sameLenToPrefix (rolesOf rt d') (eraseTys ts1) slU of
                                                                                        Refl -> case eqF1 of {}

-- | Unconditional Lemma C.62 part 2 (almost-devoid form): endpoints of any nominal coercion have nominally joinable kinds.
completeCoKindDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoid g co ->
    CoHas sig g co t1 t2 ->
    HasKind sig (relCtx g) t1 k1 ->
    HasKind sig (relCtx g) t2 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeCoKindDevoid _ _ _ (CoRefl _) _ _ _ _ (CRefl _) h1 h2 =
    case kindUnique h1 h2 of Refl -> joinNomRefl
completeCoKindDevoid sig rt g (CoSym c) ws lr wg (DCSym ad) (CSym d) h1 h2 =
    joinNomSym (completeCoKindDevoid sig rt g c ws lr wg ad d h2 h1)
completeCoKindDevoid sig rt g (CoTrans c1 c2) ws lr wg (DCTrans ad1 ad2) (CTrans d1 d2) h1 h2 =
    case coEnds sig g c1 d1 of
        Is2 _ tm -> case coRegularity sig g c1 ws wg d1 of
            CoEndKinds _ hm -> case kindOfD sig (relCtx g) tm hm of
                Is km ->
                    joinNomTrans
                        sig
                        (eraseKind km)
                        (completeCoKindDevoid sig rt g c1 ws lr wg ad1 d1 h1 hm)
                        (completeCoKindDevoid sig rt g c2 ws lr wg ad2 d2 hm h2)
completeCoKindDevoid _ _ g (CoVar _) _ _ _ (DCVar eq) (CVar l) _ _ = devoidLookup g l eq
completeCoKindDevoid sig _ g (CoFamily _ _ ts _) ws _ _ _ (CFamily ld li ka _) h1 h2 =
    case h1 of
        KFamily _ _ -> case lookupVal sig ld of
            Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
                Is (MkFamilyRule binds _ rhs) ->
                    let hr = wfFamRhsKType sig (relCtx g) ts binds rhs (wfFamilyRulesAt mode ws ld) li (relWkKArgs g ka)
                     in case kindUnique h2 hr of
                            Refl -> joinNomRefl
        KIdxFamily ld1 _ _ -> case lookupUnique ld ld1 of {}
completeCoKindDevoid _ _ _ (CoFamilyCong _ _) _ _ _ _ (CFamilyCong ld _ _ _) h1 h2 =
    case (h1, h2) of
        (KFamily _ _, KFamily _ _) -> joinNomRefl
        (KIdxFamily ld1 _ _, _) -> case lookupUnique ld ld1 of {}
        (_, KIdxFamily ld2 _ _) -> case lookupUnique ld ld2 of {}
completeCoKindDevoid sig _ g (CoFamily _ _ ts _) ws _ _ _ (CFamilyIdx ld li ka _) h1 h2 =
    case h1 of
        KIdxFamily ld1 _ _ -> case lookupUnique ld ld1 of
            Refl -> case lookupVal sig ld of
                Is (MkIdxFamilyDecl _ res mode rules) -> case lookupVal (executableRules mode rules) li of
                    Is (MkFamilyRule binds ps rhs) -> case wfIdxFamilyDeclAt mode ws ld of
                        WfIdxFamilyDeclAt _ _ _ wr ->
                            let hr = wfIdxFamRhsKind sig (relCtx g) ts res binds ps rhs wr li (relWkKArgs g ka)
                             in case kindUnique h2 hr of
                                    Refl -> case substParamsRevComp ts (patternArgs Zero ps) res of
                                        Refl -> joinNomRefl
        KFamily ld1 _ -> case lookupUnique ld ld1 of {}
completeCoKindDevoid sig rt g (CoFamilyCong _ cs) ws lr wg (DCFamilyCong ads) (CFamilyIdxCong ld dcs _ _ _ _) h1 h2 =
    case (h1, h2) of
        (KIdxFamily ld1 _ _, KIdxFamily ld2 _ _) -> case lookupUnique ld ld1 of
            Refl -> case lookupUnique ld ld2 of
                Refl -> case lookupVal sig ld of
                    Is (MkIdxFamilyDecl _ res _ _) -> case coEndsArgs sig g cs dcs of
                        Is2 as bs ->
                            let ja = completeNArgsDevoid sig rt g cs ws lr wg ads dcs
                             in case eraseSubstParams (revTys as) res of
                                    Refl -> case eraseSubstParams (revTys bs) res of
                                        Refl -> case eraseRevTys as of
                                            Refl -> case eraseRevTys bs of
                                                Refl ->
                                                    joinNomKVal
                                                        (substParams (revTys as) res)
                                                        (substParams (revTys bs) res)
                                                        (joinNomSubstParamsU (revUs (eraseTys as)) (revUs (eraseTys bs)) (eraseTy res) (joinArgsNomRev ja))
        (KFamily ld1 _, _) -> case lookupUnique ld ld1 of {}
        (_, KFamily ld2 _) -> case lookupUnique ld ld2 of {}
completeCoKindDevoid sig rt g (CoCon d kos) ws lr wg (DCCon ads) (CCon cs _ _) h1 h2 =
    case coEndsArgs sig g kos cs of
        Is2 ts1 ts2 -> case splitAppKind (TCon d) ts1 h1 of
            SplitAppKind (KCon ld) _ ->
                declKindJoinNom
                    ts1
                    ts2
                    (tConSpineKindShape sig d ts1 ld h1)
                    (tConSpineKindShape sig d ts2 ld h2)
                    (completeNArgsDevoid sig rt g kos ws lr wg ads cs)
completeCoKindDevoid sig rt g (CoApp c1 c2) ws lr wg (DCApp ad1 ad2) (CApp d1 d2 _ _) h1 h2 =
    case (h1, h2) of
        (KApp hf1 _ _, KApp hf2 _ _) -> case coEnds sig g c1 d1 of
            Is2 f1 f2 -> case coEnds sig g c2 d2 of
                Is2 a1 a2 -> case kindOfD sig (relCtx g) f1 hf1 of
                    Is (KFun m1 k1a k1b) -> case kindOfD sig (relCtx g) f2 hf2 of
                        Is (KFun m2 k2a k2b) ->
                            case nodeJoinNom
                                [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)]
                                [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)]
                                (completeCoKindDevoid sig rt g c1 ws lr wg ad1 d1 hf1 hf2) of
                                NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                                    case eraseInstKind k1b a1 of
                                        Refl -> case eraseInstKind k2b a2 of
                                            Refl ->
                                                joinNomSubst2
                                                    Zero
                                                    (eraseTy a1)
                                                    (eraseTy a2)
                                                    (eraseKind k1b)
                                                    (eraseKind k2b)
                                                    (completeNDevoid sig rt g c2 ws lr wg ad2 d2)
                                                    (bindJoinNom jb)
completeCoKindDevoid sig rt g (CoAppE cf ca) ws lr wg (DCAppE adf ada) (CAppE df da _ _) (KTm de1 rt1 _) (KTm de2 rt2 _) =
    case coEnds sig g cf df of
        Is2 f1 f2 -> case coEnds sig g ca da of
            Is2 a1 a2 -> case coRegularity sig g cf ws wg df of
                CoEndKinds hf1 hf2 ->
                    case kindedCanon f1 hf1 of
                        Refl -> case kindedCanon f2 hf2 of
                            Refl -> case relIdem g of
                                Refl ->
                                    appExprResultJoin
                                        sig
                                        g
                                        (unreflect f1)
                                        (unreflect f2)
                                        a1
                                        a2
                                        wg
                                        de1
                                        de2
                                        rt1
                                        rt2
                                        ( \df1 df2 rf1 rf2 ->
                                            completeCoKindDevoid
                                                sig
                                                rt
                                                g
                                                cf
                                                ws
                                                lr
                                                wg
                                                adf
                                                df
                                                (reflectKind sig (relCtx g) (unreflect f1) df1 rf1)
                                                (reflectKind sig (relCtx g) (unreflect f2) df2 rf2)
                                        )
                                        (completeNDevoid sig rt g ca ws lr wg ada da)
completeCoKindDevoid sig rt g (CoCApp c0 c1 c2) ws lr wg (DCCApp ad0 _ _) (CCApp d0 _ _) (KCApp hf1 _ _) (KCApp hf2 _ _) =
    case coEnds sig g c0 d0 of
        Is2 f1 f2 -> case kindOfD sig (relCtx g) f1 hf1 of
            Is (KCoFun l1 r1 k1b) -> case kindOfD sig (relCtx g) f2 hf2 of
                Is (KCoFun l2 r2 k2b) ->
                    case nodeJoinNom
                        [UNom (eraseTy l1), UNom (eraseTy r1), UBind (eraseKind k1b)]
                        [UNom (eraseTy l2), UNom (eraseTy r2), UBind (eraseKind k2b)]
                        (completeCoKindDevoid sig rt g c0 ws lr wg ad0 d0 hf1 hf2) of
                        NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                            case eraseInstKindCo k1b c1 of
                                Refl -> case eraseInstKindCo k2b c2 of
                                    Refl -> joinNomSubst Zero (nthU [] Zero) (eraseKind k1b) (eraseKind k2b) (bindJoinNom jb)
completeCoKindDevoid sig rt g (CoAppL c) ws lr wg (DCAppL ad) (CAppL mh d) h1 h2 =
    case mh of
        MHsRigid rh1 rh2 -> case coEnds sig g c d of
            Is2 (TApp f1 _) (TApp f2 _) ->
                case tyAppJoinNom (completeNDevoid sig rt g c ws lr wg ad d) of
                    TyAppJoinNom jf _ -> completeRigidAppL sig (relCtx g) f1 f2 rh1 rh2 h1 h2 jf
        MHsSameKind hf1 hf2 ->
            case (kindUnique h1 (relWkKind g hf1), kindUnique h2 (relWkKind g hf2)) of
                (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoAppR c) ws lr wg (DCAppR ad) (CAppR mh d) h1 h2 =
    case coEnds sig g c d of
        Is2 (TApp f1 _) (TApp f2 _) ->
            case coRegularity sig g c ws wg d of
                CoEndKinds (KApp kf1 ka1 _) (KApp kf2 ka2 _) ->
                    case (kindUnique h1 ka1, kindUnique h2 ka2) of
                        (Refl, Refl) -> case mh of
                            MHsRigid rh1 rh2 ->
                                case tyAppJoinNom (completeNDevoid sig rt g c ws lr wg ad d) of
                                    TyAppJoinNom jf _ ->
                                        appArgKindFromFunJoin sig (relCtx g) f1 f2 kf1 kf2 (completeRigidAppL sig (relCtx g) f1 f2 rh1 rh2 kf1 kf2 jf)
                            MHsSameKind hf1 hf2 ->
                                case (kindUnique kf1 (relWkKind g hf1), kindUnique kf2 (relWkKind g hf2)) of
                                    (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoPro _ _ _ _) _ _ _ _ (CPro _ _ _) (KPro _ _ _ _ _) (KPro _ _ _ _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoStep _ e') _ _ _ _ (CStep _ de' de) (KTm de1 rt1 _) h2 =
    case relIdem g of
        Refl -> case tyUnique de1 de of
            Refl -> case kindUnique h2 (reflectKind sig (relCtx g) e' de' rt1) of
                Refl -> joinNomRefl
completeCoKindDevoid sig rt g (CoNth _ c) ws lr wg (DCNth ad) (CNthCon d eq1 eq2 l1 l2) h1 h2 =
    case coEnds sig g c d of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 d2 ts2 -> case tConSpineSound u1 eq1 of
                    Refl -> case tConSpineSound u2 eq2 of
                        Refl -> case eraseTConApp d1 ts1 of
                            Refl -> case eraseTConApp d2 ts2 of
                                Refl -> case conAppJoinNom d1 d2 (eraseTys ts1) (eraseTys ts2) (completeNDevoid sig rt g c ws lr wg ad d) of
                                    ConAppJoinNom ja -> case coRegularity sig g c ws wg d of
                                        CoEndKinds hu1 hu2 -> case splitAppKind (TCon d1) ts1 hu1 of
                                            SplitAppKind (KCon ld) _ ->
                                                declArgKindJoinNom
                                                    ts1
                                                    ts2
                                                    (tConSpineKindShape sig d1 ts1 ld hu1)
                                                    (tConSpineKindShape sig d1 ts2 ld hu2)
                                                    ja
                                                    l1
                                                    l2
                                                    h1
                                                    h2
completeCoKindDevoid sig rt g (CoNth _ c) ws lr wg (DCNth ad) (CNthPro d l1 l2) h1 h2 =
    case coEnds sig g c d of
        Is2 (TPro d1 _ ts1 fs1) (TPro d2 _ ts2 fs2) ->
            case conJoinNom (eraseTys fs1) (eraseTys fs2) (completeNDevoid sig rt g c ws lr wg ad d) of
                ConJoinNom jFs -> case coRegularity sig g c ws wg d of
                    CoEndKinds hu1@(KPro ld1 _ lc1 fo1 kfs1) hu2@(KPro ld2 _ lc2 fo2 kfs2) ->
                        case lookupAlgUnique ld1 ld2 of
                            AlgEq Refl Refl -> case lookupUnique lc1 lc2 of
                                Refl -> case fieldsOfUnique fo1 fo2 of
                                    Refl -> case algConsVal sig ld1 of
                                        Is cs -> case lookupVal cs lc1 of
                                            Is (MkCon slots) -> case fieldsOfVal slots fo1 of
                                                Is fts ->
                                                    let jCon = unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (tConApp d1 ts1) (tConApp d1 ts2) (completeCoKindDevoid sig rt g c ws lr wg ad d hu1 hu2)
                                                     in case eraseTConApp d1 ts1 of
                                                            Refl -> case eraseTConApp d1 ts2 of
                                                                Refl -> case conAppJoinNom d1 d1 (eraseTys ts1) (eraseTys ts2) jCon of
                                                                    ConAppJoinNom jTs -> case eraseRevTys ts1 of
                                                                        Refl -> case eraseRevTys ts2 of
                                                                            Refl ->
                                                                                kfieldsLookupKindJoin
                                                                                    fs1
                                                                                    fs2
                                                                                    fts
                                                                                    (revTys ts1)
                                                                                    (revTys ts2)
                                                                                    kfs1
                                                                                    kfs2
                                                                                    jFs
                                                                                    (joinArgsNomRev jTs)
                                                                                    l1
                                                                                    l2
                                                                                    h1
                                                                                    h2
completeCoKindDevoid sig rt g (CoCaseR _ _ _ _ r _ _) ws lr wg (DCCaseR _ _ _ adr _ _) (CCaseR _ dr _ _ de1 de2) (KTm d1 rt1 _) (KTm d2 rt2 _) =
    case coEnds sig g r dr of
        Is2 r1 r2 -> case relIdem g of
            Refl -> case tyUnique d1 de1 of
                Refl -> case tyUnique d2 de2 of
                    Refl -> case kindOfD sig (relCtx g) r1 (runtimeTypeKind rt1) of
                        Is (KTy KClassSort h1) -> case kindOfD sig (relCtx g) r2 (runtimeTypeKind rt2) of
                            Is (KTy KClassSort h2) ->
                                joinNomKTyVal
                                    h1
                                    h2
                                    r1
                                    r2
                                    (unJoinNomKTySort h1 h2 (completeCoKindDevoid sig rt g r ws lr wg adr dr (runtimeTypeKind rt1) (runtimeTypeKind rt2)))
                                    (completeNDevoid sig rt g r ws lr wg adr dr)
completeCoKindDevoid sig rt g (CoCase _ r _ _) ws lr wg (DCCase adr _ _) (CCase dr _ _ de1 de2) (KTm d1 rt1 _) (KTm d2 rt2 _) =
    case coEnds sig g r dr of
        Is2 r1 r2 -> case relIdem g of
            Refl -> case tyUnique d1 de1 of
                Refl -> case tyUnique d2 de2 of
                    Refl -> case kindOfD sig (relCtx g) r1 (runtimeTypeKind rt1) of
                        Is (KTy KClassSort h1) -> case kindOfD sig (relCtx g) r2 (runtimeTypeKind rt2) of
                            Is (KTy KClassSort h2) ->
                                joinNomKTyVal
                                    h1
                                    h2
                                    r1
                                    r2
                                    (unJoinNomKTySort h1 h2 (completeCoKindDevoid sig rt g r ws lr wg adr dr (runtimeTypeKind rt1) (runtimeTypeKind rt2)))
                                    (completeNDevoid sig rt g r ws lr wg adr dr)
completeCoKindDevoid sig rt g (CoCall f kos) ws lr wg (DCCall ads) (CCall cs de1 de2) h1 h2 =
    case coEndsArgs sig g kos cs of
        Is2 ts1 ts2 -> case relIdem g of
            Refl -> case typeRegularity sig (relCtx g) (relWfCtx g wg) (applyArgs f (unreflects ts1)) de1 of
                SomeRuntimeType rt1 -> case typeRegularity sig (relCtx g) (relWfCtx g wg) (applyArgs f (unreflects ts2)) de2 of
                    SomeRuntimeType rt2 -> case kindUnique h1 (reflectKind sig (relCtx g) (applyArgs f (unreflects ts1)) de1 rt1) of
                        Refl -> case kindUnique h2 (reflectKind sig (relCtx g) (applyArgs f (unreflects ts2)) de2 rt2) of
                            Refl ->
                                applyArgsTypeJoin
                                    sig
                                    g
                                    f
                                    f
                                    ts1
                                    ts2
                                    wg
                                    de1
                                    de2
                                    rt1
                                    rt2
                                    ( \df1 df2 rf1 rf2 ->
                                        case tyUnique df1 df2 of
                                            Refl -> case kindUnique (runtimeTypeKind rf1) (runtimeTypeKind rf2) of
                                                Refl -> joinNomRefl
                                    )
                                    (completeNArgsDevoid sig rt g kos ws lr wg ads cs)
completeCoKindDevoid _ _ _ (CoMultMul _ _) _ _ _ _ (CMultMul _ _ _ _ _ _) (KMultMul _ _) (KMultMul _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSelMult c) ws _ wg _ (CSelMult v1 v2 d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds hf1 hf2 ->
            case (kindUnique h1 (funMultKind v1 hf1), kindUnique h2 (funMultKind v2 hf2)) of
                (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoSelMultR r) ws _ wg _ (CSelMultR v1 v2 d) h1 h2 =
    case rcoRegularity sig g r ws wg d of
        CoEndKinds hf1 hf2 ->
            case (kindUnique h1 (funMultKind v1 hf1), kindUnique h2 (funMultKind v2 hf2)) of
                (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoArr _ _ _ _ _) _ _ _ _ (CArr _ _ _ _ _ _ _ _ _ _) h1 h2 =
    case (hasKindArrKType h1, hasKindArrKType h2) of
        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoAll _ _ _ _) _ _ _ _ (CAll _ _ _ _ _) (KAll _ _ _) (KAll _ _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoAllD _ _ _ _) _ _ _ _ (CAllD _ _ _ _ _ _ _ _ _ _) (KAll _ _ _) (KAll _ _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoExists _ _) _ _ _ _ (CExists _ _ _) (KExists _ _) (KExists _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoPi tm vl vr mp a c) _ _ _ _ (CPi _ _ _ _ _ dc) h1 h2 =
    case coEnds sig (ERet a : g) c dc of
        Is2 b1 b2 -> case (hasKindMkRetFunKType tm vl mp a b1 h1, hasKindMkRetFunKType tm vr mp a b2 h2) of
            (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoPiD tm vl vr cpi c1 c2) _ _ _ _ (CPiD _ dcpi _ _ dc1 _ _ _ _ dc2) h1 h2 =
    case coEnds sig g cpi dcpi of
        Is2 mp1 mp2 -> case coEnds sig g c1 dc1 of
            Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 dc2 of
                Is2 b1 b2 ->
                    case ( hasKindMkRetFunKType tm vl mp1 a1 b1 h1
                         , hasKindMkRetFunKType tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) h2
                         ) of
                        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoCoArr _ _ _) _ _ _ _ (CCoArr _ _ _ _ _ _ _ _ _ _) (KCoArr _ _ _ _ _) (KCoArr _ _ _ _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoPiDom c) ws _ wg _ (CPiDom d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KPi _ _ ka1 _) (KPi _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of
            (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoDom c) ws lr wg (DCDom ad) (CDom v1 v2 d) h1 h2 =
    case coEnds sig g c d of
        Is2 u1 u2 -> case coRegularity sig g c ws wg d of
            CoEndKinds hf1 hf2 -> case funJoinsNom u1 u2 v1 v2 (completeNDevoid sig rt g c ws lr wg ad d) of
                FunJoins _ _ _ jh1 _ _ _ ->
                    case (v1, v2) of
                        (OrdinaryFun, OrdinaryFun) -> case (hf1, hf2) of
                            (KArr _ _ _ _ ka1 _, KArr _ _ _ _ ka2 _) ->
                                case (kindUnique h1 ka1, kindUnique h2 ka2) of
                                    (Refl, Refl) -> joinNomKTySort (funDomHead u1) (funDomHead u2) jh1
                        (OrdinaryFun, RetainedFun) -> case (hf1, hf2) of
                            (KArr _ _ _ _ ka1 _, KPi _ _ ka2 _) ->
                                case (kindUnique h1 ka1, kindUnique h2 ka2) of
                                    (Refl, Refl) -> joinNomKTySort (funDomHead u1) (funDomHead u2) jh1
                        (RetainedFun, OrdinaryFun) -> case (hf1, hf2) of
                            (KPi _ _ ka1 _, KArr _ _ _ _ ka2 _) ->
                                case (kindUnique h1 ka1, kindUnique h2 ka2) of
                                    (Refl, Refl) -> joinNomKTySort (funDomHead u1) (funDomHead u2) jh1
                        (RetainedFun, RetainedFun) -> case (hf1, hf2) of
                            (KPi _ _ ka1 _, KPi _ _ ka2 _) ->
                                case (kindUnique h1 ka1, kindUnique h2 ka2) of
                                    (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoCod c) ws lr wg (DCCod ad) (CCod d) h1 h2 =
    case coEnds sig g c d of
        Is2 u1@(TArr _ _ _ _ h1b _ _) u2@(TArr _ _ _ _ h2b _ _) ->
            case coRegularity sig g c ws wg d of
                CoEndKinds (KArr _ _ _ _ _ kb1) (KArr _ _ _ _ _ kb2) ->
                    case (kindUnique h1 kb1, kindUnique h2 kb2) of
                        (Refl, Refl) ->
                            case funJoinsNom u1 u2 OrdinaryFun OrdinaryFun (completeNDevoid sig rt g c ws lr wg ad d) of
                                FunJoins _ _ _ _ jh2 _ _ -> joinNomKTySort h1b h2b jh2
completeCoKindDevoid sig _ g (CoInst c arg) ws _ wg _ (CInst d darg kt1 kt2) h1 h2 =
    case coEnds sig g c d of
        Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) -> case coEnds sig g arg darg of
            Is2 t1 t2 -> case coRegularity sig g c ws wg d of
                CoEndKinds (KAll _ _ kb1) (KAll _ _ kb2) ->
                    case kindUnique h1 (schemaResult sig (relCtx g) k1 b1 t1 kb1 (relWkKind g kt1)) of
                        Refl -> case kindUnique h2 (schemaResult sig (relCtx g) k2 b2 t2 kb2 (relWkKind g kt2)) of
                            Refl -> joinNomRefl
completeCoKindDevoid sig _ g (CoInstR c arg) ws _ wg _ (CInstR d darg kt1 kt2) h1 h2 =
    case coEnds sig g c d of
        Is2 (TPi _ _ _ a1 b1) (TPi _ _ _ a2 b2) -> case coEnds sig g arg darg of
            Is2 t1 t2 -> case coRegularity sig g c ws wg d of
                CoEndKinds (KPi _ _ _ kb1) (KPi _ _ _ kb2) ->
                    let kt1' = relWkKind g kt1
                        kt2' = relWkKind g kt2
                     in case (kindedCanon t1 kt1', kindedCanon t2 kt2', relIdem g) of
                            (Refl, Refl, Refl) ->
                                let hb1 = kindSubst sig Zero (ERet a1 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) (unreflect t1) b1 (SZ (Is (ERet a1)) (HitRet (Is (unreflect t1)) (unreflectTyping (relCtx g) t1 kt1'))) kb1
                                    hb2 = kindSubst sig Zero (ERet a2 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) (unreflect t2) b2 (SZ (Is (ERet a2)) (HitRet (Is (unreflect t2)) (unreflectTyping (relCtx g) t2 kt2'))) kb2
                                 in case (kindUnique h1 hb1, kindUnique h2 hb2) of
                                        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoCoInst c c1 c2) ws _ wg _ (CCoInst d dc1 dc2) h1 h2 =
    case coEnds sig g c d of
        Is2 (TCoArr _ _ l1 r1 b1) (TCoArr _ _ l2 r2 b2) -> case coRegularity sig g c ws wg d of
            CoEndKinds (KCoArr _ _ _ _ kb1) (KCoArr _ _ _ _ kb2) ->
                let hb1 = kindSubst sig Zero (ECoer l1 r1 : relCtx g) (relCtx g) (RANom c1) (ETy unitBody) b1 (SZ (Is (ECoer l1 r1)) (HitCoer (Is c1) (relWkCo g dc1))) kb1
                    hb2 = kindSubst sig Zero (ECoer l2 r2 : relCtx g) (relCtx g) (RANom c2) (ETy unitBody) b2 (SZ (Is (ECoer l2 r2)) (HitCoer (Is c2) (relWkCo g dc2))) kb2
                 in case (kindUnique h1 hb1, kindUnique h2 hb2) of
                        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoGReflFun _ kco) ws lr wg (DCGReflFun adk) (CGReflFun hc@(KCast _ hu dk)) h1 h2 =
    case kindUnique h1 (relWkKind g hu) of
        Refl -> case kindUnique h2 (relWkKind g hc) of
            Refl -> completeKCoDevoid sig rt g kco ws lr wg adk dk
completeCoKindDevoid sig rt g (CoGRefl t co) ws lr wg (DCGRefl adc) (CGRefl ht dco hcast) h1 h2 =
    case coEnds sig g co dco of
        Is2 a1 a2 -> case kindUnique h1 (relWkKind g ht) of
            Refl -> case kindUnique h2 (relWkKind g hcast) of
                Refl -> case relIdem g of
                    Refl -> case kindRegularity sig (relCtx g) t ws (relWfCtx g wg) (relWkKind g ht) of
                        WRKBind (WfKTy _ ka1) -> case kindRegularity sig (relCtx g) (TTm (ECast (unreflect t) co)) ws (relWfCtx g wg) (relWkKind g hcast) of
                            WRKBind (WfKTy _ ka2) -> case kindOfD sig (relCtx g) a1 ka1 of
                                Is (KTy KClassSort head1) -> case kindOfD sig (relCtx g) a2 ka2 of
                                    Is (KTy KClassSort head2) ->
                                        joinNomKTyVal
                                            head1
                                            head2
                                            a1
                                            a2
                                            (unJoinNomKTySort head1 head2 (completeCoKindDevoid sig rt g co ws lr wg adc dco ka1 ka2))
                                            (completeNDevoid sig rt g co ws lr wg adc dco)
completeCoKindDevoid sig rt g (CoFieldR j _ xs kos es rco) ws lr wg (DCFieldR _ adrco) (CFieldR d eq1 eq2 ld lc sl1 sl2 sa slotsOk eqL eqR) h1 h2 =
    completeFieldKindDevoid sig rt g j xs kos es rco ws lr wg adrco d eq1 eq2 ld lc sl1 sl2 sa slotsOk eqL eqR h1 h2
completeCoKindDevoid sig rt g (CoCoArrL rco) ws lr wg (DCCoArrL adrco) (CCoArrL r) h1 h2 =
    case rcoEnds sig g rco r of
        Is2 u1 u2 -> case coArrFullParts (Is u1) of
            CoArrFullParts k1 k1' t1 t2 b1 -> case coArrFullParts (Is u2) of
                CoArrFullParts k2 k2' v1 v2 b2 -> case rcoRegularity sig g rco ws wg r of
                    CoEndKinds (KCoArr _ _ ht1 _ _) (KCoArr _ _ hv1 _ _) ->
                        case (kindUnique h1 ht1, kindUnique h2 hv1) of
                            (Refl, Refl) ->
                                case nodeJoinRepSucc
                                    sig
                                    rt
                                    [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                                    [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                                    (completeRDevoid sig rt g rco ws lr wg adrco r) of
                                    NodeJoinRepSucc (ACons2 jk1 _) -> nomJoinFromRep jk1
completeCoKindDevoid sig rt g (CoCoArrR rco) ws lr wg (DCCoArrR adrco) (CCoArrR r) h1 h2 =
    case rcoEnds sig g rco r of
        Is2 u1 u2 -> case coArrFullParts (Is u1) of
            CoArrFullParts k1 k1' t1 t2 b1 -> case coArrFullParts (Is u2) of
                CoArrFullParts k2 k2' v1 v2 b2 -> case rcoRegularity sig g rco ws wg r of
                    CoEndKinds (KCoArr _ _ _ ht2 _) (KCoArr _ _ _ hv2 _) ->
                        case (kindUnique h1 ht2, kindUnique h2 hv2) of
                            (Refl, Refl) ->
                                case nodeJoinRepSucc
                                    sig
                                    rt
                                    [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                                    [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                                    (completeRDevoid sig rt g rco ws lr wg adrco r) of
                                    NodeJoinRepSucc (ACons2 _ (ACons2 jk1' _)) -> nomJoinFromRep jk1'
completeCoKindDevoid sig rt g (CoKindDom kco) ws lr wg (DCKindDom adk) (CKindDom dk) h1 h2 =
    case kcoEnds sig g kco dk of
        Is2 (KTy (KClassVal head1) a1) (KTy (KClassVal head2) a2) ->
            case kcoRegularity sig g kco ws wg dk of
                KCoEndWfs (WfKTy _ ha1) (WfKTy _ ha2) ->
                    case (kindUnique h1 ha1, kindUnique h2 ha2) of
                        (Refl, Refl) ->
                            joinNomKTySort
                                head1
                                head2
                                (unJoinNomKTyValHead head1 head2 a1 a2 (completeKCoDevoid sig rt g kco ws lr wg adk dk))
completeCoKindDevoid sig _ g (CoKindDom kco) ws _ wg _ (CKindDomSort dk) h1 h2 =
    case kcoRegularity sig g kco ws wg dk of
        KCoEndWfs (WfKTypeHead kr1) (WfKTypeHead kr2) ->
            case (kindUnique h1 (KTypeHead kr1), kindUnique h2 (KTypeHead kr2)) of
                (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoLam tm mp ca cb) ws lr wg (DCLam ada adb) (CLam _ da icr1 _ ka1 ka2 db du1 fr1 _ du2 fr2 _) (KTm d1 rt1 _) (KTm d2 rt2 _) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
                Is r1 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                    Is r2 -> case relIdem g of
                        Refl -> case d1 of
                            TyLam _ _ ka1' du1' _ rtb1 -> case (kindUnique ka1' (relWkKind g ka1), tyUnique du1' du1) of
                                (Refl, Refl) -> case d2 of
                                    TyLam _ _ ka2' du2' _ rtb2 ->
                                        let rtA1 = RuntimeType (isConcreteRepKind icr1) ka1
                                            du2Adj = adjustLamBodyTyFresh sig (relCtx g) a1 a2 ca (unreflect u2) r2 (relWkCo g da) (relWkRuntime g rtA1) du2 fr2
                                         in case (kindUnique ka2' (relWkKind g ka2), tyUnique du2' du2Adj) of
                                                (Refl, Refl) ->
                                                    let wg' = ExtendCtx (TermEntry (SomeRuntimeType rtA1)) wg
                                                        wgr' = relWfCtx (ETerm a1 : g) wg'
                                                     in case (typeRegularity sig (ETerm a1 : relCtx g) wgr' (unreflect u1) du1, typeRegularity sig (ETerm a1 : relCtx g) wgr' (unreflect u2) du2) of
                                                            (SomeRuntimeType rtu1, SomeRuntimeType rtu2) ->
                                                                let h1' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u1) du1 rtu1
                                                                    h2' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u2) du2 rtu2
                                                                 in case (kindOfD sig (ETerm a1 : relCtx g) r1 (runtimeTypeKind rtu1), kindOfD sig (ETerm a1 : relCtx g) r2 (runtimeTypeKind rtu2)) of
                                                                        (Is (KTy KClassSort hu1Head), Is (KTy KClassSort hu2Head)) ->
                                                                            case coRegularity sig (ETerm a1 : g) cb ws wg' db of
                                                                                CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                                    (Refl, Refl) -> case (kindOfD sig g a1 ka1, kindOfD sig g a2 ka2) of
                                                                                        (Is (KTy KClassSort h1a), Is (KTy KClassSort h2a)) -> case (runtimeTypeKind rt1, runtimeTypeKind rt2) of
                                                                                            (KArr _ _ _ _ _ _, KArr _ _ _ _ _ _) -> case (kindOfD sig (relCtx g) (lowerTy r1) (runtimeTypeKind rtb1), kindOfD sig (relCtx g) (lowerTy r2) (runtimeTypeKind rtb2)) of
                                                                                                (Is (KTy KClassSort hCod1), Is (KTy KClassSort hCod2)) ->
                                                                                                    case (lowerFresh r1 fr1, lowerFresh r2 fr2) of
                                                                                                        (Refl, Refl) ->
                                                                                                            case ( kindUnique (runtimeTypeKind (runtimeWk sig Zero (relCtx g) (lowerTy r1) InsZ rtb1)) (runtimeTypeKind rtu1)
                                                                                                                 , kindUnique (runtimeTypeKind (runtimeWk sig Zero (relCtx g) (lowerTy r2) InsZ rtb2)) (runtimeTypeKind rtu2)
                                                                                                                 ) of
                                                                                                                (Refl, Refl) ->
                                                                                                                    let jk = completeCoKindDevoid sig rt (ETerm a1 : g) cb ws lr wg' adb db h1' h2'
                                                                                                                        jh' = unJoinNomKTyValHead hu1Head hu2Head r1 r2 jk
                                                                                                                        jr = unJoinNomKTyVal hu1Head hu2Head r1 r2 jk
                                                                                                                        ja = completeNDevoid sig rt g ca ws lr wg ada da
                                                                                                                        jh1 = unJoinNomKTySort h1a h2a (completeCoKindDevoid sig rt g ca ws lr wg ada da (relWkKind g ka1) (relWkKind g ka2))
                                                                                                                     in case (eraseShiftTy Zero hCod1, eraseShiftTy Zero hCod2) of
                                                                                                                            (Refl, Refl) -> case (substShiftU Zero (eraseTy unitBody) (eraseTy hCod1), substShiftU Zero (eraseTy unitBody) (eraseTy hCod2)) of
                                                                                                                                (Refl, Refl) -> case eraseLowerTy r1 of
                                                                                                                                    Refl -> case eraseLowerTy r2 of
                                                                                                                                        Refl -> case eraseShiftTy Zero (lowerTy r1) of
                                                                                                                                            Refl -> case eraseShiftTy Zero (lowerTy r2) of
                                                                                                                                                Refl ->
                                                                                                                                                    joinNomKVal
                                                                                                                                                        (TArr tm (TTm (EMatch Unmatchable)) mp h1a hCod1 a1 (lowerTy r1))
                                                                                                                                                        (TArr tm (TTm (EMatch Unmatchable)) mp h2a hCod2 a2 (lowerTy r2))
                                                                                                                                                        ( joinFunNom
                                                                                                                                                            tm
                                                                                                                                                            VisibleClass
                                                                                                                                                            (UCon Zero (Succ Zero) [])
                                                                                                                                                            (UCon Zero (Succ Zero) [])
                                                                                                                                                            (eraseTy mp)
                                                                                                                                                            (eraseTy mp)
                                                                                                                                                            (eraseTy h1a)
                                                                                                                                                            (eraseTy hCod1)
                                                                                                                                                            (eraseTy h2a)
                                                                                                                                                            (eraseTy hCod2)
                                                                                                                                                            (eraseTy a1)
                                                                                                                                                            (eraseTy a2)
                                                                                                                                                            (shiftU Zero (eraseTy (lowerTy r1)))
                                                                                                                                                            (shiftU Zero (eraseTy (lowerTy r2)))
                                                                                                                                                            joinNomRefl
                                                                                                                                                            joinNomRefl
                                                                                                                                                            jh1
                                                                                                                                                            (joinNomSubst Zero (eraseTy unitBody) (eraseTy hu1Head) (eraseTy hu2Head) jh')
                                                                                                                                                            ja
                                                                                                                                                            (joinNomShift Zero (eraseTy (lowerTy r1)) (eraseTy (lowerTy r2)) (joinNomSubst Zero (eraseTy unitBody) (eraseTy r1) (eraseTy r2) jr))
                                                                                                                                                        )
completeCoKindDevoid sig rt g (CoLamR tm vl vr mp ca cb) ws lr wg (DCLamR ada adb) (CLamR sameVis _ da ka1 _ db kr1 du1 kr2 du2) (KTm d1 rt1 _) (KTm d2 rt2 _) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
            Is2 u1 u2 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u1) du1 of
                Is r1 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
                    Is r2 -> case relIdem g of
                        Refl -> case d1 of
                            TyLamR _ _ _ du1' -> case tyUnique du1' du1 of
                                Refl -> case d2 of
                                    TyLamR _ _ _ du2' ->
                                        let du2Adj = adjustLamRBodyTy sig (relCtx g) a1 a2 ca (unreflect u2) r2 (relWkCo g da) (relWkKind g ka1) du2
                                         in case tyUnique du2' du2Adj of
                                                Refl ->
                                                    let wg' = ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg
                                                        h1' = reflectKind sig (ERet a1 : relCtx g) (unreflect u1) du1 (liftedResult kr1)
                                                        h2' = reflectKind sig (ERet a1 : relCtx g) (unreflect u2) du2 (liftedResult kr2)
                                                        arg = ECast (EVar Zero) (CoSym (shiftCo Zero ca))
                                                        r2' = instTm (shiftTy (Succ Zero) r2) arg
                                                     in case (hasKindMkRetFunKType tm vl mp a1 r1 (runtimeTypeKind rt1), hasKindMkRetFunKType tm vr mp a2 r2' (runtimeTypeKind rt2)) of
                                                            (Refl, Refl) -> case coRegularity sig (ERet a1 : g) cb ws wg' db of
                                                                CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                    (Refl, Refl) ->
                                                                        let jr = unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) r1 r2 (completeCoKindDevoid sig rt (ERet a1 : g) cb ws lr wg' adb db h1' h2')
                                                                            ja = completeNDevoid sig rt g ca ws lr wg ada da
                                                                         in case eraseMkRetFun tm vl mp a1 r1 of
                                                                                Refl -> case eraseMkRetFun tm vr mp a2 r2' of
                                                                                    Refl -> case eraseInstTm (shiftTy (Succ Zero) r2) arg of
                                                                                        Refl -> case eraseShiftTy (Succ Zero) r2 of
                                                                                            Refl -> case substSelfShiftU Zero (eraseTy r2) of
                                                                                                Refl -> case sameVisClass sameVis of
                                                                                                    Refl ->
                                                                                                        joinNomKVal
                                                                                                            (mkRetFun tm vl mp a1 r1)
                                                                                                            (mkRetFun tm vr mp a2 r2')
                                                                                                            ( joinFunNom
                                                                                                                tm
                                                                                                                (retClass vl)
                                                                                                                (UCon Zero (Succ Zero) [])
                                                                                                                (UCon Zero (Succ Zero) [])
                                                                                                                (eraseTy mp)
                                                                                                                (eraseTy mp)
                                                                                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                                                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                                                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                                                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                                                                                (eraseTy a1)
                                                                                                                (eraseTy a2)
                                                                                                                (eraseTy r1)
                                                                                                                (eraseTy r2)
                                                                                                                joinNomRefl
                                                                                                                joinNomRefl
                                                                                                                joinNomRefl
                                                                                                                joinNomRefl
                                                                                                                ja
                                                                                                                jr
                                                                                                            )
completeCoKindDevoid sig rt g (CoTLam tm kco cb) ws lr wg (DCTLam adk adb) (CTLam skt dk wk1 _ db kr1 du1 kr2 du2) (KTm d1 rt1 _) (KTm d2 rt2 _) =
    case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 u1 u2 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u1) du1 of
                Is r1 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
                    Is r2 -> case relIdem g of
                        Refl -> case d1 of
                            TyTLam _ _ du1' -> case tyUnique du1' du1 of
                                Refl -> case d2 of
                                    TyTLam _ _ du2' ->
                                        let du2Adj = adjustTLamBodyTy sig (relCtx g) k1 k2 kco (unreflect u2) r2 skt (relWkWfKind g wk1) (relWkKCo g dk) du2
                                         in case tyUnique du2' du2Adj of
                                                Refl -> case (runtimeTypeKind rt1, runtimeTypeKind rt2) of
                                                    (KAll _ _ _, KAll _ _ _) ->
                                                        case relIdem (EType k1 : g) of
                                                            Refl ->
                                                                let wg' = ExtendCtx (TypeEntry wk1) wg
                                                                    h1' = reflectKind sig (relCtx (EType k1 : g)) (unreflect u1) (relWk (EType k1 : relCtx g) du1) (liftedResult (relWkKind (EType k1 : relCtx g) kr1))
                                                                    h2' = reflectKind sig (relCtx (EType k1 : g)) (unreflect u2) (relWk (EType k1 : relCtx g) du2) (liftedResult (relWkKind (EType k1 : relCtx g) kr2))
                                                                 in case coRegularity sig (EType k1 : g) cb ws wg' db of
                                                                        CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                            (Refl, Refl) ->
                                                                                let jr = unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) r1 r2 (completeCoKindDevoid sig rt (EType k1 : g) cb ws lr wg' adb db h1' h2')
                                                                                    jk = completeKCoDevoid sig rt g kco ws lr wg adk dk
                                                                                 in case eraseAdjustAllBody k1 kco r2 of
                                                                                        Refl ->
                                                                                            joinNomKVal
                                                                                                (TAll tm (TTm (EMatch Unmatchable)) k1 r1)
                                                                                                (TAll tm (TTm (EMatch Unmatchable)) k2 (adjustAllBody k1 kco r2))
                                                                                                ( joinNomNode
                                                                                                    (Succ (Succ Zero))
                                                                                                    (termModeTag tm)
                                                                                                    [UNom (UCon Zero (Succ Zero) []), eraseKind k1, UBind (eraseTy r1)]
                                                                                                    [UNom (UCon Zero (Succ Zero) []), eraseKind k2, UBind (eraseTy r2)]
                                                                                                    (ACons2 joinNomRefl (ACons2 jk (ACons2 (joinNomBind jr) ANil2)))
                                                                                                )
completeCoKindDevoid sig rt g (CoCoLam e1 e2 cb) ws lr wg (DCCoLam ad1 ad2 adb) (CCoLam kt1 ks1 kt2 ks2 d1 d2 db adZero kr1 du1 kr2 du2) (KTm dt1 rt1 _) (KTm dt2 rt2 _) =
    case coEnds sig g e1 d1 of
        Is2 t1 t2 -> case coEnds sig g e2 d2 of
            Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
                Is2 u1 u2 -> case kindOfD sig g t1 kt1 of
                    Is k1 -> case kindOfD sig g s1 ks1 of
                        Is k1' -> case kindOfD sig g t2 kt2 of
                            Is k2 -> case kindOfD sig g s2 ks2 of
                                Is k2' -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                                    Is r1 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                                        Is r2 -> case relIdem g of
                                            Refl -> case dt1 of
                                                TyCoLam _ _ kt1' ks1' _ du1' -> case (kindUnique kt1' (relWkKind g kt1), kindUnique ks1' (relWkKind g ks1), tyUnique du1' du1) of
                                                    (Refl, Refl, Refl) -> case dt2 of
                                                        TyCoLam _ _ kt2' ks2' _ du2' ->
                                                            let du2Adj = adjustCoLamBodyTy sig (relCtx g) t1 s1 t2 s2 e1 e2 (unreflect u2) r2 (relWkCo g d1) (relWkCo g d2) du2
                                                             in case (kindUnique kt2' (relWkKind g kt2), kindUnique ks2' (relWkKind g ks2), tyUnique du2' du2Adj) of
                                                                    (Refl, Refl, Refl) -> case (runtimeTypeKind rt1, runtimeTypeKind rt2) of
                                                                        (KCoArr _ _ _ _ _, KCoArr _ _ _ _ _) ->
                                                                            let wg' = ExtendCtx (NomEntry kt1 ks1) wg
                                                                                h1' = reflectKind sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 (liftedResult kr1)
                                                                                h2' = reflectKind sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 (liftedResult kr2)
                                                                                eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                                                                                adb' = devoidUnion (True : []) (False : coerMask g) cb adZero adb
                                                                                jk1 = completeCoKindDevoid sig rt g e1 ws lr wg ad1 d1 (relWkKind g kt1) (relWkKind g kt2)
                                                                                jk2 = completeCoKindDevoid sig rt g e2 ws lr wg ad2 d2 (relWkKind g ks1) (relWkKind g ks2)
                                                                             in case coRegularity sig (ECoer t1 s1 : g) cb ws wg' db of
                                                                                    CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                                        (Refl, Refl) ->
                                                                                            let jr = unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) r1 r2 (completeCoKindDevoid sig rt (ECoer t1 s1 : g) cb ws lr wg' adb' db h1' h2')
                                                                                                j1 = completeNDevoid sig rt g e1 ws lr wg ad1 d1
                                                                                                j2 = completeNDevoid sig rt g e2 ws lr wg ad2 d2
                                                                                             in case eraseInstCo (shiftTy (Succ Zero) r2) eta of
                                                                                                    Refl -> case eraseShiftTy (Succ Zero) r2 of
                                                                                                        Refl -> case coerUnusedKind @_ @_ @_ @(nthU [] Zero) sig Zero CAHere kr2 of
                                                                                                            Refl ->
                                                                                                                joinNomKVal
                                                                                                                    (TCoArr k1 k1' t1 s1 r1)
                                                                                                                    (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) r2) eta))
                                                                                                                    ( joinNomNode
                                                                                                                        (Succ (Succ (Succ (Succ Zero))))
                                                                                                                        Zero
                                                                                                                        [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy s1), UBind (eraseTy r1)]
                                                                                                                        [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy t2), UNom (eraseTy s2), UBind (eraseTy r2)]
                                                                                                                        (ACons2 (joinNomNom jk1) (ACons2 (joinNomNom jk2) (ACons2 (joinNomNom j1) (ACons2 (joinNomNom j2) (ACons2 (joinNomBind jr) ANil2)))))
                                                                                                                    )
completeCoKindDevoid sig rt g (CoFix ca _) ws lr wg (DCFix ada _) (CFix da ka1 ka2 _ _ _) (KTm (TyFix _ _) rt1 _) (KTm (TyFix _ _) rt2 _) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case relIdem g of
            Refl -> case (kindUnique (runtimeTypeKind rt1) (relWkKind g ka1), kindUnique (runtimeTypeKind rt2) (relWkKind g ka2)) of
                (Refl, Refl) -> joinNomKVal a1 a2 (completeNDevoid sig rt g ca ws lr wg ada da)
completeCoKindDevoid sig rt g (CoLet _ ca _ cb) ws lr wg (DCLet _ _ adb) (CLet _ da ka1 _ _ _ _ db du1 fr1 _ du2 fr2 _) (KTm d1 rt1 _) (KTm d2 rt2 _) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
                Is r1 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                    Is r2 -> case relIdem g of
                        Refl -> case d1 of
                            TyLet _ _ _ du1' _ _ -> case tyUnique du1' du1 of
                                Refl -> case d2 of
                                    TyLet _ _ _ du2' _ _ ->
                                        let du2Adj = adjustLamBodyTyFresh sig (relCtx g) a1 a2 ca (unreflect u2) r2 (relWkCo g da) (liftedResult (relWkKind g ka1)) du2 fr2
                                         in case tyUnique du2' du2Adj of
                                                Refl ->
                                                    let wg' = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka1))) wg
                                                        wgr' = relWfCtx (ETerm a1 : g) wg'
                                                     in case (typeRegularity sig (ETerm a1 : relCtx g) wgr' (unreflect u1) du1, typeRegularity sig (ETerm a1 : relCtx g) wgr' (unreflect u2) du2) of
                                                            (SomeRuntimeType rtu1, SomeRuntimeType rtu2) ->
                                                                case (kindOfD sig (relCtx g) (lowerTy r1) (runtimeTypeKind rt1), kindOfD sig (relCtx g) (lowerTy r2) (runtimeTypeKind rt2)) of
                                                                    (Is (KTy KClassSort h1Head), Is (KTy KClassSort h2Head)) ->
                                                                        case (lowerFresh r1 fr1, lowerFresh r2 fr2) of
                                                                            (Refl, Refl) ->
                                                                                case ( kindUnique (runtimeTypeKind (runtimeWk sig Zero (relCtx g) (lowerTy r1) InsZ rt1)) (runtimeTypeKind rtu1)
                                                                                     , kindUnique (runtimeTypeKind (runtimeWk sig Zero (relCtx g) (lowerTy r2) InsZ rt2)) (runtimeTypeKind rtu2)
                                                                                     ) of
                                                                                    (Refl, Refl) -> case (kindOfD sig (ETerm a1 : relCtx g) r1 (runtimeTypeKind rtu1), kindOfD sig (ETerm a1 : relCtx g) r2 (runtimeTypeKind rtu2)) of
                                                                                        (Is (KTy KClassSort hu1Head), Is (KTy KClassSort hu2Head)) ->
                                                                                            let h1' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u1) du1 rtu1
                                                                                                h2' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u2) du2 rtu2
                                                                                             in case coRegularity sig (ETerm a1 : g) cb ws wg' db of
                                                                                                    CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                                                        (Refl, Refl) ->
                                                                                                            let jk = completeCoKindDevoid sig rt (ETerm a1 : g) cb ws lr wg' adb db h1' h2'
                                                                                                                jh' = unJoinNomKTyValHead hu1Head hu2Head r1 r2 jk
                                                                                                                jr' = unJoinNomKTyVal hu1Head hu2Head r1 r2 jk
                                                                                                             in case (eraseShiftTy Zero h1Head, eraseShiftTy Zero h2Head) of
                                                                                                                    (Refl, Refl) -> case (substShiftU Zero (eraseTy unitBody) (eraseTy h1Head), substShiftU Zero (eraseTy unitBody) (eraseTy h2Head)) of
                                                                                                                        (Refl, Refl) -> case eraseLowerTy r1 of
                                                                                                                            Refl -> case eraseLowerTy r2 of
                                                                                                                                Refl ->
                                                                                                                                    joinNomKTyVal
                                                                                                                                        h1Head
                                                                                                                                        h2Head
                                                                                                                                        (lowerTy r1)
                                                                                                                                        (lowerTy r2)
                                                                                                                                        (joinNomSubst Zero (eraseTy unitBody) (eraseTy hu1Head) (eraseTy hu2Head) jh')
                                                                                                                                        (joinNomSubst Zero (eraseTy unitBody) (eraseTy r1) (eraseTy r2) jr')
completeCoKindDevoid sig rt g (CoAbsurd dr _ _) ws lr wg (DCAbsurd adr _ _) (CAbsurd ddr _ _ _ _ _ _) (KTm (TyAbsurd _ _ _) rt1 _) (KTm (TyAbsurd _ _ _) rt2 _) =
    case coEnds sig g dr ddr of
        Is2 r1 r2 -> case relIdem g of
            Refl -> case (kindOfD sig (relCtx g) r1 (runtimeTypeKind rt1), kindOfD sig (relCtx g) r2 (runtimeTypeKind rt2)) of
                (Is (KTy KClassSort h1), Is (KTy KClassSort h2)) ->
                    joinNomKTyVal
                        h1
                        h2
                        r1
                        r2
                        (unJoinNomKTySort h1 h2 (completeCoKindDevoid sig rt g dr ws lr wg adr ddr (runtimeTypeKind rt1) (runtimeTypeKind rt2)))
                        (completeNDevoid sig rt g dr ws lr wg adr ddr)
completeCoKindDevoid _ _ _ (CoTypeHead _ _) _ _ _ _ (CTypeHead _ _ _) (KTypeHead _) (KTypeHead _) = joinNomRefl
completeCoKindDevoid sig _ g (CoTypeHeadRep c) ws _ wg _ (CTypeHeadRep d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KTypeHead kr1) (KTypeHead kr2) -> case (kindUnique h1 kr1, kindUnique h2 kr2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoRepBoxed _) _ _ _ _ (CRepBoxed _ _ _) (KRepBoxed _) (KRepBoxed _) = joinNomRefl
completeCoKindDevoid sig _ g (CoRepBoxedLev c) ws _ wg _ (CRepBoxedLev d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KRepBoxed kl1) (KRepBoxed kl2) -> case (kindUnique h1 kl1, kindUnique h2 kl2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoRepTuple _) _ _ _ _ (CRepTuple _ _ _) (KRepTuple _) (KRepTuple _) = joinNomRefl
completeCoKindDevoid sig _ g (CoRepTupleNth _ c) ws _ wg _ (CRepTupleNth d l1 l2) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KRepTuple krs1) (KRepTuple krs2) ->
            case (kindUnique h1 (krepTysLookup krs1 l1), kindUnique h2 (krepTysLookup krs2 l2)) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoRepSum _) _ _ _ _ (CRepSum _ _ _) (KRepSum _) (KRepSum _) = joinNomRefl
completeCoKindDevoid sig _ g (CoRepSumNth _ c) ws _ wg _ (CRepSumNth d l1 l2) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KRepSum krs1) (KRepSum krs2) ->
            case (kindUnique h1 (krepTysLookup krs1 l1), kindUnique h2 (krepTysLookup krs2 l2)) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoStatePrim _) _ _ _ _ (CStatePrim _ _ _) (KStatePrim _) (KStatePrim _) = joinNomRefl
completeCoKindDevoid sig _ g (CoStatePrimDom c) ws _ wg _ (CStatePrimDom d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KStatePrim ks1) (KStatePrim ks2) -> case (kindUnique h1 ks1, kindUnique h2 ks2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoUTuple crs _) ws lr wg (DCUTuple adrs _) (CUTuple drs _ _ _) (KUTuple _) (KUTuple _) =
    case coEndsArgs sig g crs drs of
        Is2 rs1 rs2 ->
            let jRep =
                    joinNomNode
                        (Succ (Succ (Succ Zero)))
                        (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        (eraseNomTys rs1)
                        (eraseNomTys rs2)
                        (completeNNomArgsDevoid sig rt g crs ws lr wg adrs drs)
                jHead =
                    joinNomNode
                        (Succ (Succ (Succ Zero)))
                        (Succ (sortTag SortType))
                        [UNom (eraseTy (TRepTuple rs1))]
                        [UNom (eraseTy (TRepTuple rs2))]
                        (ACons2 (joinNomNom jRep) ANil2)
             in joinNomKTySort (TTypeHead SortType (TRepTuple rs1)) (TTypeHead SortType (TRepTuple rs2)) jHead
completeCoKindDevoid sig _ g (CoUTupleRepNth _ c) ws _ wg _ (CUTupleRepNth d l1 l2) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KUTuple ku1) (KUTuple ku2) ->
            case (kindUnique h1 (kutupleRepLookup ku1 l1), kindUnique h2 (kutupleRepLookup ku2 l2)) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoUTupleElemNth k c) ws lr wg (DCUTupleElemNth ad) (CUTupleElemNth d l1 l2) h1 h2 =
    case coEnds sig g c d of
        Is2 (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) -> case coRegularity sig g c ws wg d of
            CoEndKinds (KUTuple ku1) (KUTuple ku2) ->
                case (kutupleElemLookup rs1 ts1 ku1 l1, kutupleElemLookup rs2 ts2 ku2 l2) of
                    (KUTupleElemAt (Is r1) lr1 kt1, KUTupleElemAt (Is r2) lr2 kt2) ->
                        case (kindUnique h1 kt1, kindUnique h2 kt2) of
                            (Refl, Refl) ->
                                case nodeJoinNom
                                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs1))
                                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts1)
                                    ]
                                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs2))
                                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts2)
                                    ]
                                    (completeNDevoid sig rt g c ws lr wg ad d) of
                                    NodeJoinNom (ACons2 jr _) ->
                                        case nodeJoinNom (eraseTys rs1) (eraseTys rs2) (nomJoinNom jr) of
                                            NodeJoinNom ja -> case lookupErase lr1 of
                                                Refl -> case lookupErase lr2 of
                                                    Refl ->
                                                        let jHead =
                                                                joinNomNode
                                                                    (Succ (Succ (Succ Zero)))
                                                                    (Succ (sortTag SortType))
                                                                    [UNom (eraseTy r1)]
                                                                    [UNom (eraseTy r2)]
                                                                    (ACons2 (joinNomNom (joinNomNth ja k)) ANil2)
                                                         in joinNomKTySort (TTypeHead SortType r1) (TTypeHead SortType r2) jHead
completeCoKindDevoid sig rt g (CoUSum crs _) ws lr wg (DCUSum adrs _) (CUSum drs _ _ _) (KUSum _) (KUSum _) =
    case coEndsArgs sig g crs drs of
        Is2 rs1 rs2 ->
            let jRep =
                    joinNomNode
                        (Succ (Succ (Succ Zero)))
                        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        (eraseNomTys rs1)
                        (eraseNomTys rs2)
                        (completeNNomArgsDevoid sig rt g crs ws lr wg adrs drs)
                jHead =
                    joinNomNode
                        (Succ (Succ (Succ Zero)))
                        (Succ (sortTag SortType))
                        [UNom (eraseTy (TRepSum rs1))]
                        [UNom (eraseTy (TRepSum rs2))]
                        (ACons2 (joinNomNom jRep) ANil2)
             in joinNomKTySort (TTypeHead SortType (TRepSum rs1)) (TTypeHead SortType (TRepSum rs2)) jHead
completeCoKindDevoid sig _ g (CoUSumRepNth _ c) ws _ wg _ (CUSumRepNth d l1 l2) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KUSum ku1) (KUSum ku2) ->
            case (kindUnique h1 (kutupleRepLookup ku1 l1), kindUnique h2 (kutupleRepLookup ku2 l2)) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoUSumElemNth k c) ws lr wg (DCUSumElemNth ad) (CUSumElemNth d l1 l2) h1 h2 =
    case coEnds sig g c d of
        Is2 (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) -> case coRegularity sig g c ws wg d of
            CoEndKinds (KUSum ku1) (KUSum ku2) ->
                case (kutupleElemLookup rs1 ts1 ku1 l1, kutupleElemLookup rs2 ts2 ku2 l2) of
                    (KUTupleElemAt (Is r1) lr1 kt1, KUTupleElemAt (Is r2) lr2 kt2) ->
                        case (kindUnique h1 kt1, kindUnique h2 kt2) of
                            (Refl, Refl) ->
                                case nodeJoinNom
                                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs1))
                                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts1)
                                    ]
                                    [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs2))
                                    , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts2)
                                    ]
                                    (completeNDevoid sig rt g c ws lr wg ad d) of
                                    NodeJoinNom (ACons2 jr _) ->
                                        case nodeJoinNom (eraseTys rs1) (eraseTys rs2) (nomJoinNom jr) of
                                            NodeJoinNom ja -> case lookupErase lr1 of
                                                Refl -> case lookupErase lr2 of
                                                    Refl ->
                                                        let jHead =
                                                                joinNomNode
                                                                    (Succ (Succ (Succ Zero)))
                                                                    (Succ (sortTag SortType))
                                                                    [UNom (eraseTy r1)]
                                                                    [UNom (eraseTy r2)]
                                                                    (ACons2 (joinNomNom (joinNomNth ja k)) ANil2)
                                                         in joinNomKTySort (TTypeHead SortType r1) (TTypeHead SortType r2) jHead
completeCoKindDevoid _ _ _ (CoSizeUp _) _ _ _ _ (CSizeUp _ _ _) (KSizeUp _) (KSizeUp _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeUpDom c) ws _ wg _ (CSizeUpDom d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeUp hi1) (KSizeUp hi2) -> case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeMax _ _) _ _ _ _ (CSizeMax _ _ _ _ _ _) (KSizeMax _ _) (KSizeMax _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeFin _) _ _ _ _ (CSizeFin _ _ _) (KSizeFin _) (KSizeFin _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeFinDom c) ws _ wg _ (CSizeFinDom d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeFin hi1) (KSizeFin hi2) -> case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeLt _ _ _) _ _ _ _ (CSizeLt _ _ _ _ _ _) (KSizeLt _ _) (KSizeLt _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeLe _ _ _) _ _ _ _ (CSizeLe _ _ _ _ _ _) (KSizeLe _ _) (KSizeLe _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeOrdL c) ws _ wg _ (CSizeOrdLtL d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeLt hi1 _) (KSizeLt hi2 _) -> case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoSizeOrdL c) ws lr wg (DCSizeOrdL ad) (CSizeOrdLeL d) h1 h2 =
    case coEnds sig g c d of
        Is2 (TSizeLe s1 i1 j1) (TSizeLe s2 i2 j2) ->
            case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g c ws lr wg ad d) of
                NodeJoinNom _ -> case sizeSortTagInj s1 s2 Refl of
                    Refl -> case coRegularity sig g c ws wg d of
                        CoEndKinds (KSizeLe hi1 _) (KSizeLe hi2 _) ->
                            case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoSizeOrdR c) ws lr wg (DCSizeOrdR ad) (CSizeOrdLtR d) h1 h2 =
    case coEnds sig g c d of
        Is2 (TSizeLt s1 i1 j1) (TSizeLt s2 i2 j2) ->
            case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g c ws lr wg ad d) of
                NodeJoinNom _ -> case sizeSortTagInj s1 s2 Refl of
                    Refl -> case coRegularity sig g c ws wg d of
                        CoEndKinds (KSizeLt _ hj1) (KSizeLt _ hj2) ->
                            case (kindUnique h1 hj1, kindUnique h2 hj2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoSizeOrdR c) ws lr wg (DCSizeOrdR ad) (CSizeOrdLeR d) h1 h2 =
    case coEnds sig g c d of
        Is2 (TSizeLe s1 i1 j1) (TSizeLe s2 i2 j2) ->
            case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g c ws lr wg ad d) of
                NodeJoinNom _ -> case sizeSortTagInj s1 s2 Refl of
                    Refl -> case coRegularity sig g c ws wg d of
                        CoEndKinds (KSizeLe _ hj1) (KSizeLe _ hj2) ->
                            case (kindUnique h1 hj1, kindUnique h2 hj2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeSub _ _) _ _ _ _ (CSizeSub _ _ _ _ _ _) (KSizeSub _ _) (KSizeSub _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeSubL c) ws _ wg _ (CSizeSubL d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeSub ha1 _) (KSizeSub ha2 _) -> case (kindUnique h1 ha1, kindUnique h2 ha2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoSizeSubR c) ws _ wg _ (CSizeSubR d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeSub _ hb1) (KSizeSub _ hb2) -> case (kindUnique h1 hb1, kindUnique h2 hb2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoDelayed _ _ _) _ _ _ _ (CDelayed _ _ _ _ _ _ _ _) (KDelayed _ _ _) (KDelayed _ _ _) = joinNomRefl
completeCoKindDevoid sig rt g (CoDelayedSize r) ws lr wg (DCDelayedSize ad) (CDelayedSize d) h1 h2 =
    case rcoEnds sig g r d of
        Is2 u1 u2 -> case delayedFullParts (Is u1) of
            DelayedFullParts s1 mf1 i1 f1 -> case delayedFullParts (Is u2) of
                DelayedFullParts s2 mf2 i2 f2 ->
                    case nodeJoinRepSucc sig rt [UNom (eraseTy mf1), UNom (eraseTy i1), UNom (eraseTy f1)] [UNom (eraseTy mf2), UNom (eraseTy i2), UNom (eraseTy f2)] (completeRDevoid sig rt g r ws lr wg ad d) of
                        NodeJoinRepSucc _ -> case sizeSortTagInj s1 s2 Refl of
                            Refl -> case rcoRegularity sig g r ws wg d of
                                CoEndKinds (KDelayed _ hi1 _) (KDelayed _ hi2 _) ->
                                    case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoDelayedFn r) ws lr wg (DCDelayedFn ad) (CDelayedFn d) h1 h2 =
    case rcoEnds sig g r d of
        Is2 u1 u2 -> case delayedFullParts (Is u1) of
            DelayedFullParts _ mf1 i1 f1 -> case delayedFullParts (Is u2) of
                DelayedFullParts _ mf2 i2 f2 -> case rcoRegularity sig g r ws wg d of
                    CoEndKinds (KDelayed _ _ hf1) (KDelayed _ _ hf2) ->
                        case (kindUnique h1 hf1, kindUnique h2 hf2) of
                            (Refl, Refl) ->
                                case nodeJoinRepSucc sig rt [UNom (eraseTy mf1), UNom (eraseTy i1), UNom (eraseTy f1)] [UNom (eraseTy mf2), UNom (eraseTy i2), UNom (eraseTy f2)] (completeRDevoid sig rt g r ws lr wg ad d) of
                                    NodeJoinRepSucc (ACons2 jmf _) ->
                                        joinNomNode
                                            (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                                            (Succ (Succ Zero))
                                            [UNom (eraseTy mf1), eraseKind (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize), UBind (eraseKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))]
                                            [UNom (eraseTy mf2), eraseKind (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize), UBind (eraseKind (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))]
                                            (ACons2 (joinNomNom (nomJoinFromRep jmf)) (ACons2 joinNomRefl (ACons2 joinNomRefl ANil2)))
completeCoKindDevoid _ _ _ (CoSizeArr _ _) _ _ _ _ (CSizeArr _ _ _ _ _ _) (KSizeArr _ _) (KSizeArr _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeArrDom r) ws _ wg _ (CSizeArrDom d) h1 h2 =
    case rcoRegularity sig g r ws wg d of
        CoEndKinds (KSizeArr hp1 _) (KSizeArr hp2 _) -> case (kindUnique h1 hp1, kindUnique h2 hp2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoSizeArrCod c) ws _ wg _ (CSizeArrCod d) h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeArr _ hb1) (KSizeArr _ hb2) -> case (kindUnique h1 hb1, kindUnique h2 hb2) of (Refl, Refl) -> joinNomRefl

-- | Unconditional Lemma C.62 part 2: endpoints of any nominal coercion in a coercion-free context have nominally joinable kinds.
completeCoKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    HasKind sig (relCtx g) t1 k1 ->
    HasKind sig (relCtx g) t2 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeCoKind sig rt g co ws lr wg nc = completeCoKindDevoid sig rt g co ws lr wg (noCoerDevoid g nc co)

-- | Extract the multiplicity kinding from a kinded function type.
funMultKind :: FunView t tm mp a b -> HasKind sig g t k -> HasKind sig g mp (KVal TMultiplicity)
funMultKind OrdinaryFun (KArr _ kmp _ _ _ _) = kmp
funMultKind RetainedFun (KPi _ kmp _ _) = kmp

-- | Nominal completeness helper for 'CFieldR' (nominal slot extraction from a representational coercion).
completeFieldNomDevoid ::
    forall d ks cs slots k f u1 u2 ts1 ts2 t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoidR g rco ->
    RCoHas sig g rco u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    sameLenKinds ks ts1 :~: True ->
    SlotAt slots k f RNom ->
    SlotsOkM Irrel sig g slots xs kos es (tyArgs (revTys ts1)) ->
    instSlotAt slots k (tyArgs (revTys ts1)) xs kos es :~: Just t1 ->
    instSlotAt
        slots
        k
        (tyArgs (revTys ts2))
        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        :~: Just t2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2)
completeFieldNomDevoid sig rt g j xs kos es rco ws lr@(MkLeastRoles rsig _) wg ad d eqSp1 eqSp2 ld lc slK sa slotsOk eq1 eq2 = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 d' ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case tConSpineSound u1 eqSp1 of
                Refl -> case tConSpineSound u2 eqSp2 of
                    Refl -> case eraseTConApp d' ts1 of
                        Refl -> case eraseTConApp d' ts2 of
                            Refl -> case algKinds sig ld of
                                Is ks' -> case slotVal sig ld lc sa of
                                    Is2 slots _ -> case eraseRevTys ts1 of
                                        Refl -> case eraseRevTys ts2 of
                                            Refl -> case rolesAlgAt rsig ld of
                                                RolesDeclAt lrs rks rcons -> case rolesOfLookup rt lrs of
                                                    Refl ->
                                                        let slU = sameLenKindsToU ks' ts1 rks slK
                                                         in case nodeJoinRepData
                                                                sig
                                                                rt
                                                                d'
                                                                d'
                                                                (eraseTys ts1)
                                                                (eraseTys ts2)
                                                                ld
                                                                ld
                                                                (completeRDevoid sig rt g rco ws lr wg ad d) of
                                                                NodeJoinRepData jaParams ->
                                                                    unJRNom
                                                                        ( completeSlotRole
                                                                            sig
                                                                            rt
                                                                            (revRoles (rolesOf rt d'))
                                                                            slots
                                                                            (revTys ts1)
                                                                            (revTys ts2)
                                                                            xs
                                                                            (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                            kos
                                                                            (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                            es
                                                                            (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                            (sameLenURev (rolesOf rt d') (eraseTys ts1) slU)
                                                                            (roleConAt rcons lc)
                                                                            sa
                                                                            (joinRoleArgsRev (rolesOf rt d') slU jaParams)
                                                                            (erasePushXsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                            (erasePushEsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                            eq1
                                                                            eq2
                                                                        )
                                                                NodeJoinRepDataOver eqF1 _ ->
                                                                    case sameLenToPrefix (rolesOf rt d') (eraseTys ts1) slU of
                                                                        Refl -> case eqF1 of {}

-- | Representational completeness helper for 'RCField'.
completeFieldRepDevoid ::
    forall d ks cs slots f r u1 u2 ts1 ts2 t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoidR g rco ->
    RCoHas sig g rco u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    sameLenKinds ks ts1 :~: True ->
    SlotAt slots k f r ->
    SlotsOkM Irrel sig g slots xs kos es (tyArgs (revTys ts1)) ->
    instSlotAt slots k (tyArgs (revTys ts1)) xs kos es :~: Just t1 ->
    instSlotAt
        slots
        k
        (tyArgs (revTys ts2))
        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        :~: Just t2 ->
    JoinRep sig rt (eraseTy t1) (eraseTy t2)
completeFieldRepDevoid sig rt g j k xs kos es rco ws lr@(MkLeastRoles rsig _) wg ad d eqSp1 eqSp2 ld lc slK sa slotsOk eq1 eq2 = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 d' ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case tConSpineSound u1 eqSp1 of
                Refl -> case tConSpineSound u2 eqSp2 of
                    Refl -> case eraseTConApp d' ts1 of
                        Refl -> case eraseTConApp d' ts2 of
                            Refl -> case algKinds sig ld of
                                Is ks' -> case slotVal sig ld lc sa of
                                    Is2 slots _ -> case eraseRevTys ts1 of
                                        Refl -> case eraseRevTys ts2 of
                                            Refl -> case rolesAlgAt rsig ld of
                                                RolesDeclAt lrs rks rcons -> case rolesOfLookup rt lrs of
                                                    Refl ->
                                                        let slU = sameLenKindsToU ks' ts1 rks slK
                                                         in case nodeJoinRepData
                                                                sig
                                                                rt
                                                                d'
                                                                d'
                                                                (eraseTys ts1)
                                                                (eraseTys ts2)
                                                                ld
                                                                ld
                                                                (completeRDevoid sig rt g rco ws lr wg ad d) of
                                                                NodeJoinRepData jaParams -> case slotAtRole sa of
                                                                    Is r0 -> case justVal (instSlotAt slots k (tyArgs (revTys ts1)) xs kos es) eq1 of
                                                                        Is t1' -> case justVal
                                                                            ( instSlotAt
                                                                                slots
                                                                                k
                                                                                (tyArgs (revTys ts2))
                                                                                (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                                (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                                (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                            )
                                                                            eq2 of
                                                                            Is t2' ->
                                                                                unJRRep
                                                                                    ( joinRoleGe
                                                                                        sig
                                                                                        rt
                                                                                        r0
                                                                                        RRep
                                                                                        (eraseTy t1')
                                                                                        (eraseTy t2')
                                                                                        (slotAtGeRep sa)
                                                                                        ( completeSlotRole
                                                                                            sig
                                                                                            rt
                                                                                            (revRoles (rolesOf rt d'))
                                                                                            slots
                                                                                            (revTys ts1)
                                                                                            (revTys ts2)
                                                                                            xs
                                                                                            (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                                            kos
                                                                                            (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                                            es
                                                                                            (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                                            (sameLenURev (rolesOf rt d') (eraseTys ts1) slU)
                                                                                            (roleConAt rcons lc)
                                                                                            sa
                                                                                            (joinRoleArgsRev (rolesOf rt d') slU jaParams)
                                                                                            (erasePushXsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                                            (erasePushEsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                                            eq1
                                                                                            eq2
                                                                                        )
                                                                                    )
                                                                NodeJoinRepDataOver eqF1 _ ->
                                                                    case sameLenToPrefix (rolesOf rt d') (eraseTys ts1) slU of
                                                                        Refl -> case eqF1 of {}

-- | Completeness for representational coercions almost devoid of every coercion variable in @g@.
completeRDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoidR g rco ->
    RCoHas sig g rco t1 t2 ->
    JoinRep sig rt (eraseTy t1) (eraseTy t2)
completeRDevoid sig rt g (RCoReplay _ _ orig current) _ _ _ _ (RCReplay _ observed dOrig _ _ trace) = case typeOfD sig g orig dOrig of
    Is (TExists _ k b) -> case observed of
        BareWitness _ -> case current of
            EPack _ w e -> case eraseInstTy b w of
                Refl -> case eraseInstTy b (THidden orig) of
                    Refl -> revealedField sig rt g orig current w e b trace Refl
        CastWitness _ _ -> case current of
            ECastR pkg@(EPack (TExists _ k1 _) w e) co -> revealedAdjustedField sig rt g orig current k (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) pkg co) w e b trace Refl
completeRDevoid sig rt g (RCoPackPush _ _ pkg@(EPack (TExists f k1 b1) w _) co) ws lr wg (DRCPackPush ad) (RCPackKind _ _ _ dc) = case rcoEnds sig g co dc of
    Is2 _ (TExists h k2 b2) ->
        let agreement = packageAgreement sig rt f k1 b1 h k2 b2 (completeRDevoid sig rt g co ws lr wg ad dc)
         in markerJoin sig rt k1 k2 agreement
completeRDevoid sig rt g (RCoPackPush _ _ pkg@(EPack (TExists f k1 b1) w _) co) ws lr wg (DRCPackPush ad) (RCPackField _ _ _ _ dc) = case rcoEnds sig g co dc of
    Is2 _ (TExists h k2 b2) ->
        let agreement = packageAgreement sig rt f k1 b1 h k2 b2 (completeRDevoid sig rt g co ws lr wg ad dc)
            marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
         in instantiatedPayload sig rt b1 b2 w (adjustPackWitness k2 w marker) agreement (erasedPackWitness k2 w marker)
completeRDevoid _ _ _ (RCoRefl _) _ _ _ _ (RCRefl _) = joinRepRefl
completeRDevoid sig rt g (RCoSym rco) ws lr wg (DRCSym ad) (RCSym c) = joinRepSym (completeRDevoid sig rt g rco ws lr wg ad c)
completeRDevoid sig rt g (RCoTrans r1 r2) ws lr@(MkLeastRoles rsig _) wg (DRCTrans ad1 ad2) (RCTrans d1 d2) = case rcoEnds sig g r1 d1 of
    Is2 _ m -> joinRepTrans sig rt rsig (eraseTy m) (completeRDevoid sig rt g r1 ws lr wg ad1 d1) (completeRDevoid sig rt g r2 ws lr wg ad2 d2)
completeRDevoid sig rt g (RCoRCoArrL rco) ws lr wg (DRCRCoArrL ad) (RCCoArrLR r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case rcoArrParts (Is u1) of
        RCoArrParts t1 t2 b1 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseTy t1, eraseTy t2, UBind (eraseTy b1)]
                    [eraseTy v1, eraseTy v2, UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg ad r) of
                    NodeJoinRepSucc (ACons2 j1 _) -> j1
completeRDevoid sig rt g (RCoRCoArrR rco) ws lr wg (DRCRCoArrR ad) (RCCoArrRR r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case rcoArrParts (Is u1) of
        RCoArrParts t1 t2 b1 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseTy t1, eraseTy t2, UBind (eraseTy b1)]
                    [eraseTy v1, eraseTy v2, UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg ad r) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 j2 _)) -> j2
completeRDevoid _ _ g (RCoVar _) _ _ _ (DRCVar eq) (RCVar l) = devoidLookupR g l eq
completeRDevoid sig rt g (RCoSub co) ws lr wg (DRCSub ad) (RCSub c) = case coEnds sig g co c of
    Is2 u1 u2 -> joinNomToRep sig rt (eraseTy u1) (eraseTy u2) (completeNDevoid sig rt g co ws lr wg ad c)
completeRDevoid sig rt _ (RCoNew d ts) _ (MkLeastRoles rsig _) _ _ (RCNew ld kargs) = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl _ rep -> case rolesNewAt rsig ld of
            RolesNewAt lrs rks _ -> case rolesOfLookup rt lrs of
                Refl -> case eraseTConApp d ts of
                    Refl -> case eraseSubstParams (revTys ts) rep of
                        Refl -> case eraseRevTys ts of
                            Refl ->
                                let sl = kargsRoleKindsSameLen kargs rks
                                 in joinRepStep
                                        ( PRNew
                                            (uConSpineConApp d (eraseTys ts))
                                            ld
                                            sl
                                            (parRoleArgsRefl sig rt (rolesOf rt d) (eraseTys ts) (sameLenToPrefix (rolesOf rt d) (eraseTys ts) sl))
                                        )
completeRDevoid sig rt g (RCoArr tm m cpi c1 c2) ws lr wg (DRCArr adpi ad1 ad2) (RCArr _ dpi _ _ d1 (RuntimeType _ ka1) _ d2 (RuntimeType _ kb1) _) = case coEnds sig g cpi dpi of
    Is2 p1 p2 -> case rcoEnds sig g c1 d1 of
        Is2 a1 a2 -> case rcoEnds sig g c2 d2 of
            Is2 b1 b2 -> case (kindOfD sig g a1 ka1, kindOfD sig g b1 kb1) of
                (Is (KTy KClassSort h1), Is (KTy KClassSort h2)) ->
                    joinFunRep
                        sig
                        rt
                        tm
                        VisibleClass
                        VisibleClass
                        (eraseTy m)
                        (eraseTy m)
                        (eraseTy p1)
                        (eraseTy p2)
                        (eraseTy h1)
                        (eraseTy h2)
                        (eraseTy h1)
                        (eraseTy h2)
                        (eraseTy a1)
                        (eraseTy a2)
                        (shiftU Zero (eraseTy b1))
                        (shiftU Zero (eraseTy b2))
                        joinNomRefl
                        (completeNDevoid sig rt g cpi ws lr wg adpi dpi)
                        joinNomRefl
                        joinNomRefl
                        (completeRDevoid sig rt g c1 ws lr wg ad1 d1)
                        (joinRepShift sig rt Zero (eraseTy b1) (eraseTy b2) (completeRDevoid sig rt g c2 ws lr wg ad2 d2))
completeRDevoid sig rt g (RCoAll tm m k r) ws lr wg (DRCAll ad) (RCAll _ wk _ _ d) = case rcoEnds sig (EType k : g) r d of
    Is2 b1 b2 ->
        joinRepNodeSucc
            sig
            rt
            (Succ Zero)
            (termModeTag tm)
            [UNom (eraseTy m), eraseKind k, UBind (eraseTy b1)]
            [UNom (eraseTy m), eraseKind k, UBind (eraseTy b2)]
            (ACons2 joinRepRefl (ACons2 joinRepRefl (ACons2 (joinRepBind (completeRDevoid sig rt (EType k : g) r ws lr (ExtendCtx (TypeEntry wk) wg) ad d)) ANil2)))
completeRDevoid sig rt g (RCoAllD tm cm kco rb) ws lr wg (DRCAllD adm adk adb) (RCAllD _ dm _ _ dk wk1 _ _ _ db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
            Is2 b1 b2 -> case eraseAdjustAllBody k1 kco b2 of
                Refl ->
                    joinRepNodeSucc
                        sig
                        rt
                        (Succ Zero)
                        (termModeTag tm)
                        [UNom (eraseTy mf1), eraseKind k1, UBind (eraseTy b1)]
                        [UNom (eraseTy mf2), eraseKind k2, UBind (eraseTy b2)]
                        ( ACons2
                            (joinRepNom (completeNDevoid sig rt g cm ws lr wg adm dm))
                            ( ACons2
                                (joinNomToRep sig rt (eraseKind k1) (eraseKind k2) (completeKCoDevoid sig rt g kco ws lr wg adk dk))
                                (ACons2 (joinRepBind (completeRDevoid sig rt (EType k1 : g) rb ws lr (ExtendCtx (TypeEntry wk1) wg) adb db)) ANil2)
                            )
                        )
completeRDevoid sig rt g (RCoExists flag co) ws lr wg (DRCExists ad) (RCExists d _ _) = case rcoEnds sig g co d of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 ->
                case nodeJoinRepSucc sig rt [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)] [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)] (completeRDevoid sig rt g co ws lr wg ad d) of
                    NodeJoinRepSucc (ACons2 _ args) -> joinRepNodeSucc sig rt (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (existsFlagTag flag) [eraseKind k1, UBind (eraseTy b1)] [eraseKind k2, UBind (eraseTy b2)] args
completeRDevoid sig rt g (RCoPi tm vl vr mp a co) ws lr wg (DRCPi ad) (RCPi origin _ ka _ _ d) = case rcoEnds sig (ERet a : g) co d of
    Is2 b1 b2 -> case eraseMkRetFun tm vl mp a b1 of
        Refl -> case eraseMkRetFun tm vr mp a b2 of
            Refl ->
                joinFunRep
                    sig
                    rt
                    tm
                    (retClass vl)
                    (retClass vr)
                    (UCon Zero (Succ Zero) [])
                    (UCon Zero (Succ Zero) [])
                    (eraseTy mp)
                    (eraseTy mp)
                    (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                    (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                    (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                    (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                    (eraseTy a)
                    (eraseTy a)
                    (eraseTy b1)
                    (eraseTy b2)
                    joinNomRefl
                    joinNomRefl
                    joinNomRefl
                    joinNomRefl
                    joinRepRefl
                    (completeRDevoid sig rt (ERet a : g) co ws lr (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) ad d)
completeRDevoid sig rt g (RCoPiD tm vl vr cpi c1 c2) ws lr wg (DRCPiD adpi ad1 ad2) (RCPiD origin dpi _ _ d1 ka1 _ _ _ d2) = case coEnds sig g cpi dpi of
    Is2 p1 p2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 ->
                let arg = ECast (EVar Zero) (CoSym (shiftCo Zero c1))
                 in case eraseMkRetFun tm vl p1 a1 b1 of
                        Refl -> case eraseMkRetFun tm vr p2 a2 (instTm (shiftTy (Succ Zero) b2) arg) of
                            Refl -> case eraseInstTm (shiftTy (Succ Zero) b2) arg of
                                Refl -> case eraseShiftTy (Succ Zero) b2 of
                                    Refl -> case substSelfShiftU Zero (eraseTy b2) of
                                        Refl ->
                                            joinFunRep
                                                sig
                                                rt
                                                tm
                                                (retClass vl)
                                                (retClass vr)
                                                (UCon Zero (Succ Zero) [])
                                                (UCon Zero (Succ Zero) [])
                                                (eraseTy p1)
                                                (eraseTy p2)
                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                                (eraseTy a1)
                                                (eraseTy a2)
                                                (eraseTy b1)
                                                (eraseTy b2)
                                                joinNomRefl
                                                (completeNDevoid sig rt g cpi ws lr wg adpi dpi)
                                                joinNomRefl
                                                joinNomRefl
                                                (joinNomToRep sig rt (eraseTy a1) (eraseTy a2) (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                                                (completeRDevoid sig rt (ERet a1 : g) c2 ws lr (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) ad2 d2)
completeRDevoid sig rt g (RCoCon d rargs) ws lr@(MkLeastRoles _ rmin) wg (DRCCon adargs) (RCCon rsig' l' args _ _) =
    case rcoArgsEnds sig g rargs args of
        Is2 ts1 ts2 -> case eraseTConApp d ts1 of
            Refl -> case eraseTConApp d ts2 of
                Refl ->
                    joinRepCon
                        sig
                        rt
                        d
                        (eraseTys ts1)
                        (eraseTys ts2)
                        (completeRArgsDevoid sig rt g (rolesOf rt d) rargs ws lr wg adargs (roleTableLeLookup rt d (rmin rsig') l') args)
completeRDevoid sig rt g (RCoApp r1 c2) ws lr wg (DRCApp ad1 ad2) (RCApp d1 d2 _ _) = case rcoEnds sig g r1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            joinRepTyApp
                sig
                rt
                (eraseTy f1)
                (eraseTy f2)
                (eraseTy a1)
                (eraseTy a2)
                (completeRDevoid sig rt g r1 ws lr wg ad1 d1)
                (completeNDevoid sig rt g c2 ws lr wg ad2 d2)
completeRDevoid sig rt g (RCoDom co) ws lr wg (DRCDom ad) (RCDom c) = case rcoEnds sig g co c of
    Is2 u1 u2 -> case funJoinsRep sig rt u1 u2 OrdinaryFun OrdinaryFun (completeRDevoid sig rt g co ws lr wg ad c) of
        FunJoins _ _ _ _ _ ja _ -> ja
completeRDevoid sig rt g (RCoSoloField rco) ws lr wg (DRCSoloField ad) (RCSoloField _ _ d) = case rcoEnds sig g rco d of
    Is2 (TSolo a) (TSolo b) ->
        case nodeJoinRepSucc sig rt [eraseTy a] [eraseTy b] (completeRDevoid sig rt g rco ws lr wg ad d) of
            NodeJoinRepSucc (ACons2 field ANil2) -> field
completeRDevoid sig rt g (RCoCod co) ws lr wg (DRCCod ad) (RCCod c) = case rcoEnds sig g co c of
    Is2 (TArr tm1 m1 p1 h1a h2a a1 b1) (TArr tm2 m2 p2 h1b h2b a2 b2) -> case funJoinsRep sig rt (TArr tm1 m1 p1 h1a h2a a1 b1) (TArr tm2 m2 p2 h1b h2b a2 b2) OrdinaryFun OrdinaryFun (completeRDevoid sig rt g co ws lr wg ad c) of
        FunJoins _ _ _ _ _ _ jb -> case eraseShiftTy Zero b1 of
            Refl -> case eraseShiftTy Zero b2 of
                Refl -> case substShiftU Zero (UVar Zero) (eraseTy b1) of
                    Refl -> case substShiftU Zero (UVar Zero) (eraseTy b2) of
                        Refl -> joinRepSubst sig rt Zero (UVar Zero) (shiftU Zero (eraseTy b1)) (shiftU Zero (eraseTy b2)) jb
completeRDevoid sig rt g (RCoInst rco t) ws lr wg (DRCInst ad) (RCInst c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
                    [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg ad c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                        case eraseInstTy b1 t of
                            Refl -> case eraseInstTy b2 t of
                                Refl -> joinRepSubst sig rt Zero (eraseTy t) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeRDevoid sig rt g (RCoInstK rco t) ws lr wg (DRCInstK ad) (RCInstK c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
                    [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg ad c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                        case eraseInstTy b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco))))) of
                            Refl -> case eraseUnreflect t of
                                Refl -> case eraseInstTy b2 t of
                                    Refl -> joinRepSubst sig rt Zero (eraseTy t) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeRDevoid sig rt g (RCoInstArr rco t) ws lr wg (DRCInstArr ad) (RCInstArr _ c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
                    [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg ad c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                        case eraseInstTy b1 (TCast t (KCoSym (KCoAllDom rco))) of
                            Refl -> case eraseInstTy b2 t of
                                Refl -> joinRepSubst sig rt Zero (eraseTy t) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeRDevoid sig rt g (RCoPiDom co) ws lr wg (DRCPiDom ad) (RCPiDom c) = case rcoEnds sig g co c of
    Is2 u1 u2 -> case funJoinsRep sig rt u1 u2 RetainedFun RetainedFun (completeRDevoid sig rt g co ws lr wg ad c) of
        FunJoins _ _ _ _ _ ja _ -> ja
completeRDevoid sig rt g (RCoFunDom rco) ws lr wg (DRCFunDom ad) (RCFunDom v1 v2 c) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case funJoinsRep sig rt u1 u2 v1 v2 (completeRDevoid sig rt g rco ws lr wg ad c) of
        FunJoins _ _ _ _ _ ja _ -> ja
completeRDevoid sig rt g (RCoFunInst rco e) ws lr wg (DRCFunInst ad) (RCFunInst v1 v2 c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case funJoinsRep sig rt u1 u2 v1 v2 (completeRDevoid sig rt g rco ws lr wg ad c) of
        FunJoins (Is b1) (Is b2) _ _ _ _ jb -> case eraseInstTm b1 (ECastR e (RCoSym (RCoFunDom rco))) of
            Refl -> case eraseInstTm b2 e of
                Refl -> joinRepSubst sig rt Zero (eraseE e) (eraseTy b1) (eraseTy b2) jb
completeRDevoid sig rt g (RCoInstR rco e) ws lr wg (DRCInstR ad) (RCInstR c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case funJoinsRep sig rt u1 u2 RetainedFun RetainedFun (completeRDevoid sig rt g rco ws lr wg ad c) of
        FunJoins (Is b1) (Is b2) _ _ _ _ jb -> case eraseInstTm b1 (ECastR e (RCoSym (RCoPiDom rco))) of
            Refl -> case eraseInstTm b2 e of
                Refl -> joinRepSubst sig rt Zero (eraseE e) (eraseTy b1) (eraseTy b2) jb
completeRDevoid sig rt g (RCoCoInst rco co) ws lr wg (DRCCoInst ad _) (RCCoInst c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case coArrFullParts (Is u1) of
        CoArrFullParts k1 k1' t1 t2 b1 -> case coArrFullParts (Is u2) of
            CoArrFullParts k2 k2' v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseKind k1), UNom (eraseKind k1'), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                    [UNom (eraseKind k2), UNom (eraseKind k2'), UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg ad c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 jb _))))) ->
                        case eraseInstCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))) of
                            Refl -> case eraseInstCo b2 co of
                                Refl -> joinRepSubst sig rt Zero (nthU [] Zero) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeRDevoid sig rt g (RCoRCoInst rco co) ws lr wg (DRCRCoInst ad _) (RCCoInstR c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case rcoArrParts (Is u1) of
        RCoArrParts t1 t2 b1 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseTy t1, eraseTy t2, UBind (eraseTy b1)]
                    [eraseTy v1, eraseTy v2, UBind (eraseTy b2)]
                    (completeRDevoid sig rt g rco ws lr wg ad c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                        case eraseInstRCo b1 (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco)))) of
                            Refl -> case eraseInstRCo b2 co of
                                Refl -> joinRepSubst sig rt Zero (nthU [] Zero) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeRDevoid sig rt g (RCoField j k xs kos es rco) ws lr wg (DRCField _ ad) (RCField d eq1 eq2 ld lc slK _ sa slotsOk eqL eqR) =
    completeFieldRepDevoid sig rt g j k xs kos es rco ws lr wg ad d eq1 eq2 ld lc slK sa slotsOk eqL eqR
completeRDevoid sig rt g (RCoSizeArr c1 r2) ws lr wg (DRCSizeArr ad1 ad2) (RCSizeArr d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case rcoEnds sig g r2 d2 of
        Is2 b1 b2 ->
            joinRepNodeSucc
                sig
                rt
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))
                Zero
                [UNom (eraseTy p1), eraseTy b1]
                [UNom (eraseTy p2), eraseTy b2]
                ( ACons2
                    (joinRepNom (completeNDevoid sig rt g c1 ws lr wg ad1 d1))
                    (ACons2 (completeRDevoid sig rt g r2 ws lr wg ad2 d2) ANil2)
                )
completeRDevoid sig rt g (RCoSizeArrCod rco) ws lr wg (DRCSizeArrCod ad) (RCSizeArrCod d) = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case sizeArrParts (Is u1) of
        SizeArrParts p1 b1 -> case sizeArrParts (Is u2) of
            SizeArrParts p2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy p1), eraseTy b1]
                    [UNom (eraseTy p2), eraseTy b2]
                    (completeRDevoid sig rt g rco ws lr wg ad d) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 jb _)) -> jb
completeRDevoid sig rt g (RCoUTuple rs rcos) ws lr wg (DRCUTuple adrs) (RCUTuple drs _ _) = case rcoListEnds sig g rcos drs of
    Is2 ts1 ts2 ->
        joinRepNodeSucc
            sig
            rt
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))
            Zero
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts2)
            ]
            ( ACons2
                joinRepRefl
                ( ACons2
                    ( joinRepNodeSucc
                        sig
                        rt
                        (Succ (Succ Zero))
                        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                        (eraseTys ts1)
                        (eraseTys ts2)
                        (completeRListDevoid sig rt g rcos ws lr wg adrs drs)
                    )
                    ANil2
                )
            )
completeRDevoid sig rt g (RCoUTupleElem k rco) ws lr wg (DRCUTupleElem ad) (RCUTupleElem d l1 l2) = case rcoEnds sig g rco d of
    Is2 (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        case nodeJoinRepSucc
            sig
            rt
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts2)
            ]
            (completeRDevoid sig rt g rco ws lr wg ad d) of
            NodeJoinRepSucc (ACons2 _ (ACons2 jt _)) ->
                case nodeJoinRepSucc sig rt (eraseTys ts1) (eraseTys ts2) jt of
                    NodeJoinRepSucc ja -> case lookupErase l1 of
                        Refl -> case lookupErase l2 of
                            Refl -> joinRepNth ja k
completeRDevoid sig rt g (RCoUSum rs rcos) ws lr wg (DRCUSum adrs) (RCUSum drs _ _) = case rcoListEnds sig g rcos drs of
    Is2 ts1 ts2 ->
        joinRepNodeSucc
            sig
            rt
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))
            Zero
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts2)
            ]
            ( ACons2
                joinRepRefl
                ( ACons2
                    ( joinRepNodeSucc
                        sig
                        rt
                        (Succ (Succ Zero))
                        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                        (eraseTys ts1)
                        (eraseTys ts2)
                        (completeRListDevoid sig rt g rcos ws lr wg adrs drs)
                    )
                    ANil2
                )
            )
completeRDevoid sig rt g (RCoUSumElem k rco) ws lr wg (DRCUSumElem ad) (RCUSumElem d l1 l2) = case rcoEnds sig g rco d of
    Is2 (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        case nodeJoinRepSucc
            sig
            rt
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts2)
            ]
            (completeRDevoid sig rt g rco ws lr wg ad d) of
            NodeJoinRepSucc (ACons2 _ (ACons2 jt _)) ->
                case nodeJoinRepSucc sig rt (eraseTys ts1) (eraseTys ts2) jt of
                    NodeJoinRepSucc ja -> case lookupErase l1 of
                        Refl -> case lookupErase l2 of
                            Refl -> joinRepNth ja k

-- | Extract the endpoints of a representational coercion list.
rcoListEnds ::
    foreach (sig :: Sig) (g :: List Entry) (rcos :: List RCo) ->
    RCoList sig g rcos ts1 ts2 ->
    Is2 ts1 ts2
rcoListEnds _ _ [] RCoListNil = Is2 [] []
rcoListEnds sig g (r : rs) (RCoListCons dr drs) = case rcoEnds sig g r dr of
    Is2 t1 t2 -> case rcoListEnds sig g rs drs of
        Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)

-- | 'completeRDevoid' on each representational coercion of a list.
completeRListDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rcos :: List RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    DevoidRCos (coerMask g) rcos ->
    RCoList sig g rcos ts1 ts2 ->
    JoinArgsRep sig rt (eraseTys ts1) (eraseTys ts2)
completeRListDevoid _ _ _ [] _ _ _ DRCsNil RCoListNil = ANil2
completeRListDevoid sig rt g (r : rs) ws lr wg (DRCsCons ad ads) (RCoListCons dr drs) =
    ACons2 (completeRDevoid sig rt g r ws lr wg ad dr) (completeRListDevoid sig rt g rs ws lr wg ads drs)

-- | Extract the k-th representational join from a list of joins.
joinRepNth :: JoinArgsRep sig rt as bs -> foreach (k :: Nat) -> JoinRep sig rt (nthU as k) (nthU bs k)
joinRepNth ANil2 _ = joinRepRefl
joinRepNth (ACons2 j _) Zero = j
joinRepNth (ACons2 _ rest) (Succ k) = joinRepNth rest k

-- | Completeness for representational coercions in any well-formed context with no coercion variables.
completeR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco t1 t2 ->
    JoinRep sig rt (eraseTy t1) (eraseTy t2)
completeR sig rt g rco ws lr wg nc = completeRDevoid sig rt g rco ws lr wg (noCoerDevoidR g nc rco)

-- | 'completeRDevoid' on the role-tagged arguments of 'RCoCon'.
completeRArgsDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rs :: List Role) (rargs :: List RArg) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    DevoidRArgs (coerMask g) rargs ->
    RolesLe rs rs' ->
    RCoArgs sig g rargs rs' ts1 ts2 ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2)
completeRArgsDevoid _ _ _ _ [] _ _ _ DRAsNil _ RCoArgsNil = JRANil
completeRArgsDevoid _ _ _ [] (_ : _) _ _ _ _ ListLENil args = case args of {}
completeRArgsDevoid sig rt g (RPhant : rs) (_ : rargs) ws lr wg (DRAsCons _ adrest) (ListLECons _ restLe) args = case args of
    RCoArgsNom _ rest -> JRACons JRPhant (completeRArgsDevoid sig rt g rs rargs ws lr wg adrest restLe rest)
    RCoArgsRep _ rest -> JRACons JRPhant (completeRArgsDevoid sig rt g rs rargs ws lr wg adrest restLe rest)
    RCoArgsPhant rest -> JRACons JRPhant (completeRArgsDevoid sig rt g rs rargs ws lr wg adrest restLe rest)
completeRArgsDevoid sig rt g (RRep : rs) (rarg : rargs) ws lr wg (DRAsCons adarg adrest) (ListLECons (MkRoleLe ge) restLe) args = case args of
    RCoArgsNom c rest -> case rarg of
        RANom co -> case adarg of
            DRANom adco -> case coEnds sig g co c of
                Is2 u1 u2 ->
                    JRACons
                        (JRRep (joinNomToRep sig rt (eraseTy u1) (eraseTy u2) (completeNDevoid sig rt g co ws lr wg adco c)))
                        (completeRArgsDevoid sig rt g rs rargs ws lr wg adrest restLe rest)
    RCoArgsRep r rest -> case rarg of
        RARep rco -> case adarg of
            DRARep adrco ->
                JRACons
                    (JRRep (completeRDevoid sig rt g rco ws lr wg adrco r))
                    (completeRArgsDevoid sig rt g rs rargs ws lr wg adrest restLe rest)
    RCoArgsPhant _ -> case ge of {}
completeRArgsDevoid sig rt g (RNom : rs) (rarg : rargs) ws lr wg (DRAsCons adarg adrest) (ListLECons (MkRoleLe ge) restLe) args = case args of
    RCoArgsNom c rest -> case rarg of
        RANom co -> case adarg of
            DRANom adco ->
                JRACons
                    (JRNom (completeNDevoid sig rt g co ws lr wg adco c))
                    (completeRArgsDevoid sig rt g rs rargs ws lr wg adrest restLe rest)
    RCoArgsRep _ _ -> case ge of {}
    RCoArgsPhant _ -> case ge of {}

--------------------------------------------------------------------------------
-- Consistency corollaries
--------------------------------------------------------------------------------

-- | A 'TCast'-headed spine stays 'IsCastSpine' under any accumulator.
tConSpineAccCast ::
    foreach (t :: Ty) (acc1 :: List Ty) (acc2 :: List Ty) ->
    tConSpineAcc t acc1 :~: IsCastSpine ->
    tConSpineAcc t acc2 :~: IsCastSpine
tConSpineAccCast (TFam _ _) _ _ Refl = Refl
tConSpineAccCast (THidden _) _ _ Refl = Refl
tConSpineAccCast (TCast _ _) _ _ Refl = Refl
tConSpineAccCast (TCApp _ _) _ _ Refl = Refl
tConSpineAccCast (TApp f a) acc1 acc2 eq = tConSpineAccCast f (a : acc1) (a : acc2) eq
tConSpineAccCast (TPrim _) _ _ eq = case eq of {}
tConSpineAccCast (TSolo _) _ _ eq = case eq of {}
tConSpineAccCast (TVar _) _ _ eq = case eq of {}
tConSpineAccCast TMatchability _ _ eq = case eq of {}
tConSpineAccCast TMultiplicity _ _ eq = case eq of {}
tConSpineAccCast TMultOne _ _ eq = case eq of {}
tConSpineAccCast TMultMany _ _ eq = case eq of {}
tConSpineAccCast (TMultMul _ _) _ _ eq = case eq of {}
tConSpineAccCast (TArr _ _ _ _ _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TAll _ _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TExists _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TPi _ _ _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TCoArr _ _ _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TCoArrR _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TCon _) _ _ eq = case eq of {}
tConSpineAccCast (TPro _ _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TTm _) _ _ eq = case eq of {}
tConSpineAccCast TSort _ _ eq = case eq of {}
tConSpineAccCast (TTypeHead _ _) _ _ eq = case eq of {}
tConSpineAccCast TLevity _ _ eq = case eq of {}
tConSpineAccCast (TLevVal _) _ _ eq = case eq of {}
tConSpineAccCast TRuntimeRep _ _ eq = case eq of {}
tConSpineAccCast (TRepBoxed _) _ _ eq = case eq of {}
tConSpineAccCast (TRepScalar _) _ _ eq = case eq of {}
tConSpineAccCast (TRepTuple _) _ _ eq = case eq of {}
tConSpineAccCast (TRepSum _) _ _ eq = case eq of {}
tConSpineAccCast (TStatePrim _) _ _ eq = case eq of {}
tConSpineAccCast (TUnboxedTuple _ _) _ _ eq = case eq of {}
tConSpineAccCast (TUnboxedSum _ _) _ _ eq = case eq of {}
tConSpineAccCast TSize _ _ eq = case eq of {}
tConSpineAccCast TExtSize _ _ eq = case eq of {}
tConSpineAccCast TSize0 _ _ eq = case eq of {}
tConSpineAccCast (TSizeUp _) _ _ eq = case eq of {}
tConSpineAccCast (TSizeMax _ _) _ _ eq = case eq of {}
tConSpineAccCast (TSizeFin _) _ _ eq = case eq of {}
tConSpineAccCast TSizeInfty _ _ eq = case eq of {}
tConSpineAccCast (TSizeLt _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TSizeLe _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TSizeSub _ _) _ _ eq = case eq of {}
tConSpineAccCast (TDelayed _ _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TSizeArr _ _) _ _ eq = case eq of {}

-- | Closed spine classification for any type of arrow kind 'KFun'.
type ClosedFunSpine :: Ty -> Type
data ClosedFunSpine t where
    CFSCon :: foreach (d :: Nat) (ts :: List Ty) -> t :~: tConApp d ts -> ClosedFunSpine t
    CFSCast :: tConSpine t :~: IsCastSpine -> ClosedFunSpine t

-- | A closed function-kind head is a datatype, a cast, or an opaque private witness.
closedFunSpine ::
    forall sig m k1 k2.
    foreach (t :: Ty) ->
    HasKind sig [] t (KFun m k1 k2) ->
    ClosedFunSpine t
closedFunSpine (TVar _) (KVarT l _) = case l of {}
closedFunSpine (TCon d) (KCon _) = CFSCon d [] Refl
closedFunSpine (TApp f a) (KApp kf _ _) = case closedFunSpine f kf of
    CFSCon d ts Refl -> case applyTyArgsAppend (TCon d) ts [a] of
        Refl -> CFSCon d (appendTys ts [a]) Refl
    CFSCast eq -> CFSCast (tConSpineAccCast f [] [a] eq)
closedFunSpine (TCApp _ _) (KCApp _ _ _) = CFSCast Refl
closedFunSpine (THidden _) (KHidden TRKFun _) = CFSCast Refl
closedFunSpine (TCast _ _) (KCast _ _ _) = CFSCast Refl

-- | Open spine classification for any type of arrow kind 'KFun'.
type OpenFunSpine :: Ty -> Type
data OpenFunSpine t where
    OFSCon :: foreach (d :: Nat) (ts :: List Ty) -> t :~: tConApp d ts -> OpenFunSpine t
    OFSCast :: tConSpine t :~: IsCastSpine -> OpenFunSpine t
    OFSVar :: foreach (x :: Nat) (ts :: List Ty) -> t :~: applyTyArgs (TVar x) ts -> OpenFunSpine t

-- | An open function-kind head is a datatype, a cast/private witness, or a type variable spine.
openFunSpine ::
    forall sig g m k1 k2.
    foreach (t :: Ty) ->
    HasKind sig g t (KFun m k1 k2) ->
    OpenFunSpine t
openFunSpine (TVar x) (KVarT _ _) = OFSVar x [] Refl
openFunSpine (TCon d) (KCon _) = OFSCon d [] Refl
openFunSpine (TApp f a) (KApp kf _ _) = case openFunSpine f kf of
    OFSCon d ts Refl -> case applyTyArgsAppend (TCon d) ts [a] of
        Refl -> OFSCon d (appendTys ts [a]) Refl
    OFSCast eq -> OFSCast (tConSpineAccCast f [] [a] eq)
    OFSVar x ts Refl -> case applyTyArgsAppend (TVar x) ts [a] of
        Refl -> OFSVar x (appendTys ts [a]) Refl
openFunSpine (TCApp _ _) (KCApp _ _ _) = OFSCast Refl
openFunSpine (THidden _) (KHidden TRKFun _) = OFSCast Refl
openFunSpine (TCast _ _) (KCast _ _ _) = OFSCast Refl

-- | Result of 'openCon' and 'closedCon': the right type is either a spine of the same type constructor or a 'TCast' spine.
type JoinCon :: Nat -> Ty -> Type
data JoinCon d t2 where
    JoinCon :: foreach (ts2 :: List Ty) -> tConSpine t2 :~: IsConSpine d ts2 -> JoinCon d t2
    JoinConCast :: tConSpine t2 :~: IsCastSpine -> JoinCon d t2

-- | Consistency for datatype heads under coercion-free open nominal coercions (given inferred roles).
openConWith ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    foreach (co :: Co) (d :: Nat) (ts1 :: List Ty) ->
    CoHas sig g co (tConApp d ts1) t2 ->
    HasKind sig g t2 (KTy KClassSort (TTypeHead s rep)) ->
    JoinCon d t2
openConWith sig rt g ws lr wg nc co d ts1 dco kt2 = case coEnds sig g co dco of
    Is2 _ u2 -> case eraseTConApp d ts1 of
        Refl -> case kt2 of
            KVarT _ _ -> case u2 of
                TVar x -> conAppNotVarAppNom d (eraseTys ts1) x [] (completeN sig rt g co ws lr wg nc dco)
            KLevity -> conAppNotNodeSuccNom d (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco)
            KRuntimeRep -> conAppNotNodeSuccNom d (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco)
            KPrim -> conAppNotNodeSuccNom d (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco)
            KSolo _ -> case u2 of
                TSolo a -> conAppNotNodeSuccNom d (eraseTys ts1) [eraseTy a] (completeN sig rt g co ws lr wg nc dco)
            KStatePrim _ -> case u2 of
                TStatePrim s0 -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy s0)] (completeN sig rt g co ws lr wg nc dco)
            KUTuple _ -> case u2 of
                TUnboxedTuple rs ts ->
                    conAppNotNodeSuccNom
                        d
                        (eraseTys ts1)
                        [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs))
                        , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts)
                        ]
                        (completeN sig rt g co ws lr wg nc dco)
            KUSum _ -> case u2 of
                TUnboxedSum rs ts ->
                    conAppNotNodeSuccNom
                        d
                        (eraseTys ts1)
                        [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs))
                        , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts)
                        ]
                        (completeN sig rt g co ws lr wg nc dco)
            KMatchability -> conAppNotNodeSuccNom d (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco)
            KMultiplicity -> conAppNotNodeSuccNom d (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco)
            KArr _ _ _ _ _ _ -> case u2 of
                TArr _ m mp h1 h2 a b -> conAppNotNodeSuccNom d (eraseTys ts1) (funFields VisibleClass (eraseTy m) (eraseTy mp) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b))) (completeN sig rt g co ws lr wg nc dco)
            KAll _ _ _ -> case u2 of
                TAll _ m k b -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)] (completeN sig rt g co ws lr wg nc dco)
            KExists _ _ -> case u2 of
                TExists _ k b -> conAppNotNodeSuccNom d (eraseTys ts1) [eraseKind k, UBind (eraseTy b)] (completeN sig rt g co ws lr wg nc dco)
            KPi _ _ _ _ -> case u2 of
                TPi _ vis mp a b -> conAppNotNodeSuccNom d (eraseTys ts1) (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b)) (completeN sig rt g co ws lr wg nc dco)
            KCoArr _ _ _ _ _ -> case u2 of
                TCoArr k1 k2 x1 x2 b -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy x1), UNom (eraseTy x2), UBind (eraseTy b)] (completeN sig rt g co ws lr wg nc dco)
            KCoArrR _ _ _ -> case u2 of
                TCoArrR x1 x2 b -> conAppNotNodeSuccNom d (eraseTys ts1) [eraseTy x1, eraseTy x2, UBind (eraseTy b)] (completeN sig rt g co ws lr wg nc dco)
            KSize -> conAppNotNodeSuccNom d (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco)
            KExtSize -> conAppNotNodeSuccNom d (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco)
            KDelayed _ _ _ -> case u2 of
                TDelayed _ mf i f -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy mf), UNom (eraseTy i), UNom (eraseTy f)] (completeN sig rt g co ws lr wg nc dco)
            KSizeArr _ _ -> case u2 of
                TSizeArr p b -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy p), eraseTy b] (completeN sig rt g co ws lr wg nc dco)
            KSizeLt _ _ -> case u2 of
                TSizeLt _ i j -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy i), UNom (eraseTy j)] (completeN sig rt g co ws lr wg nc dco)
            KSizeLe _ _ -> case u2 of
                TSizeLe _ i j -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy i), UNom (eraseTy j)] (completeN sig rt g co ws lr wg nc dco)
            KSizeSub _ _ -> case u2 of
                TSizeSub a b -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy a), UNom (eraseTy b)] (completeN sig rt g co ws lr wg nc dco)
            KHidden _ _ -> JoinConCast Refl
            KFamily _ _ -> JoinConCast Refl
            KCApp _ _ _ -> JoinConCast Refl
            KCast _ _ _ -> JoinConCast Refl
            KCon _ -> case u2 of
                TCon d2 -> case conAppJoinNom d d2 (eraseTys ts1) [] (completeN sig rt g co ws lr wg nc dco) of
                    ConAppJoinNom _ -> JoinCon [] Refl
            KApp kf _ _ -> case u2 of
                TApp f a -> case openFunSpine f kf of
                    OFSCon d2 ts2' Refl -> case applyTyArgsAppend (TCon d2) ts2' [a] of
                        Refl -> case eraseTConApp d2 (appendTys ts2' [a]) of
                            Refl -> case conAppJoinNom d d2 (eraseTys ts1) (eraseTys (appendTys ts2' [a])) (completeN sig rt g co ws lr wg nc dco) of
                                ConAppJoinNom _ -> JoinCon (appendTys ts2' [a]) (tConSpineConApp d (appendTys ts2' [a]))
                    OFSCast eq -> JoinConCast (tConSpineAccCast f [] [a] eq)
                    OFSVar x ts2' Refl -> case applyTyArgsAppend (TVar x) ts2' [a] of
                        Refl -> case eraseApplyTyArgs (TVar x) (appendTys ts2' [a]) of
                            Refl -> conAppNotVarAppNom d (eraseTys ts1) x (eraseTys (appendTys ts2' [a])) (completeN sig rt g co ws lr wg nc dco)

-- | Consistency for datatype heads under coercion-free open nominal coercions.
openCon ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    WfCtx sig g ->
    NoCoer g ->
    foreach (co :: Co) (d :: Nat) (ts1 :: List Ty) ->
    CoHas sig g co (tConApp d ts1) t2 ->
    HasKind sig g t2 (KTy KClassSort (TTypeHead s rep)) ->
    JoinCon d t2
openCon sig g ws wg nc co d ts1 dco kt2 = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> openConWith sig rt g ws lr wg nc co d ts1 dco kt2

-- | Consistency for datatype heads under closed nominal coercions (given inferred roles).
closedConWith ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (co :: Co) (d :: Nat) (ts1 :: List Ty) ->
    CoHas sig [] co (tConApp d ts1) t2 ->
    HasKind sig [] t2 (KTy KClassSort (TTypeHead s rep)) ->
    JoinCon d t2
closedConWith sig rt ws lr = openConWith sig rt [] ws lr EmptyCtx NCNil

-- | Consistency for datatype heads under closed nominal coercions.
closedCon ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) (d :: Nat) (ts1 :: List Ty) ->
    CoHas sig [] co (tConApp d ts1) t2 ->
    HasKind sig [] t2 (KTy KClassSort (TTypeHead s rep)) ->
    JoinCon d t2
closedCon sig ws = openCon sig [] ws EmptyCtx NCNil

-- | Correspondence between a non-promoted 'TyHead' tag and its erased 'UNode' tag.
type NatTag :: Nat -> Nat -> Type
data NatTag h nt where
    NTPrim :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
    NTAll :: NatTag (Succ Zero) (Succ (Succ Zero))
    NTCoArr :: NatTag (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero))))
    NTCoArrR :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
    NTCon :: NatTag (Succ (Succ (Succ (Succ Zero)))) Zero
    NTMatchability :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
    NTExists :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
    NTMultiplicity :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))
    NTMultOne :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
    NTMultMul :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
    NTSize :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))
    NTExtSize :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))
    NTSize0 :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
    NTSizeUp :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
    NTSizeFin :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
    NTSizeInfty :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))
    NTSizeSub :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))
    NTSizeArr :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))
    NTLevity :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))
    NTRuntimeRep :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))
    NTRepScalar :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ Zero)))))
    NTStatePrim :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))
    NTUTuple :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))
    NTUSum :: NatTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))

-- | 'NatTag' is injective in the first index.
natTagInj :: NatTag h1 nt -> NatTag h2 nt -> h1 :~: h2
natTagInj NTMatchability NTMatchability = Refl
natTagInj NTPrim NTPrim = Refl
natTagInj NTAll NTAll = Refl
natTagInj NTExists NTExists = Refl
natTagInj NTCoArr NTCoArr = Refl
natTagInj NTCoArrR NTCoArrR = Refl
natTagInj NTCon NTCon = Refl
natTagInj NTMultiplicity NTMultiplicity = Refl
natTagInj NTMultOne NTMultOne = Refl
natTagInj NTMultMul NTMultMul = Refl
natTagInj NTSize NTSize = Refl
natTagInj NTExtSize NTExtSize = Refl
natTagInj NTSize0 NTSize0 = Refl
natTagInj NTSizeUp NTSizeUp = Refl
natTagInj NTSizeFin NTSizeFin = Refl
natTagInj NTSizeInfty NTSizeInfty = Refl
natTagInj NTSizeSub NTSizeSub = Refl
natTagInj NTSizeArr NTSizeArr = Refl
natTagInj NTLevity NTLevity = Refl
natTagInj NTRuntimeRep NTRuntimeRep = Refl
natTagInj NTRepScalar NTRepScalar = Refl
natTagInj NTStatePrim NTStatePrim = Refl
natTagInj NTUTuple NTUTuple = Refl
natTagInj NTUSum NTUSum = Refl

-- | Correspondence between sub-tag-indexed 'TyHead' tags and their erased 'UNode' tag and sub-tag.
type NatTagSub :: Nat -> Nat -> Nat -> Type
data NatTagSub h nt sub where
    NTMultMany :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (Succ (Succ (Succ Zero))) Zero
    NTTypeHeadType :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ Zero)
    NTTypeHeadConstraint :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ (Succ Zero))
    NTRepBoxed :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ (Succ (Succ Zero)))
    NTLevLifted :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero))))
    NTLevUnlifted :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ Zero)))))
    NTSort :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
    NTRepTuple :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
    NTRepSum :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))))) (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
    NTSizeLtFin :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) Zero
    NTSizeLtExt :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) (Succ Zero)
    NTSizeLeFin :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))) Zero
    NTSizeLeExt :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))) (Succ Zero)
    NTDelayedFin :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))) Zero
    NTDelayedExt :: NatTagSub (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))) (Succ Zero)

-- | 'NatTagSub' is injective in the first index.
natTagSubInj :: NatTagSub h1 nt sub -> NatTagSub h2 nt sub -> h1 :~: h2
natTagSubInj NTMultMany NTMultMany = Refl
natTagSubInj NTTypeHeadType NTTypeHeadType = Refl
natTagSubInj NTTypeHeadConstraint NTTypeHeadConstraint = Refl
natTagSubInj NTRepBoxed NTRepBoxed = Refl
natTagSubInj NTLevLifted NTLevLifted = Refl
natTagSubInj NTLevUnlifted NTLevUnlifted = Refl
natTagSubInj NTSort NTSort = Refl
natTagSubInj NTRepTuple NTRepTuple = Refl
natTagSubInj NTRepSum NTRepSum = Refl
natTagSubInj NTSizeLtFin NTSizeLtFin = Refl
natTagSubInj NTSizeLtExt NTSizeLtExt = Refl
natTagSubInj NTSizeLeFin NTSizeLeFin = Refl
natTagSubInj NTSizeLeExt NTSizeLeExt = Refl
natTagSubInj NTDelayedFin NTDelayedFin = Refl
natTagSubInj NTDelayedExt NTDelayedExt = Refl

-- | Plain 'NatTag' and sub-tag-indexed 'NatTagSub' use disjoint outer node tags.
natTagNotSub :: NatTag h1 nt -> NatTagSub h2 nt sub -> a
natTagNotSub nt sub = case nt of
    NTPrim -> case sub of {}
    NTAll -> case sub of {}
    NTCoArr -> case sub of {}
    NTCoArrR -> case sub of {}
    NTCon -> case sub of {}
    NTMatchability -> case sub of {}
    NTExists -> case sub of {}
    NTMultiplicity -> case sub of {}
    NTMultOne -> case sub of {}
    NTMultMul -> case sub of {}
    NTSize -> case sub of {}
    NTExtSize -> case sub of {}
    NTSize0 -> case sub of {}
    NTSizeUp -> case sub of {}
    NTSizeFin -> case sub of {}
    NTSizeInfty -> case sub of {}
    NTSizeSub -> case sub of {}
    NTSizeArr -> case sub of {}
    NTLevity -> case sub of {}
    NTRuntimeRep -> case sub of {}
    NTRepScalar -> case sub of {}
    NTStatePrim -> case sub of {}
    NTUTuple -> case sub of {}
    NTUSum -> case sub of {}

-- | Function classes used by the nominal apartness judgment.
type FunTag :: Nat -> VisibilityClass -> Type
data FunTag h vis where
    VisibleFun :: FunTag Zero VisibleClass
    InvisibleFun :: FunTag (Succ (Succ Zero)) InvisibleClass
    PrivateFun :: FunTag 10 DictionaryClass

-- | A compatible visibility class determines the same apartness tag.
funTagInj :: FunTag h1 vis -> FunTag h2 vis -> h1 :~: h2
funTagInj VisibleFun VisibleFun = Refl
funTagInj InvisibleFun InvisibleFun = Refl
funTagInj PrivateFun PrivateFun = Refl

-- | Erased outer shape of a type with a 'TyHead'.
type HeadForm :: Nat -> U -> Type
data HeadForm h u where
    HFFun :: Is v -> FunTag h v -> Is as -> HeadForm h (UNode (Succ Zero) d (UVisibility v : as))
    HFNode :: NatTag h nt -> Is as -> HeadForm h (UNode nt d as)
    HFNodeSub :: NatTagSub h nt sub -> Is as -> HeadForm h (UNode nt sub as)
    HFPro :: Is as -> HeadForm (Succ (Succ (Succ (Succ (Succ Zero))))) (UCon d i as)
    HFApp :: Is f -> Is a -> HeadForm (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (UTyApp f a)

-- | Compute the erased outer shape of a 'TyHead'.
headForm :: foreach (t :: Ty) -> TyHead t h -> HeadForm h (eraseTy t)
headForm TMatchability THMatchability = HFNode NTMatchability (Is [])
headForm TMultiplicity THMultiplicity = HFNode NTMultiplicity (Is [])
headForm TMultOne THMultOne = HFNode NTMultOne (Is [])
headForm TMultMany THMultMany = HFNodeSub NTMultMany (Is [])
headForm (TMultMul p q) THMultMul = HFNode NTMultMul (Is [UNom (eraseTy p), UNom (eraseTy q)])
headForm TSize THSize = HFNode NTSize (Is [])
headForm TExtSize THExtSize = HFNode NTExtSize (Is [])
headForm TSize0 THSize0 = HFNode NTSize0 (Is [])
headForm (TSizeUp i) THSizeUp = HFNode NTSizeUp (Is [UNom (eraseTy i)])
headForm (TSizeFin i) THSizeFin = HFNode NTSizeFin (Is [UNom (eraseTy i)])
headForm TSizeInfty THSizeInfty = HFNode NTSizeInfty (Is [])
headForm (TSizeLt SortSize i j) THSizeLtFin = HFNodeSub NTSizeLtFin (Is [UNom (eraseTy i), UNom (eraseTy j)])
headForm (TSizeLt SortExtSize i j) THSizeLtExt = HFNodeSub NTSizeLtExt (Is [UNom (eraseTy i), UNom (eraseTy j)])
headForm (TSizeLe SortSize i j) THSizeLeFin = HFNodeSub NTSizeLeFin (Is [UNom (eraseTy i), UNom (eraseTy j)])
headForm (TSizeLe SortExtSize i j) THSizeLeExt = HFNodeSub NTSizeLeExt (Is [UNom (eraseTy i), UNom (eraseTy j)])
headForm (TSizeSub a b) THSizeSub = HFNode NTSizeSub (Is [UNom (eraseTy a), UNom (eraseTy b)])
headForm (TDelayed SortSize mf i f) THDelayedFin = HFNodeSub NTDelayedFin (Is [UNom (eraseTy mf), UNom (eraseTy i), UNom (eraseTy f)])
headForm (TDelayed SortExtSize mf i f) THDelayedExt = HFNodeSub NTDelayedExt (Is [UNom (eraseTy mf), UNom (eraseTy i), UNom (eraseTy f)])
headForm (TSizeArr p b) THSizeArr = HFNode NTSizeArr (Is [UNom (eraseTy p), eraseTy b])
headForm TSort THSort = HFNodeSub NTSort (Is [])
headForm (TTypeHead SortType r) THTypeHeadType = HFNodeSub NTTypeHeadType (Is [UNom (eraseTy r)])
headForm (TTypeHead SortConstraint r) THTypeHeadConstraint = HFNodeSub NTTypeHeadConstraint (Is [UNom (eraseTy r)])
headForm TLevity THLevity = HFNode NTLevity (Is [])
headForm (TLevVal LevLifted) THLevLifted = HFNodeSub NTLevLifted (Is [])
headForm (TLevVal LevUnlifted) THLevUnlifted = HFNodeSub NTLevUnlifted (Is [])
headForm TRuntimeRep THRuntimeRep = HFNode NTRuntimeRep (Is [])
headForm (TRepBoxed l) THRepBoxed = HFNodeSub NTRepBoxed (Is [UNom (eraseTy l)])
headForm (TRepScalar _) THRepScalar = HFNode NTRepScalar (Is [])
headForm (TRepTuple rs) THRepTuple = HFNodeSub NTRepTuple (Is (eraseNomTys rs))
headForm (TRepSum rs) THRepSum = HFNodeSub NTRepSum (Is (eraseNomTys rs))
headForm (TStatePrim s) THStatePrim = HFNode NTStatePrim (Is [UNom (eraseTy s)])
headForm (TUnboxedTuple rs ts) THUTuple =
    HFNode
        NTUTuple
        ( Is
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts)
            ]
        )
headForm (TUnboxedSum rs ts) THUSum =
    HFNode
        NTUSum
        ( Is
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts)
            ]
        )
headForm (TArr _ m mp h1 h2 a b) THArr = HFFun (Is VisibleClass) VisibleFun (Is [UNom (eraseTy m), UNom (eraseTy mp), UNom (eraseTy h1), UNom (eraseTy h2), eraseTy a, UBind (shiftU Zero (eraseTy b))])
headForm (TAll _ m k b) THAll = HFNode NTAll (Is [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)])
headForm (TPrim _) THPrim = HFNode NTPrim (Is [])
headForm (TExists _ k b) THExists = HFNode NTExists (Is [eraseKind k, UBind (eraseTy b)])
headForm (TPi _ Required mp a b) THPi = HFFun (Is VisibleClass) VisibleFun (Is [UNom (UCon Zero (Succ Zero) []), UNom (eraseTy mp), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), eraseTy a, UBind (eraseTy b)])
headForm (TPi _ Specified mp a b) THPi = HFFun (Is InvisibleClass) InvisibleFun (Is [UNom (UCon Zero (Succ Zero) []), UNom (eraseTy mp), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), eraseTy a, UBind (eraseTy b)])
headForm (TPi _ Inferred mp a b) THPi = HFFun (Is InvisibleClass) InvisibleFun (Is [UNom (UCon Zero (Succ Zero) []), UNom (eraseTy mp), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), eraseTy a, UBind (eraseTy b)])
headForm (TPi _ Dictionary mp a b) THPi = HFFun (Is DictionaryClass) PrivateFun (Is [UNom (UCon Zero (Succ Zero) []), UNom (eraseTy mp), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), UNom (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), eraseTy a, UBind (eraseTy b)])
headForm (TCoArr k1 k2 t1 t2 b) THCoArr = HFNode NTCoArr (Is [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)])
headForm (TCoArrR t1 t2 b) THCoArrR = HFNode NTCoArrR (Is [eraseTy t1, eraseTy t2, UBind (eraseTy b)])
headForm (TCon _) THCon = HFNode NTCon (Is [])
headForm (TPro _ _ _ fs) THPro = HFPro (Is (eraseTys fs))
headForm (TApp f a) (THApp _) = HFApp (Is (eraseTy f)) (Is (eraseTy a))

-- | Refute nominal joinability of two types with distinct 'TyHead' tags.
apartHeadAbsurd ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    TyHead t1 h1 ->
    TyHead t2 h2 ->
    Neq h1 h2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2) ->
    a
apartHeadAbsurd t1 t2 h1 h2 neq j = case headForm t1 h1 of
    HFFun (Is v1) ft1 (Is as1) -> case headForm t2 h2 of
        HFFun (Is v2) ft2 (Is as2) -> case nodeJoinNom (UVisibility v1 : as1) (UVisibility v2 : as2) j of
            NodeJoinNom (ACons2 jv _) -> case visibilityJoinNomEq jv of
                Refl -> case funTagInj ft1 ft2 of Refl -> neqIrrefl neq
        HFNode nt2 (Is as2) -> case nodeJoinNom (UVisibility v1 : as1) as2 j of
            NodeJoinNom _ -> case nt2 of {}
        HFNodeSub nt2 (Is as2) -> case nodeJoinNom (UVisibility v1 : as1) as2 j of
            NodeJoinNom _ -> case nt2 of {}
        HFPro (Is as2) -> nodeNotConNom (UVisibility v1 : as1) as2 j
        HFApp _ _ -> tyAppNotNodeNom (UVisibility v1 : as1) (joinNomSym j)
    HFNode nt1 (Is as1) -> case headForm t2 h2 of
        HFFun (Is v) _ (Is as2) -> case nodeJoinNom as1 (UVisibility v : as2) j of
            NodeJoinNom _ -> case nt1 of {}
        HFNode nt2 (Is as2) -> case nodeJoinNom as1 as2 j of
            NodeJoinNom _ -> case natTagInj nt1 nt2 of
                Refl -> neqIrrefl neq
        HFNodeSub nt2 (Is as2) -> case nodeJoinNom as1 as2 j of
            NodeJoinNom _ -> natTagNotSub nt1 nt2
        HFPro (Is as2) -> nodeNotConNom as1 as2 j
        HFApp _ _ -> tyAppNotNodeNom as1 (joinNomSym j)
    HFNodeSub nt1 (Is as1) -> case headForm t2 h2 of
        HFFun (Is v) _ (Is as2) -> case nodeJoinNom as1 (UVisibility v : as2) j of
            NodeJoinNom _ -> case nt1 of {}
        HFNode nt2 (Is as2) -> case nodeJoinNom as1 as2 j of
            NodeJoinNom _ -> natTagNotSub nt2 nt1
        HFNodeSub nt2 (Is as2) -> case nodeJoinNom as1 as2 j of
            NodeJoinNom _ -> case natTagSubInj nt1 nt2 of
                Refl -> neqIrrefl neq
        HFPro (Is as2) -> nodeNotConNom as1 as2 j
        HFApp _ _ -> tyAppNotNodeNom as1 (joinNomSym j)
    HFPro (Is as1) -> case headForm t2 h2 of
        HFFun (Is v) _ (Is as2) -> nodeNotConNom (UVisibility v : as2) as1 (joinNomSym j)
        HFNode _ (Is as2) -> nodeNotConNom as2 as1 (joinNomSym j)
        HFNodeSub _ (Is as2) -> nodeNotConNom as2 as1 (joinNomSym j)
        HFPro _ -> neqIrrefl neq
        HFApp _ _ -> tyAppNotConNom as1 (joinNomSym j)
    HFApp _ _ -> case headForm t2 h2 of
        HFFun (Is v) _ (Is as2) -> tyAppNotNodeNom (UVisibility v : as2) j
        HFNode _ (Is as2) -> tyAppNotNodeNom as2 j
        HFNodeSub _ (Is as2) -> tyAppNotNodeNom as2 j
        HFPro (Is as2) -> tyAppNotConNom as2 j
        HFApp _ _ -> neqIrrefl neq

-- | An 'EAbsurd' in a coercion-free context is uninhabited (given inferred roles).
absurdOpenWith ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    foreach (co :: Co) ->
    CoHas sig g co t1 t2 ->
    Apart t1 t2 ->
    a
absurdOpenWith sig rt g ws lr wg nc co dco ap = case coEnds sig g co dco of
    Is2 u1 u2 -> case ap of
        ApartLit _ order -> case litJoinNom (completeN sig rt g co ws lr wg nc dco) of
            Refl -> case u1 of
                TTm (ELit a) -> case litLTIrrefl a of
                    Refl -> case order of
                        Left impossible -> case impossible of {}
                        Right impossible -> case impossible of {}
        ApartMatch neq -> case conJoinNom [] [] (completeN sig rt g co ws lr wg nc dco) of
            ConJoinNom _ -> neqIrrefl neq
        ApartScalarRep neq -> case nodeJoinNom [] [] (completeN sig rt g co ws lr wg nc dco) of
            NodeJoinNom _ -> neqIrrefl neq
        ApartArrMatch neq -> case u1 of
            TArr _ m p1 h1a h2a a b -> case u2 of
                TArr _ u p2 h1b h2b c d -> case nodeJoinNom
                    (funFields VisibleClass (eraseTy m) (eraseTy p1) (eraseTy h1a) (eraseTy h2a) (eraseTy a) (shiftU Zero (eraseTy b)))
                    (funFields VisibleClass (eraseTy u) (eraseTy p2) (eraseTy h1b) (eraseTy h2b) (eraseTy c) (shiftU Zero (eraseTy d)))
                    (completeN sig rt g co ws lr wg nc dco) of
                    NodeJoinNom (ACons2 _ (ACons2 flags _)) -> case conJoinNom [] [] (nomJoinNom flags) of
                        ConJoinNom _ -> neqIrrefl neq
        ApartArrMode neq -> case u1 of
            TArr _ m1 p1 h1a h2a a b -> case u2 of
                TArr _ m2 p2 h1b h2b c d -> case nodeJoinNom
                    (funFields VisibleClass (eraseTy m1) (eraseTy p1) (eraseTy h1a) (eraseTy h2a) (eraseTy a) (shiftU Zero (eraseTy b)))
                    (funFields VisibleClass (eraseTy m2) (eraseTy p2) (eraseTy h1b) (eraseTy h2b) (eraseTy c) (shiftU Zero (eraseTy d)))
                    (completeN sig rt g co ws lr wg nc dco) of
                    NodeJoinNom _ -> neqIrrefl neq
        ApartAllMode neq -> case u1 of
            TAll _ m1 k1 b1 -> case u2 of
                TAll _ m2 k2 b2 -> case nodeJoinNom
                    [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
                    [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
                    (completeN sig rt g co ws lr wg nc dco) of
                    NodeJoinNom _ -> neqIrrefl neq
        ApartPiMode neq -> case u1 of
            TPi _ v1 p1 a1 b1 -> case u2 of
                TPi _ v2 p2 a2 b2 -> case nodeJoinNom
                    (funFields (retClass v1) (UCon Zero (Succ Zero) []) (eraseTy p1) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a1) (eraseTy b1))
                    (funFields (retClass v2) (UCon Zero (Succ Zero) []) (eraseTy p2) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a2) (eraseTy b2))
                    (completeN sig rt g co ws lr wg nc dco) of
                    NodeJoinNom _ -> neqIrrefl neq
        ApartPro neq -> case proArgs (Is u1) of
            Is ts1 -> case proArgs (Is u2) of
                Is ts2 -> case conJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt g co ws lr wg nc dco) of
                    ConJoinNom _ -> neqIrrefl neq
        ApartCon neq -> case nodeJoinNom [] [] (completeN sig rt g co ws lr wg nc dco) of
            NodeJoinNom _ -> neqIrrefl neq
        ApartHead h1 h2 neq -> apartHeadAbsurd u1 u2 h1 h2 neq (completeN sig rt g co ws lr wg nc dco)

-- | An 'EAbsurd' in a coercion-free context is uninhabited.
absurdOpen ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    WfCtx sig g ->
    NoCoer g ->
    foreach (co :: Co) ->
    CoHas sig g co t1 t2 ->
    Apart t1 t2 ->
    a
absurdOpen sig g ws wg nc co dco ap = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> absurdOpenWith sig rt g ws lr wg nc co dco ap

-- | A closed 'EAbsurd' is uninhabited (given inferred roles).
absurdClosedWith ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (co :: Co) ->
    CoHas sig [] co t1 t2 ->
    Apart t1 t2 ->
    a
absurdClosedWith sig rt ws lr = absurdOpenWith sig rt [] ws lr EmptyCtx NCNil

-- | A closed 'EAbsurd' is uninhabited.
absurdClosed ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co t1 t2 ->
    Apart t1 t2 ->
    a
absurdClosed sig ws = absurdOpen sig [] ws EmptyCtx NCNil

-- | Consistency of promoted constructors: a closed nominal coercion equates their indices.
proIndex ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TPro d1 i1 us1 fs1) (TPro d2 i2 us2 fs2) ->
    i1 :~: i2
proIndex sig ws co c = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> case coEnds sig [] co c of
        Is2 u1 u2 -> case proArgs (Is u1) of
            Is fs1 -> case proArgs (Is u2) of
                Is fs2 -> case conJoinNom (eraseTys fs1) (eraseTys fs2) (completeN sig rt [] co ws lr EmptyCtx NCNil c) of
                    ConJoinNom _ -> Refl

-- | Extract 'SameKindTag' from representational joinability of erased kinds.
sameKindTagFromJoin ::
    foreach (sig :: Sig) (rt :: RoleTable) (k1 :: Kind) (k2 :: Kind) ->
    JoinRep sig rt (eraseKind k1) (eraseKind k2) ->
    SameKindTag k1 k2
sameKindTagFromJoin _ _ (KTy KClassSort _) (KTy KClassSort _) _ = SKTypeHead
sameKindTagFromJoin _ _ (KTy (KClassVal _) _) (KTy (KClassVal _) _) _ = SKTy
sameKindTagFromJoin _ _ (KFun _ _ _) (KFun _ _ _) _ = SKFun
sameKindTagFromJoin _ _ (KCoFun _ _ _) (KCoFun _ _ _) _ = SKCoFun
sameKindTagFromJoin sig rt (KTy KClassSort h1) (KTy (KClassVal h2) a2) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy h1)] [UNom (eraseTy h2), UNom (eraseTy a2)] jk of {}
sameKindTagFromJoin sig rt (KTy KClassSort h1) (KFun m2 k2a k2b) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy h1)] [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)] jk of {}
sameKindTagFromJoin sig rt (KTy KClassSort h1) (KCoFun t1 t2 k) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy h1)] [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)] jk of {}
sameKindTagFromJoin sig rt (KTy (KClassVal h1) a1) (KTy KClassSort h2) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy h1), UNom (eraseTy a1)] [UNom (eraseTy h2)] jk of {}
sameKindTagFromJoin sig rt (KTy (KClassVal h1) a1) (KFun m2 k2a k2b) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy h1), UNom (eraseTy a1)] [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)] jk of {}
sameKindTagFromJoin sig rt (KTy (KClassVal h1) a1) (KCoFun t1 t2 k) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy h1), UNom (eraseTy a1)] [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)] jk of {}
sameKindTagFromJoin sig rt (KFun m1 k1a k1b) (KTy KClassSort h2) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)] [UNom (eraseTy h2)] jk of {}
sameKindTagFromJoin sig rt (KFun m1 k1a k1b) (KTy (KClassVal h2) a2) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)] [UNom (eraseTy h2), UNom (eraseTy a2)] jk of {}
sameKindTagFromJoin sig rt (KFun m1 k1a k1b) (KCoFun t1 t2 k) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)] [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)] jk of {}
sameKindTagFromJoin sig rt (KCoFun t1 t2 k) (KTy KClassSort h2) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)] [UNom (eraseTy h2)] jk of {}
sameKindTagFromJoin sig rt (KCoFun t1 t2 k) (KTy (KClassVal h2) a2) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)] [UNom (eraseTy h2), UNom (eraseTy a2)] jk of {}
sameKindTagFromJoin sig rt (KCoFun t1 t2 k) (KFun m2 k2a k2b) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)] [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)] jk of {}

{- | Upgrade representational joinability of erased kinds to nominal joinability.
Every type embedded in a kind is wrapped in 'UNom', so representational steps
inside kinds coincide with nominal steps.
-}
kindJoinNomFromRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (k1 :: Kind) (k2 :: Kind) ->
    JoinRep sig rt (eraseKind k1) (eraseKind k2) ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
kindJoinNomFromRep sig rt k1 k2 jk = case sameKindTagFromJoin sig rt k1 k2 jk of
    SKTypeHead -> case k1 of
        KTy KClassSort h1 -> case k2 of
            KTy KClassSort h2 ->
                case nodeJoinRepSucc sig rt [UNom (eraseTy h1)] [UNom (eraseTy h2)] jk of
                    NodeJoinRepSucc (ACons2 jh ANil2) -> joinNomKTySort h1 h2 (nomJoinFromRep jh)
    SKTy -> case k1 of
        KTy (KClassVal h1) a1 -> case k2 of
            KTy (KClassVal h2) a2 ->
                case nodeJoinRepSucc sig rt [UNom (eraseTy h1), UNom (eraseTy a1)] [UNom (eraseTy h2), UNom (eraseTy a2)] jk of
                    NodeJoinRepSucc (ACons2 jh (ACons2 ja ANil2)) ->
                        joinNomKTyVal h1 h2 a1 a2 (nomJoinFromRep jh) (nomJoinFromRep ja)
    SKFun -> case k1 of
        KFun m1 a1 b1 -> case k2 of
            KFun m2 a2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy m1), eraseKind a1, UBind (eraseKind b1)]
                    [UNom (eraseTy m2), eraseKind a2, UBind (eraseKind b2)]
                    jk of
                    NodeJoinRepSucc (ACons2 jm (ACons2 ja (ACons2 jb ANil2))) ->
                        joinNomNode
                            (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                            (Succ (Succ Zero))
                            [UNom (eraseTy m1), eraseKind a1, UBind (eraseKind b1)]
                            [UNom (eraseTy m2), eraseKind a2, UBind (eraseKind b2)]
                            ( ACons2
                                (joinNomNom (nomJoinFromRep jm))
                                ( ACons2
                                    (kindJoinNomFromRep sig rt a1 a2 ja)
                                    (ACons2 (joinNomBind (kindJoinNomFromRep sig rt b1 b2 (bindJoinRep jb))) ANil2)
                                )
                            )
    SKCoFun -> case k1 of
        KCoFun t1 s1 b1 -> case k2 of
            KCoFun t2 s2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy t1), UNom (eraseTy s1), UBind (eraseKind b1)]
                    [UNom (eraseTy t2), UNom (eraseTy s2), UBind (eraseKind b2)]
                    jk of
                    NodeJoinRepSucc (ACons2 jt (ACons2 js (ACons2 jb ANil2))) ->
                        joinNomNode
                            (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                            (Succ (Succ (Succ Zero)))
                            [UNom (eraseTy t1), UNom (eraseTy s1), UBind (eraseKind b1)]
                            [UNom (eraseTy t2), UNom (eraseTy s2), UBind (eraseKind b2)]
                            ( ACons2
                                (joinNomNom (nomJoinFromRep jt))
                                ( ACons2
                                    (joinNomNom (nomJoinFromRep js))
                                    (ACons2 (joinNomBind (kindJoinNomFromRep sig rt b1 b2 (bindJoinRep jb))) ANil2)
                                )
                            )

-- | Representational equality of function kinds gives nominal agreement on matchability.
kindFunFlagJoin ::
    foreach (sig :: Sig) (rt :: RoleTable) (m1 :: Ty) (a1 :: Kind) (b1 :: Kind) (m2 :: Ty) (a2 :: Kind) (b2 :: Kind) ->
    JoinRep sig rt (eraseKind (KFun m1 a1 b1)) (eraseKind (KFun m2 a2 b2)) ->
    JoinNom sig (eraseTy m1) (eraseTy m2)
kindFunFlagJoin sig rt m1 a1 b1 m2 a2 b2 jk =
    case nodeJoinRepSucc
        sig
        rt
        [UNom (eraseTy m1), eraseKind a1, UBind (eraseKind b1)]
        [UNom (eraseTy m2), eraseKind a2, UBind (eraseKind b2)]
        jk of
        NodeJoinRepSucc (ACons2 jm _) -> nomJoinFromRep jm

-- | A coercion-free representational coercion between two 'TAll' types gives kinds with the same tag.
rOpenAllSameKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TAll tm1 m1 k1 b1) (TAll tm2 m2 k2 b2) ->
    SameKindTag k1 k2
rOpenAllSameKind sig rt g rco ws lr wg nc c = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts m1 k1 b1 -> case allParts (Is u2) of
            AllParts m2 k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
                    [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr wg nc c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 jk _)) -> sameKindTagFromJoin sig rt k1 k2 jk

-- | A closed representational coercion between two 'TAll' types gives kinds with the same tag.
rClosedAllSameKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll tm1 m1 k1 b1) (TAll tm2 m2 k2 b2) ->
    SameKindTag k1 k2
rClosedAllSameKind sig rt rco ws lr = rOpenAllSameKind sig rt [] rco ws lr EmptyCtx NCNil

-- | A coercion-free representational coercion between two algebraic datatypes equates them.
rOpenDataEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d1 ks1 cs1 ->
    LookupAlg sig d2 ks2 cs2 ->
    RCoHas sig g rco (tConApp d1 ts1) (tConApp d2 ts2) ->
    d1 :~: d2
rOpenDataEq sig rt g rco d1 ts1 d2 ts2 ws lr wg nc l1 l2 c = case eraseTConApp d1 ts1 of
    Refl -> case eraseTConApp d2 ts2 of
        Refl ->
            case nodeJoinRepData
                sig
                rt
                d1
                d2
                (eraseTys ts1)
                (eraseTys ts2)
                l1
                l2
                (completeR sig rt g rco ws lr wg nc c) of
                NodeJoinRepData _ -> Refl
                NodeJoinRepDataOver _ _ -> Refl

-- | A closed representational coercion between two algebraic datatypes equates them.
rClosedDataEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d1 ks1 cs1 ->
    LookupAlg sig d2 ks2 cs2 ->
    RCoHas sig [] rco (tConApp d1 ts1) (tConApp d2 ts2) ->
    d1 :~: d2
rClosedDataEq sig rt rco d1 ts1 d2 ts2 ws lr = rOpenDataEq sig rt [] rco d1 ts1 d2 ts2 ws lr EmptyCtx NCNil

-- | Rigid value type heads disjoint from matchability.
type NonMatchHead :: Ty -> Type
data NonMatchHead t where
    NMArr :: NonMatchHead (TArr tm mf mp h1 h2 a b)
    NMAll :: NonMatchHead (TAll tm mf k b)
    NMPi :: NonMatchHead (TPi tm vis mp a b)
    NMCoArr :: NonMatchHead (TCoArr k1 k2 a b c)
    NMCoArrR :: NonMatchHead (TCoArrR a b c)
    NMExists :: NonMatchHead (TExists f k b)
    NMMult :: NonMatchHead TMultiplicity
    NMSize :: NonMatchHead TSize
    NMExtSize :: NonMatchHead TExtSize
    NMDelayed :: NonMatchHead (TDelayed s mf i f)
    NMSizeArr :: NonMatchHead (TSizeArr p b)
    NMLevity :: NonMatchHead TLevity
    NMRuntimeRep :: NonMatchHead TRuntimeRep

-- | A coercion-free representational coercion cannot change matchability to one of these heads.
rOpenMatchNotHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco TMatchability t ->
    NonMatchHead t ->
    a
rOpenMatchNotHead sig rt g rco ws lr wg nc d h = case rcoEnds sig g rco d of
    Is2 TMatchability t -> case h of
        NMArr -> case t of
            TArr _ m mp h1 h2 a b -> case nodeJoinRepSucc sig rt [] (funFields VisibleClass (eraseTy m) (eraseTy mp) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b))) (completeR sig rt g rco ws lr wg nc d) of {}
        NMAll -> case t of
            TAll _ m k b -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMPi -> case t of
            TPi _ vis mp a b -> case nodeJoinRepSucc sig rt [] (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b)) (completeR sig rt g rco ws lr wg nc d) of {}
        NMCoArr -> case t of
            TCoArr k1 k2 a b c -> case nodeJoinRepSucc sig rt [] [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy a), UNom (eraseTy b), UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMCoArrR -> case t of
            TCoArrR a b c -> case nodeJoinRepSucc sig rt [] [eraseTy a, eraseTy b, UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMExists -> case t of
            TExists _ k b -> case nodeJoinRepSucc sig rt [] [eraseKind k, UBind (eraseTy b)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMMult -> case t of
            TMultiplicity -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMSize -> case t of
            TSize -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMExtSize -> case t of
            TExtSize -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMDelayed -> case t of
            TDelayed _ mf i f -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy mf), UNom (eraseTy i), UNom (eraseTy f)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMSizeArr -> case t of
            TSizeArr p b -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy p), eraseTy b] (completeR sig rt g rco ws lr wg nc d) of {}
        NMLevity -> case t of
            TLevity -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMRuntimeRep -> case t of
            TRuntimeRep -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}

-- | A closed representational coercion cannot change matchability to one of these heads.
rClosedMatchNotHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco TMatchability t ->
    NonMatchHead t ->
    a
rClosedMatchNotHead sig rt rco ws lr = rOpenMatchNotHead sig rt [] rco ws lr EmptyCtx NCNil

-- | An algebraic datatype cannot be representationally equal to matchability in a coercion-free context.
rOpenDataNotMatch ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) TMatchability ->
    a
rOpenDataNotMatch sig rt g rco d ts ws lr wg nc l co = case rcoEnds sig g rco co of
    Is2 _ TMatchability -> case eraseTConApp d ts of
        Refl -> nodeJoinRepDataSucc sig rt d (eraseTys ts) [] l (completeR sig rt g rco ws lr wg nc co)

-- | An algebraic datatype cannot be representationally equal to matchability.
rClosedDataNotMatch ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) TMatchability ->
    a
rClosedDataNotMatch sig rt rco d ts ws lr = rOpenDataNotMatch sig rt [] rco d ts ws lr EmptyCtx NCNil

-- | Rigid value type heads disjoint from multiplicity.
type NonMultHead :: Ty -> Type
data NonMultHead t where
    NMuMatchability :: NonMultHead TMatchability
    NMuPrim :: NonMultHead (TPrim p)
    NMuArr :: NonMultHead (TArr tm mf mp h1 h2 a b)
    NMuAll :: NonMultHead (TAll tm mf k b)
    NMuPi :: NonMultHead (TPi tm vis mp a b)
    NMuCoArr :: NonMultHead (TCoArr k1 k2 a b c)
    NMuCoArrR :: NonMultHead (TCoArrR a b c)
    NMuExists :: NonMultHead (TExists f k b)
    NMuSize :: NonMultHead TSize
    NMuExtSize :: NonMultHead TExtSize
    NMuDelayed :: NonMultHead (TDelayed s mf i f)
    NMuSizeArr :: NonMultHead (TSizeArr p b)
    NMuLevity :: NonMultHead TLevity
    NMuRuntimeRep :: NonMultHead TRuntimeRep

-- | A coercion-free representational coercion cannot change multiplicity to one of these heads.
rOpenMultNotHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco TMultiplicity t ->
    NonMultHead t ->
    a
rOpenMultNotHead sig rt g rco ws lr wg nc d h = case rcoEnds sig g rco d of
    Is2 TMultiplicity t -> case h of
        NMuMatchability -> case t of
            TMatchability -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuPrim -> case t of
            TPrim _ -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuArr -> case t of
            TArr _ m mp h1 h2 a b -> case nodeJoinRepSucc sig rt [] (funFields VisibleClass (eraseTy m) (eraseTy mp) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b))) (completeR sig rt g rco ws lr wg nc d) of {}
        NMuAll -> case t of
            TAll _ m k b -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuPi -> case t of
            TPi _ vis mp a b -> case nodeJoinRepSucc sig rt [] (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b)) (completeR sig rt g rco ws lr wg nc d) of {}
        NMuCoArr -> case t of
            TCoArr k1 k2 a b c -> case nodeJoinRepSucc sig rt [] [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy a), UNom (eraseTy b), UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuCoArrR -> case t of
            TCoArrR a b c -> case nodeJoinRepSucc sig rt [] [eraseTy a, eraseTy b, UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuExists -> case t of
            TExists _ k b -> case nodeJoinRepSucc sig rt [] [eraseKind k, UBind (eraseTy b)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuSize -> case t of
            TSize -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuExtSize -> case t of
            TExtSize -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuDelayed -> case t of
            TDelayed _ mf i f -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy mf), UNom (eraseTy i), UNom (eraseTy f)] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuSizeArr -> case t of
            TSizeArr p b -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy p), eraseTy b] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuLevity -> case t of
            TLevity -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NMuRuntimeRep -> case t of
            TRuntimeRep -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}

-- | A closed representational coercion cannot change multiplicity to one of these heads.
rClosedMultNotHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco TMultiplicity t ->
    NonMultHead t ->
    a
rClosedMultNotHead sig rt rco ws lr = rOpenMultNotHead sig rt [] rco ws lr EmptyCtx NCNil

-- | An algebraic datatype cannot be representationally equal to multiplicity in a coercion-free context.
rOpenDataNotMult ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) TMultiplicity ->
    a
rOpenDataNotMult sig rt g rco d ts ws lr wg nc l co = case rcoEnds sig g rco co of
    Is2 _ TMultiplicity -> case eraseTConApp d ts of
        Refl -> nodeJoinRepDataSucc sig rt d (eraseTys ts) [] l (completeR sig rt g rco ws lr wg nc co)

-- | An algebraic datatype cannot be representationally equal to multiplicity.
rClosedDataNotMult ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) TMultiplicity ->
    a
rClosedDataNotMult sig rt rco d ts ws lr = rOpenDataNotMult sig rt [] rco d ts ws lr EmptyCtx NCNil

{- | Rigid value type heads disjoint from primitive types.
A newtype's declared head does not establish this property.
-}
type NonPrimHead :: Ty -> Type
data NonPrimHead t where
    NPMatchability :: NonPrimHead TMatchability
    NPMult :: NonPrimHead TMultiplicity
    NPArr :: NonPrimHead (TArr tm mf mp h1 h2 a b)
    NPAll :: NonPrimHead (TAll tm mf k b)
    NPPi :: NonPrimHead (TPi tm vis mp a b)
    NPCoArr :: NonPrimHead (TCoArr k1 k2 a b c)
    NPCoArrR :: NonPrimHead (TCoArrR a b c)
    NPExists :: NonPrimHead (TExists f k b)
    NPSize :: NonPrimHead TSize
    NPExtSize :: NonPrimHead TExtSize
    NPDelayed :: NonPrimHead (TDelayed s mf i f)
    NPSizeArr :: NonPrimHead (TSizeArr p b)
    NPLevity :: NonPrimHead TLevity
    NPRuntimeRep :: NonPrimHead TRuntimeRep

-- | A coercion-free representational equality preserves the primitive type tag.
rOpenPrimEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TPrim p) (TPrim q) ->
    p :~: q
rOpenPrimEq sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TPrim p) (TPrim q) -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of
        NodeJoinRepSucc _ -> primitiveTagInj p q Refl

-- | A closed representational equality preserves the primitive type tag.
rClosedPrimEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TPrim p) (TPrim q) ->
    p :~: q
rClosedPrimEq sig rt rco ws lr = rOpenPrimEq sig rt [] rco ws lr EmptyCtx NCNil

-- | Recover a concrete PrimTy from its erasure tag.
primitiveAt :: Nat -> PrimTy
primitiveAt Zero = PInt
primitiveAt (Succ Zero) = PChar
primitiveAt (Succ (Succ Zero)) = PWord
primitiveAt (Succ (Succ (Succ Zero))) = PFloat
primitiveAt (Succ (Succ (Succ (Succ Zero)))) = PDouble
primitiveAt (Succ (Succ (Succ (Succ (Succ Zero))))) = PByteArray
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) = PUnit
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) = PAddr
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) = PInt8
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) = PInt16
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) = PInt32
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) = PInt64
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) = PWord8
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) = PWord16
primitiveAt (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) = PWord32
primitiveAt _ = PWord64

-- | The erasure tag identifies its source.
primitiveAtTag :: foreach (p :: PrimTy) -> primitiveAt (primTypeTag p) :~: p
primitiveAtTag PInt = Refl
primitiveAtTag PChar = Refl
primitiveAtTag PWord = Refl
primitiveAtTag PFloat = Refl
primitiveAtTag PDouble = Refl
primitiveAtTag PByteArray = Refl
primitiveAtTag PUnit = Refl
primitiveAtTag PAddr = Refl
primitiveAtTag PInt8 = Refl
primitiveAtTag PInt16 = Refl
primitiveAtTag PInt32 = Refl
primitiveAtTag PInt64 = Refl
primitiveAtTag PWord8 = Refl
primitiveAtTag PWord16 = Refl
primitiveAtTag PWord32 = Refl
primitiveAtTag PWord64 = Refl

-- | Equal erasure tags give equal primitive metadata.
primitiveTagInj :: foreach (p :: PrimTy) (q :: PrimTy) -> primTypeTag p :~: primTypeTag q -> p :~: q
primitiveTagInj p q Refl = case primitiveAtTag p of Refl -> case primitiveAtTag q of Refl -> Refl

{- | A primitive type cannot have a coercion-free representational equality to a
function, quantifier, or existential.
-}
rOpenPrimNotHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TPrim p) t ->
    NonPrimHead t ->
    a
rOpenPrimNotHead sig rt g rco ws lr wg nc d h = case rcoEnds sig g rco d of
    Is2 (TPrim _) t -> case h of
        NPMatchability -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NPMult -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NPArr -> case t of
            TArr _ m mp h1 h2 a b -> case nodeJoinRepSucc sig rt [] (funFields VisibleClass (eraseTy m) (eraseTy mp) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b))) (completeR sig rt g rco ws lr wg nc d) of {}
        NPAll -> case t of
            TAll _ m k b -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)] (completeR sig rt g rco ws lr wg nc d) of {}
        NPPi -> case t of
            TPi _ vis mp a b -> case nodeJoinRepSucc sig rt [] (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b)) (completeR sig rt g rco ws lr wg nc d) of {}
        NPCoArr -> case t of
            TCoArr k1 k2 a b c -> case nodeJoinRepSucc sig rt [] [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy a), UNom (eraseTy b), UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc d) of {}
        NPCoArrR -> case t of
            TCoArrR a b c -> case nodeJoinRepSucc sig rt [] [eraseTy a, eraseTy b, UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc d) of {}
        NPExists -> case t of
            TExists _ k b -> case nodeJoinRepSucc sig rt [] [eraseKind k, UBind (eraseTy b)] (completeR sig rt g rco ws lr wg nc d) of {}
        NPSize -> case t of
            TSize -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NPExtSize -> case t of
            TExtSize -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NPDelayed -> case t of
            TDelayed _ mf i f -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy mf), UNom (eraseTy i), UNom (eraseTy f)] (completeR sig rt g rco ws lr wg nc d) of {}
        NPSizeArr -> case t of
            TSizeArr p b -> case nodeJoinRepSucc sig rt [] [UNom (eraseTy p), eraseTy b] (completeR sig rt g rco ws lr wg nc d) of {}
        NPLevity -> case t of
            TLevity -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}
        NPRuntimeRep -> case t of
            TRuntimeRep -> case nodeJoinRepSucc sig rt [] [] (completeR sig rt g rco ws lr wg nc d) of {}

-- | Closed specialization of 'rOpenPrimNotHead'.
rClosedPrimNotHead ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TPrim p) t ->
    NonPrimHead t ->
    a
rClosedPrimNotHead sig rt rco ws lr = rOpenPrimNotHead sig rt [] rco ws lr EmptyCtx NCNil

-- | An algebraic datatype cannot be representationally equal to a primitive in a coercion-free context.
rOpenDataNotPrim ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (TPrim p) ->
    a
rOpenDataNotPrim sig rt g rco d ts ws lr wg nc l co = case rcoEnds sig g rco co of
    Is2 _ (TPrim _) -> case eraseTConApp d ts of
        Refl -> nodeJoinRepDataSucc sig rt d (eraseTys ts) [] l (completeR sig rt g rco ws lr wg nc co)

-- | An algebraic datatype cannot be representationally equal to a primitive.
rClosedDataNotPrim ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) (TPrim p) ->
    a
rClosedDataNotPrim sig rt rco d ts ws lr = rOpenDataNotPrim sig rt [] rco d ts ws lr EmptyCtx NCNil

-- | An algebraic datatype cannot be representationally equal to a variable-headed type application in a coercion-free context.
rOpenDataNotVarApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) (x :: Nat) (us :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (applyTyArgs (TVar x) us) ->
    r
rOpenDataNotVarApp sig rt g rco d ts x us ws lr wg nc ld c = case eraseTConApp d ts of
    Refl -> case eraseApplyTyArgs (TVar x) us of
        Refl -> nodeJoinRepDataNotVarApp sig rt d (eraseTys ts) x (eraseTys us) ld (completeR sig rt g rco ws lr wg nc c)

-- | An algebraic datatype is not representationally equal to an arrow type in a coercion-free context.
rOpenDataNotArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (TArr tm m1 mp1 h1 h2 a b) ->
    r
rOpenDataNotArr sig rt g rco d ts a b ws lr wg nc ld c = case rcoEnds sig g rco c of
    Is2 _ (TArr _ m mp h1 h2 _ _) -> case eraseTConApp d ts of
        Refl ->
            nodeJoinRepDataSucc
                sig
                rt
                d
                (eraseTys ts)
                (funFields VisibleClass (eraseTy m) (eraseTy mp) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b)))
                ld
                (completeR sig rt g rco ws lr wg nc c)

-- | An algebraic datatype is not representationally equal to an arrow type.
rClosedDataNotArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) (TArr tm m1 mp1 h1 h2 a b) ->
    r
rClosedDataNotArr sig rt rco d ts a b ws lr = rOpenDataNotArr sig rt [] rco d ts a b ws lr EmptyCtx NCNil

-- | An algebraic datatype is not representationally equal to a universal type in a coercion-free context.
rOpenDataNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) (k :: Kind) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (TAll tm m1 k b) ->
    r
rOpenDataNotAll sig rt g rco d ts k b ws lr wg nc ld c = case rcoEnds sig g rco c of
    Is2 _ (TAll _ m _ _) -> case eraseTConApp d ts of
        Refl ->
            nodeJoinRepDataSucc
                sig
                rt
                d
                (eraseTys ts)
                [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)]
                ld
                (completeR sig rt g rco ws lr wg nc c)

-- | An algebraic datatype is not representationally equal to a universal type.
rClosedDataNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (k :: Kind) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) (TAll tm m1 k b) ->
    r
rClosedDataNotAll sig rt rco d ts k b ws lr = rOpenDataNotAll sig rt [] rco d ts k b ws lr EmptyCtx NCNil

-- | An algebraic datatype is not representationally equal to an existential type in a coercion-free context.
rOpenDataNotExists ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) (k :: Kind) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (TExists flag k b) ->
    r
rOpenDataNotExists sig rt g rco d ts k b ws lr wg nc ld c = case eraseTConApp d ts of
    Refl ->
        nodeJoinRepDataSucc
            sig
            rt
            d
            (eraseTys ts)
            [eraseKind k, UBind (eraseTy b)]
            ld
            (completeR sig rt g rco ws lr wg nc c)

-- | An algebraic datatype is not representationally equal to an existential type.
rClosedDataNotExists ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (k :: Kind) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) (TExists flag k b) ->
    r
rClosedDataNotExists sig rt rco d ts k b ws lr = rOpenDataNotExists sig rt [] rco d ts k b ws lr EmptyCtx NCNil

-- | An algebraic datatype is not representationally equal to a dependent function type in a coercion-free context.
rOpenDataNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (TPi tm vis mp a b) ->
    r
rOpenDataNotPi sig rt g rco d ts a b ws lr wg nc ld c = case rcoEnds sig g rco c of
    Is2 _ (TPi _ vis mp _ _) -> case eraseTConApp d ts of
        Refl ->
            nodeJoinRepDataSucc
                sig
                rt
                d
                (eraseTys ts)
                (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b))
                ld
                (completeR sig rt g rco ws lr wg nc c)

-- | An algebraic datatype is not representationally equal to a dependent function type.
rClosedDataNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) (TPi tm vis mp a b) ->
    r
rClosedDataNotPi sig rt rco d ts a b ws lr = rOpenDataNotPi sig rt [] rco d ts a b ws lr EmptyCtx NCNil

-- | An algebraic datatype is not representationally equal to a coercion arrow type in a coercion-free context.
rOpenDataNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (TCoArr k1 k2 t1 t2 b) ->
    r
rOpenDataNotCoArr sig rt g rco d ts t1 t2 b ws lr wg nc ld c = case rcoEnds sig g rco c of
    Is2 _ (TCoArr k1 k2 _ _ _) -> case eraseTConApp d ts of
        Refl ->
            nodeJoinRepDataSucc
                sig
                rt
                d
                (eraseTys ts)
                [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)]
                ld
                (completeR sig rt g rco ws lr wg nc c)

-- | An algebraic datatype is not representationally equal to a coercion arrow type.
rClosedDataNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) (TCoArr k1 k2 t1 t2 b) ->
    r
rClosedDataNotCoArr sig rt rco d ts t1 t2 b ws lr = rOpenDataNotCoArr sig rt [] rco d ts t1 t2 b ws lr EmptyCtx NCNil

rOpenDataNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) (TCoArrR t1 t2 b) ->
    r
rOpenDataNotCoArrR sig rt g rco d ts t1 t2 b ws lr wg nc ld c = case eraseTConApp d ts of
    Refl ->
        nodeJoinRepDataSucc
            sig
            rt
            d
            (eraseTys ts)
            [eraseTy t1, eraseTy t2, UBind (eraseTy b)]
            ld
            (completeR sig rt g rco ws lr wg nc c)

rClosedDataNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) (TCoArrR t1 t2 b) ->
    r
rClosedDataNotCoArrR sig rt rco d ts t1 t2 b ws lr = rOpenDataNotCoArrR sig rt [] rco d ts t1 t2 b ws lr EmptyCtx NCNil

-- | Coercion-free representational equality keeps an existential distinct from an ordinary arrow.
rOpenExistsNotArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TExists flag k b) (TArr tm m1 mp1 h1 h2 a c) ->
    r
rOpenExistsNotArr sig rt g rco ws lr wg nc co = case rcoEnds sig g rco co of
    Is2 (TExists _ k b) (TArr _ m mp h1 h2 a c) ->
        case nodeJoinRepSucc sig rt [eraseKind k, UBind (eraseTy b)] (funFields VisibleClass (eraseTy m) (eraseTy mp) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy c))) (completeR sig rt g rco ws lr wg nc co) of {}

-- | Closed representational equality keeps an existential distinct from an ordinary arrow.
rClosedExistsNotArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TExists flag k b) (TArr tm m1 mp1 h1 h2 a c) ->
    r
rClosedExistsNotArr sig rt rco ws lr = rOpenExistsNotArr sig rt [] rco ws lr EmptyCtx NCNil

-- | Coercion-free representational equality keeps an existential distinct from a dependent arrow.
rOpenExistsNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TExists flag k b) (TPi tm vis mp a c) ->
    r
rOpenExistsNotPi sig rt g rco ws lr wg nc co = case rcoEnds sig g rco co of
    Is2 (TExists _ k b) (TPi _ vis mp a c) ->
        case nodeJoinRepSucc sig rt [eraseKind k, UBind (eraseTy b)] (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy c)) (completeR sig rt g rco ws lr wg nc co) of {}

-- | Closed representational equality keeps an existential distinct from a dependent arrow.
rClosedExistsNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TExists flag k b) (TPi tm vis mp a c) ->
    r
rClosedExistsNotPi sig rt rco ws lr = rOpenExistsNotPi sig rt [] rco ws lr EmptyCtx NCNil

-- | Coercion-free representational equality keeps an existential distinct from a universal type.
rOpenExistsNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TExists flag k b) (TAll tm m1 k2 c) ->
    r
rOpenExistsNotAll sig rt g rco ws lr wg nc co = case rcoEnds sig g rco co of
    Is2 (TExists _ k b) (TAll _ m k2 c) ->
        case nodeJoinRepSucc sig rt [eraseKind k, UBind (eraseTy b)] [UNom (eraseTy m), eraseKind k2, UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc co) of {}

-- | Closed representational equality keeps an existential distinct from a universal type.
rClosedExistsNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TExists flag k b) (TAll tm m1 k2 c) ->
    r
rClosedExistsNotAll sig rt rco ws lr = rOpenExistsNotAll sig rt [] rco ws lr EmptyCtx NCNil

-- | Coercion-free representational equality keeps an existential distinct from a coercion arrow.
rOpenExistsNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TExists flag k b) (TCoArr k1 k2 a1 a2 c) ->
    r
rOpenExistsNotCoArr sig rt g rco ws lr wg nc co = case rcoEnds sig g rco co of
    Is2 (TExists _ k b) (TCoArr k1 k2 a1 a2 c) ->
        case nodeJoinRepSucc sig rt [eraseKind k, UBind (eraseTy b)] [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy a1), UNom (eraseTy a2), UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc co) of {}

-- | Closed representational equality keeps an existential distinct from a coercion arrow.
rClosedExistsNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TExists flag k b) (TCoArr k1 k2 a1 a2 c) ->
    r
rClosedExistsNotCoArr sig rt rco ws lr = rOpenExistsNotCoArr sig rt [] rco ws lr EmptyCtx NCNil

rOpenExistsNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TExists flag k b) (TCoArrR a1 a2 c) ->
    r
rOpenExistsNotCoArrR sig rt g rco ws lr wg nc co = case rcoEnds sig g rco co of
    Is2 (TExists _ k b) (TCoArrR a1 a2 c) ->
        case nodeJoinRepSucc sig rt [eraseKind k, UBind (eraseTy b)] [eraseTy a1, eraseTy a2, UBind (eraseTy c)] (completeR sig rt g rco ws lr wg nc co) of {}

rClosedExistsNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TExists flag k b) (TCoArrR a1 a2 c) ->
    r
rClosedExistsNotCoArrR sig rt rco ws lr = rOpenExistsNotCoArrR sig rt [] rco ws lr EmptyCtx NCNil

-- | An arrow type is not representationally equal to a universal type in a coercion-free context.
rOpenArrNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (a :: Ty) (b :: Ty) (k :: Kind) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TArr tm1 m1 mp1 h1 h2 a b) (TAll tm2 m2 k c) ->
    r
rOpenArrNotAll sig rt g rco a b k c ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TArr _ m1 mp1 h1 h2 _ _) (TAll _ m2 _ _) ->
        case nodeJoinRepSucc
            sig
            rt
            (funFields VisibleClass (eraseTy m1) (eraseTy mp1) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b)))
            [UNom (eraseTy m2), eraseKind k, UBind (eraseTy c)]
            (completeR sig rt g rco ws lr wg nc d) of

-- | An arrow type is not representationally equal to a universal type.
rClosedArrNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (k :: Kind) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr tm1 m1 mp1 h1 h2 a b) (TAll tm2 m2 k c) ->
    r
rClosedArrNotAll sig rt rco a b k c ws lr = rOpenArrNotAll sig rt [] rco a b k c ws lr EmptyCtx NCNil

-- | An arrow type is not representationally equal to a coercion arrow type in a coercion-free context.
rOpenArrNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TArr tm m1 mp1 h1 h2 a b) (TCoArr k1 k2 t1 t2 c) ->
    r
rOpenArrNotCoArr sig rt g rco a b t1 t2 c ws lr wg nc p = case rcoEnds sig g rco p of
    Is2 (TArr _ m1 mp1 h1 h2 _ _) (TCoArr k1 k2 _ _ _) ->
        case nodeJoinRepSucc
            sig
            rt
            (funFields VisibleClass (eraseTy m1) (eraseTy mp1) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b)))
            [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy c)]
            (completeR sig rt g rco ws lr wg nc p) of

-- | An arrow type is not representationally equal to a coercion arrow type.
rClosedArrNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr tm m1 mp1 h1 h2 a b) (TCoArr k1 k2 t1 t2 c) ->
    r
rClosedArrNotCoArr sig rt rco a b t1 t2 c ws lr = rOpenArrNotCoArr sig rt [] rco a b t1 t2 c ws lr EmptyCtx NCNil

rOpenArrNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TArr tm m1 mp1 h1 h2 a b) (TCoArrR t1 t2 c) ->
    r
rOpenArrNotCoArrR sig rt g rco a b t1 t2 c ws lr wg nc p = case rcoEnds sig g rco p of
    Is2 (TArr _ m1 mp1 h1 h2 _ _) _ ->
        case nodeJoinRepSucc
            sig
            rt
            (funFields VisibleClass (eraseTy m1) (eraseTy mp1) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b)))
            [eraseTy t1, eraseTy t2, UBind (eraseTy c)]
            (completeR sig rt g rco ws lr wg nc p) of

rClosedArrNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr tm m1 mp1 h1 h2 a b) (TCoArrR t1 t2 c) ->
    r
rClosedArrNotCoArrR sig rt rco a b t1 t2 c ws lr = rOpenArrNotCoArrR sig rt [] rco a b t1 t2 c ws lr EmptyCtx NCNil

-- | A universal type is not representationally equal to a dependent function type in a coercion-free context.
rOpenAllNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (k :: Kind) (b :: Ty) (a :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TAll tm1 m1 k b) (TPi tm2 vis mp a c) ->
    r
rOpenAllNotPi sig rt g rco k b a c ws lr wg nc p = case rcoEnds sig g rco p of
    Is2 (TAll _ m1 _ _) (TPi _ vis mp _ _) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy m1), eraseKind k, UBind (eraseTy b)]
            (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy c))
            (completeR sig rt g rco ws lr wg nc p) of

-- | A universal type is not representationally equal to a dependent function type.
rClosedAllNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (k :: Kind) (b :: Ty) (a :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll tm1 m1 k b) (TPi tm2 vis mp a c) ->
    r
rClosedAllNotPi sig rt rco k b a c ws lr = rOpenAllNotPi sig rt [] rco k b a c ws lr EmptyCtx NCNil

-- | A universal type is not representationally equal to a coercion arrow type in a coercion-free context.
rOpenAllNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (k :: Kind) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TAll tm m1 k b) (TCoArr k1 k2 t1 t2 c) ->
    r
rOpenAllNotCoArr sig rt g rco k b t1 t2 c ws lr wg nc p = case rcoEnds sig g rco p of
    Is2 (TAll _ m1 _ _) (TCoArr k1 k2 _ _ _) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy m1), eraseKind k, UBind (eraseTy b)]
            [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy c)]
            (completeR sig rt g rco ws lr wg nc p) of

-- | A universal type is not representationally equal to a coercion arrow type.
rClosedAllNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (k :: Kind) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll tm m1 k b) (TCoArr k1 k2 t1 t2 c) ->
    r
rClosedAllNotCoArr sig rt rco k b t1 t2 c ws lr = rOpenAllNotCoArr sig rt [] rco k b t1 t2 c ws lr EmptyCtx NCNil

rOpenAllNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (k :: Kind) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TAll tm m1 k b) (TCoArrR t1 t2 c) ->
    r
rOpenAllNotCoArrR sig rt g rco k b t1 t2 c ws lr wg nc p = case rcoEnds sig g rco p of
    Is2 (TAll _ m1 _ _) _ ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy m1), eraseKind k, UBind (eraseTy b)]
            [eraseTy t1, eraseTy t2, UBind (eraseTy c)]
            (completeR sig rt g rco ws lr wg nc p) of

rClosedAllNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (k :: Kind) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll tm m1 k b) (TCoArrR t1 t2 c) ->
    r
rClosedAllNotCoArrR sig rt rco k b t1 t2 c ws lr = rOpenAllNotCoArrR sig rt [] rco k b t1 t2 c ws lr EmptyCtx NCNil

-- | A dependent function type is not representationally equal to a coercion arrow type in a coercion-free context.
rOpenPiNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TPi tm vis mp a b) (TCoArr k1 k2 t1 t2 c) ->
    r
rOpenPiNotCoArr sig rt g rco a b t1 t2 c ws lr wg nc p = case rcoEnds sig g rco p of
    Is2 (TPi _ vis mp _ _) (TCoArr k1 k2 _ _ _) -> case nodeJoinRepSucc
        sig
        rt
        (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b))
        [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy c)]
        (completeR sig rt g rco ws lr wg nc p) of

-- | A dependent function type is not representationally equal to a coercion arrow type.
rClosedPiNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TPi tm vis mp a b) (TCoArr k1 k2 t1 t2 c) ->
    r
rClosedPiNotCoArr sig rt rco a b t1 t2 c ws lr = rOpenPiNotCoArr sig rt [] rco a b t1 t2 c ws lr EmptyCtx NCNil

rOpenPiNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TPi tm vis mp a b) (TCoArrR t1 t2 c) ->
    r
rOpenPiNotCoArrR sig rt g rco a b t1 t2 c ws lr wg nc p = case rcoEnds sig g rco p of
    Is2 (TPi _ vis mp _ _) _ -> case nodeJoinRepSucc
        sig
        rt
        (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b))
        [eraseTy t1, eraseTy t2, UBind (eraseTy c)]
        (completeR sig rt g rco ws lr wg nc p) of

rClosedPiNotCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TPi tm vis mp a b) (TCoArrR t1 t2 c) ->
    r
rClosedPiNotCoArrR sig rt rco a b t1 t2 c ws lr = rOpenPiNotCoArrR sig rt [] rco a b t1 t2 c ws lr EmptyCtx NCNil

-- | The two equality roles have distinct rigid constraint-arrow heads in a coercion-free context.
rOpenCoArrRoles :: foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) -> WfSig sig -> LeastRoles sig rt -> WfCtx sig g -> NoCoer g -> RCoHas sig g rco (TCoArr k1 k2 a b c) (TCoArrR x y z) -> r
rOpenCoArrRoles sig rt g rco ws lr wg nc proof = case rcoEnds sig g rco proof of
    Is2 (TCoArr k1 k2 a b c) (TCoArrR x y z) -> case nodeJoinRepSucc sig rt [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy a), UNom (eraseTy b), UBind (eraseTy c)] [eraseTy x, eraseTy y, UBind (eraseTy z)] (completeR sig rt g rco ws lr wg nc proof) of {}

-- | The two equality roles have distinct rigid constraint-arrow heads.
rClosedCoArrRoles :: foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) -> WfSig sig -> LeastRoles sig rt -> RCoHas sig [] rco (TCoArr k1 k2 a b c) (TCoArrR x y z) -> r
rClosedCoArrRoles sig rt rco ws lr = rOpenCoArrRoles sig rt [] rco ws lr EmptyCtx NCNil

{- Note [Termination-mode invariance in coercions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core Lint checks termination-mode equality strictly at both Nominal and
Representational roles ('FunCo', 'DepFunCo', 'ForAllCo'). Because erasure
places 'termModeTag' into the node sub-tag of function and universal nodes,
'NodeJoinNom' and 'NodeJoinRepSucc' prove mode disjointness directly.
-}

-- | Nominal coercions cannot relate ordinary arrows with distinct termination modes.
arrModeDisjointNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    CoHas sig g co (TArr tm1 m1 p1 h1a h2a a1 b1) (TArr tm2 m2 p2 h1b h2b a2 b2) ->
    Neq (termModeTag tm1) (termModeTag tm2) ->
    r
arrModeDisjointNom sig rt g co ws lr wg nc d neq = case coEnds sig g co d of
    Is2 (TArr _ m1 p1 h1a h2a a1 b1) (TArr _ m2 p2 h1b h2b a2 b2) ->
        case nodeJoinNom
            (funFields VisibleClass (eraseTy m1) (eraseTy p1) (eraseTy h1a) (eraseTy h2a) (eraseTy a1) (shiftU Zero (eraseTy b1)))
            (funFields VisibleClass (eraseTy m2) (eraseTy p2) (eraseTy h1b) (eraseTy h2b) (eraseTy a2) (shiftU Zero (eraseTy b2)))
            (completeN sig rt g co ws lr wg nc d) of
            NodeJoinNom _ -> neqIrrefl neq

-- | Representational coercions cannot relate ordinary arrows with distinct termination modes.
arrModeDisjointRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TArr tm1 m1 p1 h1a h2a a1 b1) (TArr tm2 m2 p2 h1b h2b a2 b2) ->
    Neq (termModeTag tm1) (termModeTag tm2) ->
    r
arrModeDisjointRep sig rt g rco ws lr wg nc d neq = case rcoEnds sig g rco d of
    Is2 (TArr _ m1 p1 h1a h2a a1 b1) (TArr _ m2 p2 h1b h2b a2 b2) ->
        case nodeJoinRepSucc
            sig
            rt
            (funFields VisibleClass (eraseTy m1) (eraseTy p1) (eraseTy h1a) (eraseTy h2a) (eraseTy a1) (shiftU Zero (eraseTy b1)))
            (funFields VisibleClass (eraseTy m2) (eraseTy p2) (eraseTy h1b) (eraseTy h2b) (eraseTy a2) (shiftU Zero (eraseTy b2)))
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc _ -> neqIrrefl neq

-- | Nominal coercions cannot relate universal types with distinct termination modes.
allModeDisjointNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    CoHas sig g co (TAll tm1 m1 k1 b1) (TAll tm2 m2 k2 b2) ->
    Neq (termModeTag tm1) (termModeTag tm2) ->
    r
allModeDisjointNom sig rt g co ws lr wg nc d neq = case coEnds sig g co d of
    Is2 (TAll _ m1 k1 b1) (TAll _ m2 k2 b2) ->
        case nodeJoinNom
            [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
            [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
            (completeN sig rt g co ws lr wg nc d) of
            NodeJoinNom _ -> neqIrrefl neq

-- | Representational coercions cannot relate universal types with distinct termination modes.
allModeDisjointRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TAll tm1 m1 k1 b1) (TAll tm2 m2 k2 b2) ->
    Neq (termModeTag tm1) (termModeTag tm2) ->
    r
allModeDisjointRep sig rt g rco ws lr wg nc d neq = case rcoEnds sig g rco d of
    Is2 (TAll _ m1 k1 b1) (TAll _ m2 k2 b2) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy m1), eraseKind k1, UBind (eraseTy b1)]
            [UNom (eraseTy m2), eraseKind k2, UBind (eraseTy b2)]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc _ -> neqIrrefl neq

-- | Nominal coercions cannot relate dependent arrows with distinct termination modes.
piModeDisjointNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    CoHas sig g co (TPi tm1 v1 p1 a1 b1) (TPi tm2 v2 p2 a2 b2) ->
    Neq (termModeTag tm1) (termModeTag tm2) ->
    r
piModeDisjointNom sig rt g co ws lr wg nc d neq = case coEnds sig g co d of
    Is2 (TPi _ v1 p1 a1 b1) (TPi _ v2 p2 a2 b2) ->
        case nodeJoinNom
            (funFields (retClass v1) (UCon Zero (Succ Zero) []) (eraseTy p1) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a1) (eraseTy b1))
            (funFields (retClass v2) (UCon Zero (Succ Zero) []) (eraseTy p2) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a2) (eraseTy b2))
            (completeN sig rt g co ws lr wg nc d) of
            NodeJoinNom _ -> neqIrrefl neq

-- | Representational coercions cannot relate dependent arrows with distinct termination modes.
piModeDisjointRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TPi tm1 v1 p1 a1 b1) (TPi tm2 v2 p2 a2 b2) ->
    Neq (termModeTag tm1) (termModeTag tm2) ->
    r
piModeDisjointRep sig rt g rco ws lr wg nc d neq = case rcoEnds sig g rco d of
    Is2 (TPi _ v1 p1 a1 b1) (TPi _ v2 p2 a2 b2) ->
        case nodeJoinRepSucc
            sig
            rt
            (funFields (retClass v1) (UCon Zero (Succ Zero) []) (eraseTy p1) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a1) (eraseTy b1))
            (funFields (retClass v2) (UCon Zero (Succ Zero) []) (eraseTy p2) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a2) (eraseTy b2))
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc _ -> neqIrrefl neq

-- | Equal size-sort erasure tags denote equal 'SizeSort' values.
sizeSortTagInj :: foreach (s1 :: SizeSort) (s2 :: SizeSort) -> sizeSortTag s1 :~: sizeSortTag s2 -> s1 :~: s2
sizeSortTagInj SortSize SortSize Refl = Refl
sizeSortTagInj SortExtSize SortExtSize Refl = Refl
sizeSortTagInj SortSize SortExtSize eq = case eq of {}
sizeSortTagInj SortExtSize SortSize eq = case eq of {}

-- | Boolean equality on 'Nat' node tags for rigid head disjointness proofs.
tagEq :: Nat -> Nat -> Bool
tagEq Zero Zero = True
tagEq (Succ a) (Succ b) = tagEq a b
tagEq Zero (Succ _) = False
tagEq (Succ _) Zero = False

-- | Reflexivity of 'tagEq'.
tagEqRefl :: foreach (n :: Nat) -> tagEq n n :~: True
tagEqRefl Zero = Refl
tagEqRefl (Succ n) = tagEqRefl n

-- | Rigid non-data value type heads indexed by their erased @UNode (Succ tag)@ outer tag.
type RigidNodeHead :: Ty -> Nat -> Type
data RigidNodeHead t tag where
    RNHArr :: RigidNodeHead (TArr tm mf mp h1 h2 a b) Zero
    RNHPi :: RigidNodeHead (TPi tm vis mp a b) Zero
    RNHAll :: RigidNodeHead (TAll tm mf k b) (Succ Zero)
    RNHCoArr :: RigidNodeHead (TCoArr k1 k2 t1 t2 b) (Succ (Succ (Succ Zero)))
    RNHExists :: RigidNodeHead (TExists flag k b) (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
    RNHSolo :: RigidNodeHead (TSolo a) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))
    RNHPrim :: RigidNodeHead (TPrim p) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
    RNHMatch :: RigidNodeHead TMatchability (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
    RNHCoArrR :: RigidNodeHead (TCoArrR t1 t2 b) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
    RNHMult :: RigidNodeHead TMultiplicity (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
    RNHSize :: RigidNodeHead TSize (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
    RNHExtSize :: RigidNodeHead TExtSize (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))
    RNHSizeLt :: RigidNodeHead (TSizeLt s i j) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))
    RNHSizeLe :: RigidNodeHead (TSizeLe s i j) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))
    RNHSizeSub :: RigidNodeHead (TSizeSub a b) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))
    RNHDelayed :: RigidNodeHead (TDelayed s mf i f) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))
    RNHSizeArr :: RigidNodeHead (TSizeArr p b) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))
    RNHLevity :: RigidNodeHead TLevity (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))
    RNHRuntimeRep :: RigidNodeHead TRuntimeRep (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))
    RNHStatePrim :: RigidNodeHead (TStatePrim s) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))
    RNHUTuple :: RigidNodeHead (TUnboxedTuple rs ts) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))
    RNHUSum :: RigidNodeHead (TUnboxedSum rs ts) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))

-- | Erased node witness for a 'RigidNodeHead'.
type RigidNodeShape :: Nat -> U -> Type
data RigidNodeShape tag u where
    RigidNodeShape :: Is tag -> Is as -> RigidNodeShape tag (UNode (Succ tag) d as)

-- | Recover the erased node shape of a rigid non-data value type head.
rigidNodeShape :: foreach (t :: Ty) -> RigidNodeHead t tag -> RigidNodeShape tag (eraseTy t)
rigidNodeShape (TArr _ m mp h1 h2 a b) RNHArr = RigidNodeShape (Is Zero) (Is (funFields VisibleClass (eraseTy m) (eraseTy mp) (eraseTy h1) (eraseTy h2) (eraseTy a) (shiftU Zero (eraseTy b))))
rigidNodeShape (TPi _ vis mp a b) RNHPi = RigidNodeShape (Is Zero) (Is (funFields (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (eraseTy a) (eraseTy b)))
rigidNodeShape (TAll _ m k b) RNHAll = RigidNodeShape (Is (Succ Zero)) (Is [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)])
rigidNodeShape (TCoArr k1 k2 t1 t2 b) RNHCoArr = RigidNodeShape (Is (Succ (Succ (Succ Zero)))) (Is [UNom (eraseKind k1), UNom (eraseKind k2), UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)])
rigidNodeShape (TExists _ k b) RNHExists = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (Is [eraseKind k, UBind (eraseTy b)])
rigidNodeShape (TSolo a) RNHSolo = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))) (Is [eraseTy a])
rigidNodeShape (TPrim _) RNHPrim = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (Is [])
rigidNodeShape TMatchability RNHMatch = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (Is [])
rigidNodeShape (TCoArrR t1 t2 b) RNHCoArrR = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (Is [eraseTy t1, eraseTy t2, UBind (eraseTy b)])
rigidNodeShape TMultiplicity RNHMult = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (Is [])
rigidNodeShape TSize RNHSize = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (Is [])
rigidNodeShape TExtSize RNHExtSize = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (Is [])
rigidNodeShape (TSizeLt _ i j) RNHSizeLt = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) (Is [UNom (eraseTy i), UNom (eraseTy j)])
rigidNodeShape (TSizeLe _ i j) RNHSizeLe = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))) (Is [UNom (eraseTy i), UNom (eraseTy j)])
rigidNodeShape (TSizeSub a b) RNHSizeSub = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))) (Is [UNom (eraseTy a), UNom (eraseTy b)])
rigidNodeShape (TDelayed _ mf i f) RNHDelayed = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))) (Is [UNom (eraseTy mf), UNom (eraseTy i), UNom (eraseTy f)])
rigidNodeShape (TSizeArr p b) RNHSizeArr = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))) (Is [UNom (eraseTy p), eraseTy b])
rigidNodeShape TLevity RNHLevity = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))) (Is [])
rigidNodeShape TRuntimeRep RNHRuntimeRep = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))) (Is [])
rigidNodeShape (TStatePrim s) RNHStatePrim = RigidNodeShape (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))) (Is [UNom (eraseTy s)])
rigidNodeShape (TUnboxedTuple rs ts) RNHUTuple =
    RigidNodeShape
        (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))
        ( Is
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts)
            ]
        )
rigidNodeShape (TUnboxedSum rs ts) RNHUSum =
    RigidNodeShape
        (Is (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))
        ( Is
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts)
            ]
        )

-- | Coercion-free representational coercions cannot relate rigid non-data heads with distinct outer tags.
rOpenRigidDisjoint ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco t1 t2 ->
    RigidNodeHead t1 tag1 ->
    RigidNodeHead t2 tag2 ->
    tagEq tag1 tag2 :~: False ->
    a
rOpenRigidDisjoint sig rt g rco ws lr wg nc d h1 h2 eqFalse = case rcoEnds sig g rco d of
    Is2 t1 t2 -> case rigidNodeShape t1 h1 of
        RigidNodeShape (Is tag1) (Is as1) -> case rigidNodeShape t2 h2 of
            RigidNodeShape _ (Is as2) -> case nodeJoinRepSucc sig rt as1 as2 (completeR sig rt g rco ws lr wg nc d) of
                NodeJoinRepSucc _ -> case tagEqRefl tag1 of
                    Refl -> case eqFalse of {}

-- | Closed specialization of 'rOpenRigidDisjoint'.
rClosedRigidDisjoint ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco t1 t2 ->
    RigidNodeHead t1 tag1 ->
    RigidNodeHead t2 tag2 ->
    tagEq tag1 tag2 :~: False ->
    a
rClosedRigidDisjoint sig rt rco ws lr = rOpenRigidDisjoint sig rt [] rco ws lr EmptyCtx NCNil

-- | An algebraic datatype or codatatype is not representationally equal to any rigid non-data head.
rOpenDataNotRigid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) t ->
    RigidNodeHead t tag ->
    a
rOpenDataNotRigid sig rt g rco d ts ws lr wg nc ld c h = case rcoEnds sig g rco c of
    Is2 _ t -> case eraseTConApp d ts of
        Refl -> case rigidNodeShape t h of
            RigidNodeShape _ (Is as) -> nodeJoinRepDataSucc sig rt d (eraseTys ts) as ld (completeR sig rt g rco ws lr wg nc c)

-- | Closed specialization of 'rOpenDataNotRigid'.
rClosedDataNotRigid ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    LookupAlg sig d ks cs ->
    RCoHas sig [] rco (tConApp d ts) t ->
    RigidNodeHead t tag ->
    a
rClosedDataNotRigid sig rt rco d ts ws lr = rOpenDataNotRigid sig rt [] rco d ts ws lr EmptyCtx NCNil

-- | A coercion-free representational equality between 'TDelayed' types equates their size sorts.
rOpenDelayedSortEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TDelayed s1 mf1 i1 f1) (TDelayed s2 mf2 i2 f2) ->
    s1 :~: s2
rOpenDelayedSortEq sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TDelayed s1 mf1 i1 f1) (TDelayed s2 mf2 i2 f2) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy mf1), UNom (eraseTy i1), UNom (eraseTy f1)]
            [UNom (eraseTy mf2), UNom (eraseTy i2), UNom (eraseTy f2)]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc _ -> sizeSortTagInj s1 s2 Refl

-- | Closed specialization of 'rOpenDelayedSortEq'.
rClosedDelayedSortEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TDelayed s1 mf1 i1 f1) (TDelayed s2 mf2 i2 f2) ->
    s1 :~: s2
rClosedDelayedSortEq sig rt rco ws lr = rOpenDelayedSortEq sig rt [] rco ws lr EmptyCtx NCNil

-- | A coercion-free representational equality between strict-order 'TSizeArr' types equates their size sorts.
rOpenSizeArrLtSortEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeLt s2 i2 j2) r2) ->
    s1 :~: s2
rOpenSizeArrLtSortEq sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeLt s2 i2 j2) r2) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy (TSizeLt s1 i1 j1)), eraseTy r1]
            [UNom (eraseTy (TSizeLt s2 i2 j2)), eraseTy r2]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc (ACons2 jp _) ->
                case nodeJoinNom
                    [UNom (eraseTy i1), UNom (eraseTy j1)]
                    [UNom (eraseTy i2), UNom (eraseTy j2)]
                    (nomJoinFromRep jp) of
                    NodeJoinNom _ -> sizeSortTagInj s1 s2 Refl

-- | Closed specialization of 'rOpenSizeArrLtSortEq'.
rClosedSizeArrLtSortEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeLt s2 i2 j2) r2) ->
    s1 :~: s2
rClosedSizeArrLtSortEq sig rt rco ws lr = rOpenSizeArrLtSortEq sig rt [] rco ws lr EmptyCtx NCNil

-- | A coercion-free representational equality between weak-order 'TSizeArr' types equates their size sorts.
rOpenSizeArrLeSortEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TSizeArr (TSizeLe s1 i1 j1) r1) (TSizeArr (TSizeLe s2 i2 j2) r2) ->
    s1 :~: s2
rOpenSizeArrLeSortEq sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TSizeArr (TSizeLe s1 i1 j1) r1) (TSizeArr (TSizeLe s2 i2 j2) r2) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy (TSizeLe s1 i1 j1)), eraseTy r1]
            [UNom (eraseTy (TSizeLe s2 i2 j2)), eraseTy r2]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc (ACons2 jp _) ->
                case nodeJoinNom
                    [UNom (eraseTy i1), UNom (eraseTy j1)]
                    [UNom (eraseTy i2), UNom (eraseTy j2)]
                    (nomJoinFromRep jp) of
                    NodeJoinNom _ -> sizeSortTagInj s1 s2 Refl

-- | Closed specialization of 'rOpenSizeArrLeSortEq'.
rClosedSizeArrLeSortEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TSizeArr (TSizeLe s1 i1 j1) r1) (TSizeArr (TSizeLe s2 i2 j2) r2) ->
    s1 :~: s2
rClosedSizeArrLeSortEq sig rt rco ws lr = rOpenSizeArrLeSortEq sig rt [] rco ws lr EmptyCtx NCNil

-- | Strict and weak size-order predicates cannot be related across 'TSizeArr'.
rOpenSizeArrLtNotLe ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeLe s2 i2 j2) r2) ->
    a
rOpenSizeArrLtNotLe sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeLe s2 i2 j2) r2) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy (TSizeLt s1 i1 j1)), eraseTy r1]
            [UNom (eraseTy (TSizeLe s2 i2 j2)), eraseTy r2]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc (ACons2 jp _) ->
                case nodeJoinNom
                    [UNom (eraseTy i1), UNom (eraseTy j1)]
                    [UNom (eraseTy i2), UNom (eraseTy j2)]
                    (nomJoinFromRep jp) of

-- | Closed specialization of 'rOpenSizeArrLtNotLe'.
rClosedSizeArrLtNotLe ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeLe s2 i2 j2) r2) ->
    a
rClosedSizeArrLtNotLe sig rt rco ws lr = rOpenSizeArrLtNotLe sig rt [] rco ws lr EmptyCtx NCNil

-- | Strict size-order and subtyping predicates cannot be related across 'TSizeArr'.
rOpenSizeArrLtNotSub ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeSub a1 b1) r2) ->
    a
rOpenSizeArrLtNotSub sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeSub a1 b1) r2) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy (TSizeLt s1 i1 j1)), eraseTy r1]
            [UNom (eraseTy (TSizeSub a1 b1)), eraseTy r2]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc (ACons2 jp _) ->
                case nodeJoinNom
                    [UNom (eraseTy i1), UNom (eraseTy j1)]
                    [UNom (eraseTy a1), UNom (eraseTy b1)]
                    (nomJoinFromRep jp) of

-- | Closed specialization of 'rOpenSizeArrLtNotSub'.
rClosedSizeArrLtNotSub ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TSizeArr (TSizeLt s1 i1 j1) r1) (TSizeArr (TSizeSub a1 b1) r2) ->
    a
rClosedSizeArrLtNotSub sig rt rco ws lr = rOpenSizeArrLtNotSub sig rt [] rco ws lr EmptyCtx NCNil

-- | Weak size-order and subtyping predicates cannot be related across 'TSizeArr'.
rOpenSizeArrLeNotSub ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TSizeArr (TSizeLe s1 i1 j1) r1) (TSizeArr (TSizeSub a1 b1) r2) ->
    a
rOpenSizeArrLeNotSub sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TSizeArr (TSizeLe s1 i1 j1) r1) (TSizeArr (TSizeSub a1 b1) r2) ->
        case nodeJoinRepSucc
            sig
            rt
            [UNom (eraseTy (TSizeLe s1 i1 j1)), eraseTy r1]
            [UNom (eraseTy (TSizeSub a1 b1)), eraseTy r2]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc (ACons2 jp _) ->
                case nodeJoinNom
                    [UNom (eraseTy i1), UNom (eraseTy j1)]
                    [UNom (eraseTy a1), UNom (eraseTy b1)]
                    (nomJoinFromRep jp) of

-- | Closed specialization of 'rOpenSizeArrLeNotSub'.
rClosedSizeArrLeNotSub ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TSizeArr (TSizeLe s1 i1 j1) r1) (TSizeArr (TSizeSub a1 b1) r2) ->
    a
rClosedSizeArrLeNotSub sig rt rco ws lr = rOpenSizeArrLeNotSub sig rt [] rco ws lr EmptyCtx NCNil

-- | Representational joinability of erased type lists gives 'SameLenTys'.
joinArgsRepSameLen ::
    foreach (ts1 :: List Ty) (ts2 :: List Ty) ->
    JoinArgsRep sig rt (eraseTys ts1) (eraseTys ts2) ->
    SameLenTys ts1 ts2
joinArgsRepSameLen [] [] ANil2 = SLTNil
joinArgsRepSameLen (_ : ts1) (_ : ts2) (ACons2 _ rest) = SLTCons (joinArgsRepSameLen ts1 ts2 rest)
joinArgsRepSameLen [] (_ : _) ja = case ja of {}
joinArgsRepSameLen (_ : _) [] ja = case ja of {}

-- | A coercion-free representational equality between unboxed tuple types preserves element arity.
rOpenUTupleSameLen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
    SameLenTys ts1 ts2
rOpenUTupleSameLen sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        case nodeJoinRepSucc
            sig
            rt
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (eraseTys ts2)
            ]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc (ACons2 _ (ACons2 jt _)) ->
                case nodeJoinRepSucc sig rt (eraseTys ts1) (eraseTys ts2) jt of
                    NodeJoinRepSucc ja -> joinArgsRepSameLen ts1 ts2 ja

-- | Closed specialization of 'rOpenUTupleSameLen'.
rClosedUTupleSameLen ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
    SameLenTys ts1 ts2
rClosedUTupleSameLen sig rt rco ws lr = rOpenUTupleSameLen sig rt [] rco ws lr EmptyCtx NCNil

-- | A coercion-free representational equality between unboxed sum types preserves alternative arity.
rOpenUSumSameLen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    RCoHas sig g rco (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
    SameLenTys ts1 ts2
rOpenUSumSameLen sig rt g rco ws lr wg nc d = case rcoEnds sig g rco d of
    Is2 (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        case nodeJoinRepSucc
            sig
            rt
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs1))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts1)
            ]
            [ UNom (UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (eraseTys rs2))
            , UNode (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTys ts2)
            ]
            (completeR sig rt g rco ws lr wg nc d) of
            NodeJoinRepSucc (ACons2 _ (ACons2 jt _)) ->
                case nodeJoinRepSucc sig rt (eraseTys ts1) (eraseTys ts2) jt of
                    NodeJoinRepSucc ja -> joinArgsRepSameLen ts1 ts2 ja

-- | Closed specialization of 'rOpenUSumSameLen'.
rClosedUSumSameLen ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
    SameLenTys ts1 ts2
rClosedUSumSameLen sig rt rco ws lr = rOpenUSumSameLen sig rt [] rco ws lr EmptyCtx NCNil
