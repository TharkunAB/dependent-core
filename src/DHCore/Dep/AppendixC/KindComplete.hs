{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Werror=unused-imports #-}

{- | Type constant kinds shape (Lemma C.60), unconditional kind joinability for
nominal coercions (Lemma C.62 part 2), and role-soundness proofs for dependent
fields ('RSField') and type-level expression annotations and representational
casts ('RoleExpr', 'RoleRCo').

See Note [Type constant kinds shape (Lemma C.60)] in
"DHCore.Dep.Complete.KindHelpers" and
Note [Dependent field roles and C.62 part 2].
-}
module DHCore.Dep.AppendixC.KindComplete (
    -- * Lemma C.60: type constant kinds shape
    appendKinds (..),
    TConSpineKind (..),
    tConSpineKindShape,
    declKindJoinNom,
    declArgKindJoinNom,

    -- * Lemma C.62 part 2: unconditional kind joinability
    completeCoKindDevoid,
    completeCoKind,

    -- * Dependent field role soundness (Box rejects [RRep] under strengthened RSField)
    c62UnitVal (..),
    c62BoxSig (..),
    c62BoxRT (..),
    c62BoxWfSig,
    c62BoxRolesSig,
    c62BoxRepUnsound,
    c62BoxLeastRoles,
    c62BoxUnitRCo (..),
    c62BoxUnitFieldCoTerm (..),
    c62BoxUnitFieldCo,
    c62BoxUnitKind,

    -- * Expression annotation and cast role soundness (LamBox and CastRBox reject [RPhant]/[RRep])
    c62LamBoxSig (..),
    c62LamBoxRT (..),
    c62LamBoxWfSig,
    c62LamBoxRolesSig,
    c62LamBoxPhantUnsound,
    c62LamBoxRepUnsound,
    c62LamBoxLeastRoles,
    c62CastRBoxExpr (..),
    c62CastRBoxSig (..),
    c62CastRBoxRT (..),
    c62CastRBoxWfSig,
    c62CastRBoxRolesSig,
    c62CastRBoxPhantUnsound,
    c62CastRBoxRepUnsound,
    c62CastRBoxLeastRoles,
) where

import DHCore.Dep.Complete (completeCoKind, completeCoKindDevoid)
import DHCore.Dep.Complete.KindHelpers (
    TConSpineKind (..),
    appendKinds (..),
    declArgKindJoinNom,
    declKindJoinNom,
    tConSpineKindShape,
 )
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Fresh (FreshTy (..))
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Roles (LeastRoles (..), ListLE (..), RoleLe (..))
import DHCore.Dep.Sig (
    AlgDecl (..),
    Con (..),
    Decl (..),
    Eqn (..),
    Lookup (..),
    LookupAlg (..),
    Role (..),
    RoleTable,
    Sig,
    Slot (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    applyTyArgs (..),
 )
import DHCore.Dep.Typing (
    CoHas (..),
    Entry (..),
    EvalMode (..),
    FieldsOf (..),
    HasKind (..),
    HasTypeM (..),
    IsConcreteLev (..),
    IsConcreteRep (..),
    KArgs (..),
    KFields (..),
    LookupEntry (..),
    RCoArgs (..),
    RCoHas (..),
    RoleArgs (..),
    RoleCons (..),
    RoleExpr (..),
    RoleExprs (..),
    RoleGe (..),
    RoleKind (..),
    RoleKinds (..),
    RoleRArgs (..),
    RoleRCo (..),
    RoleSlots (..),
    RoleTy (..),
    RoleTys (..),
    RolesOk (..),
    RolesSig,
    SlotAt (..),
    SlotsOkM (..),
    TypeRetKind (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfKindValHead (..),
    WfKinds (..),
    WfNew (..),
    WfResultKind (..),
    WfSig,
    WfSlots (..),
    liftedResult,
    wfKTyLifted,
    wfKType,
 )
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- Note [Dependent field roles and C.62 part 2]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Unconditional Lemma C.62 part 2 asserts that in a well-formed coercion-free
context @NoCoer g@, any nominal coercion @CoHas sig g co t1 t2@ between
@HasKind sig (relCtx g) t1 k1@ and @HasKind sig (relCtx g) t2 k2@ implies
@JoinNom sig (eraseKind k1) (eraseKind k2)@.

"DHCore.Dep.Complete" proves 'completeCoKindDevoid' and 'completeCoKind'
unconditionally across all 48 'CoHas' rules and all 8 'KCoHas' rules,
mutually with 'completeNDevoid', 'completeRDevoid', and 'completeKCoDevoid',
including irreducible kind coercions 'KCKind', dependent field extraction
'CFieldR', constraint-arrow projections 'CCoArrL'/'CCoArrR', delayed-function
projection 'CDelayedFn', codomain projection 'CCod', application projections
'CAppL'/'CAppR', and domain-kind extraction 'CKindDom'.

Three ingredients close the previously discovered soundness gaps and match
GHC's role system:

  1. Strengthened 'RSField' ('fieldSlotRole' in "DHCore.Dep.Typing")
     demands 'RNom' on any constructor field whose binder occurs free in a
     later slot. The dependent-field signature 'c62BoxSig' rejects @[RRep]@
     ('c62BoxRepUnsound') and receives least role @[RNom]@
     ('c62BoxLeastRoles').
  2. Strengthened 'RoleExpr' (with 'RoleRCo', 'RoleRArgs', 'RoleSubMultCo',
     'RoleSizeSubEv', and 'RoleCloseCoTarget') demands 'RNom' on every
     type, kind, representational cast, sub-multiplicity, size-subtyping,
     and continuity annotation inside type-level expressions. Both
     'c62LamBoxSig' (lambda domain annotation) and 'c62CastRBoxSig'
     (representational phantom cast @RCoCon Phant [RAPhant Unit a]@) reject
     @[RPhant]@ and @[RRep]@ ('c62LamBoxPhantUnsound',
     'c62LamBoxRepUnsound', 'c62CastRBoxPhantUnsound',
     'c62CastRBoxRepUnsound') and receive least role @[RNom]@
     ('c62LamBoxLeastRoles', 'c62CastRBoxLeastRoles').
  3. Explicit endpoint kinds on 'TCoArr' and 'SEq', explicit matchability
     flags on 'TDelayed', 'SameKindTag' on 'CCod', 'MatchHeads' on
     'CAppL'/'CAppR', and the explicit classifier 'KTyClass' on 'KTy' keep
     kind equality observable through erasure across every elimination form,
     including levity-polymorphic 'TTypeHead' kinds.
-}

--------------------------------------------------------------------------------
-- Role-soundness proofs for dependent fields and type-level expressions
--------------------------------------------------------------------------------

-- | A constructor application spine cannot equal a type variable.
roleArgsAppNotVar :: forall f u x a rt rs us drs req r'. RoleTy rt rs u r' -> RoleArgs rt rs us drs req -> applyTyArgs (TApp f u) us :~: TVar x -> a
roleArgsAppNotVar _ RANil eq = case eq of {}
roleArgsAppNotVar _ (RACons rtv rest) eq = roleArgsAppNotVar @(TApp f u) @_ @x rtv rest eq

-- | A constructor spine cannot equal a type variable.
roleArgsConNotVar :: forall d x a rt rs us drs req. Lookup rt d drs -> RoleArgs rt rs us drs req -> applyTyArgs (TCon d) us :~: TVar x -> a
roleArgsConNotVar _ RANil eq = case eq of {}
roleArgsConNotVar _ (RACons rtv rest) eq = roleArgsAppNotVar @(TCon d) @_ @x rtv rest eq

-- | A constructor application spine cannot equal a 'TTm' expression type.
roleArgsAppNotTm :: forall f u e a rt rs us drs req r'. RoleTy rt rs u r' -> RoleArgs rt rs us drs req -> applyTyArgs (TApp f u) us :~: TTm e -> a
roleArgsAppNotTm _ RANil eq = case eq of {}
roleArgsAppNotTm _ (RACons rtv rest) eq = roleArgsAppNotTm @(TApp f u) @_ @e rtv rest eq

-- | A constructor spine cannot equal a 'TTm' expression type.
roleArgsConNotTm :: forall d e a rt rs us drs req. Lookup rt d drs -> RoleArgs rt rs us drs req -> applyTyArgs (TCon d) us :~: TTm e -> a
roleArgsConNotTm _ RANil eq = case eq of {}
roleArgsConNotTm _ (RACons rtv rest) eq = roleArgsAppNotTm @(TCon d) @_ @e rtv rest eq

{- | Dependent-field signature:
  * 0: @data Unit = MkUnit@
  * 1: @newtype Age = MkAge Unit@
  * 2: @data Box (a :: Type) = MkBox (x :: a) (c :: x ~N x)@
-}
c62BoxSig :: Sig
c62BoxSig =
    MkDecl [] (MkCon [] : [])
        : MkNewDecl [] (TCon Zero)
        : MkDecl
            (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) : [])
            ( MkCon
                ( SField TMultMany (TVar Zero)
                    : SEq
                        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ Zero)))
                        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ Zero)))
                        (MkEqn (TVar Zero) (TVar Zero))
                    : []
                )
                : []
            )
        : []

-- | Least sound role table of 'c62BoxSig': @Box@ receives @[RNom]@ under strengthened 'RSField'.
c62BoxRT :: RoleTable
c62BoxRT = [] : [] : (RNom : []) : []

-- | Well-formedness proof for 'c62BoxSig'.
c62BoxWfSig :: WfSig c62BoxSig
c62BoxWfSig =
    let kBoxIdx :: I.ImageK (I.Bounds (Succ (Succ Zero)) (Succ (Succ Zero))) (KVal (TVar (Succ Zero)))
        kBoxIdx =
            I.ImageK
                (Is (I.KTy (I.IKClassVal (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))) (I.TVar (FS FZ)) :: I.Kind (I.Bounds (Succ (Succ Zero)) (Succ (Succ Zero)))))
                Refl
        tBoxIdx :: I.ImageTy (I.Bounds (Succ (Succ Zero)) (Succ (Succ Zero))) (TVar Zero)
        tBoxIdx = I.ImageTy (Is (I.TVar FZ :: I.Ty (I.Bounds (Succ (Succ Zero)) (Succ (Succ Zero))))) Refl
     in WfDeclsCons
            WfKindsNil
            (WfConsCons (WfCon WfSlotsNil) WfConsNil)
            ( WfDeclsNew
                (WfNew WfKindsNil (KCon LHere) (I.ImageTy (Is (I.TCon Zero :: I.Ty (I.Bounds Zero Zero))) Refl))
                ( WfDeclsCons
                    (WfKindsCons wfKType (I.ImageK (Is (I.KTy I.IKClassSort (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
                    ( WfConsCons
                        ( WfCon
                            ( WfSlotsField
                                KMultMany
                                (I.ImageTy (Is (I.TMultMany :: I.Ty (I.Bounds (Succ Zero) (Succ Zero)))) Refl)
                                (KVarT EHere WKHeadSort)
                                (I.ImageTy (Is (I.TVar FZ :: I.Ty (I.Bounds (Succ Zero) (Succ Zero)))) Refl)
                                ( WfSlotsEq
                                    (WRKBind (wfKTyLifted (KVarT (EThere EHere) WKHeadSort)))
                                    (WRKBind (wfKTyLifted (KVarT (EThere EHere) WKHeadSort)))
                                    (KVarR EHere (liftedResult (KVarT (EThere EHere) WKHeadSort)))
                                    (KVarR EHere (liftedResult (KVarT (EThere EHere) WKHeadSort)))
                                    kBoxIdx
                                    kBoxIdx
                                    tBoxIdx
                                    tBoxIdx
                                    WfSlotsNil
                                )
                            )
                        )
                        WfConsNil
                    )
                    WfDeclsNil
                )
            )

-- | Soundness of 'c62BoxRT' for 'c62BoxSig' under strengthened 'RSField'.
c62BoxRolesSig :: RolesSig c62BoxSig c62BoxRT
c62BoxRolesSig =
    let rtLifted = RTTypeHead (RTRepBoxed RTLevVal)
     in RolesDecl
            RKNil
            (RCCons RSNil RCNil)
            ( RolesNew
                RKNil
                RTCon
                ( RolesDecl
                    (RKCons (RKTySort rtLifted) RKNil)
                    ( RCCons
                        ( RSField
                            RTMultMany
                            (RTVar LHere RGNom)
                            ( RSEq
                                (RKTyVal rtLifted (RTVar (LThere LHere) RGNom))
                                (RKTyVal rtLifted (RTVar (LThere LHere) RGNom))
                                (RTVar LHere RGNom)
                                (RTVar LHere RGNom)
                                RSNil
                            )
                        )
                        RCNil
                    )
                    RolesNil
                )
            )

-- | Under strengthened 'RSField', @Box@ cannot accept representational role @[RRep]@.
c62BoxRepUnsound :: RolesSig c62BoxSig ([] : [] : (RRep : []) : []) -> r
c62BoxRepUnsound rs = case rs of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSField _ (RTVar LHere rge) _) RCNil) RolesNil)) ->
        case rge of {}
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSField _ (RTDApp ld ra) _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl

-- | 'c62BoxRT' (@[[], [], [RNom]]@) is the least sound role table of 'c62BoxSig'.
c62BoxLeastRoles :: LeastRoles c62BoxSig c62BoxRT
c62BoxLeastRoles = MkLeastRoles c62BoxRolesSig $ \rs' -> case rs' of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSField _ (RTVar LHere rge) _) RCNil) RolesNil)) ->
        ListLECons ListLENil (ListLECons ListLENil (ListLECons (ListLECons (MkRoleLe rge) ListLENil) ListLENil))
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSField _ (RTDApp ld ra) _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl

-- | Value @MkUnit :: Unit@.
c62UnitVal :: Expr
c62UnitVal = ECon Zero Zero [] [] [] [] []

-- | Closed representational coercion @Box Unit ~R Box Unit@ at nominal argument role.
c62BoxUnitRCo :: RCo
c62BoxUnitRCo = RCoCon (Succ (Succ Zero)) (RANom (CoRefl (TCon Zero)) : [])

-- | Closed nominal coercion term produced by 'CFieldR' at 'SAEqL' of @Box Unit@.
c62BoxUnitFieldCoTerm :: Co
c62BoxUnitFieldCoTerm = CoFieldR Zero (Succ Zero) [] (RANom (CoRefl (TPro Zero Zero [] [])) : []) (c62UnitVal : []) c62BoxUnitRCo

-- | Closed kinding @TPro Zero Zero [] [] :: KVal Unit@ in 'c62BoxSig'.
c62BoxUnitKind :: HasKind c62BoxSig [] (TPro Zero Zero [] []) (KVal (TCon Zero))
c62BoxUnitKind = KPro (LookupAlg LHere AlgInd) KArgsNil LHere FieldsOfNil KFieldsNil

-- | Closed 'CFieldR' derivation on @Box Unit@ in 'c62BoxSig'.
c62BoxUnitFieldCo :: CoHas c62BoxSig [] c62BoxUnitFieldCoTerm (TPro Zero Zero [] []) (TTm (ECastR c62UnitVal (RCoField Zero Zero [] (RANom (CoRefl (TPro Zero Zero [] [])) : []) (c62UnitVal : []) c62BoxUnitRCo)))
c62BoxUnitFieldCo =
    let dUnit :: HasTypeM Irrel c62BoxSig [] c62UnitVal (TCon Zero)
        dUnit = TyCon (LookupAlg LHere AlgInd) LHere KArgsNil SlotsNil
        dBoxUnit :: HasKind c62BoxSig [] (TApp (TCon (Succ (Succ Zero))) (TCon Zero)) KType
        dBoxUnit = KApp (KCon (LThere (LThere LHere))) (KCon LHere) TRKType
        dBoxRCo :: RCoHas c62BoxSig [] c62BoxUnitRCo (TApp (TCon (Succ (Succ Zero))) (TCon Zero)) (TApp (TCon (Succ (Succ Zero))) (TCon Zero))
        dBoxRCo = RCCon c62BoxRolesSig (LThere (LThere LHere)) (RCoArgsNom (CRefl (KCon LHere)) RCoArgsNil) dBoxUnit dBoxUnit
        dSlots ::
            SlotsOkM
                Irrel
                c62BoxSig
                []
                ( SField TMultMany (TVar Zero)
                    : SEq (KVal (TVar (Succ Zero))) (KVal (TVar (Succ Zero))) (MkEqn (TVar Zero) (TVar Zero))
                    : []
                )
                []
                (RANom (CoRefl (TPro Zero Zero [] [])) : [])
                (c62UnitVal : [])
                (ArgTy (TCon Zero) : [])
        dSlots = SlotsField (KCon LHere) dUnit (SlotsEq (CRefl c62BoxUnitKind) SlotsNil)
     in CFieldR
            dBoxRCo
            Refl
            Refl
            (LookupAlg (LThere (LThere LHere)) AlgInd)
            LHere
            Refl
            Refl
            (SAFieldThere SAEqL)
            dSlots
            Refl
            Refl

{- | Lambda-annotation signature:
  * 0: @data Unit = MkUnit@
  * 1: @newtype Age = MkAge Unit@
  * 2: @data LamBox (a :: Type) = MkLamBox (c :: (\(_ :: a) -> MkUnit) ~N (\(_ :: a) -> MkUnit))@
-}
c62LamBoxSig :: Sig
c62LamBoxSig =
    let lifted = TTypeHead SortType (TRepBoxed (TLevVal LevLifted))
        lamTy = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany lifted lifted (TVar Zero) (TCon Zero)
     in MkDecl [] (MkCon [] : [])
            : MkNewDecl [] (TCon Zero)
            : MkDecl
                (KTy KClassSort lifted : [])
                ( MkCon
                    ( SEq
                        (KTy (KClassVal lifted) lamTy)
                        (KTy (KClassVal lifted) lamTy)
                        ( MkEqn
                            (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
                            (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
                        )
                        : []
                    )
                    : []
                )
            : []

-- | Least sound role table of 'c62LamBoxSig': @LamBox@ receives @[RNom]@ under strengthened 'RELam'.
c62LamBoxRT :: RoleTable
c62LamBoxRT = [] : [] : (RNom : []) : []

-- | Well-formedness proof for 'c62LamBoxSig'.
c62LamBoxWfSig :: WfSig c62LamBoxSig
c62LamBoxWfSig =
    let hkLamTy :: HasKind c62LamBoxSig (EType KType : []) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar Zero) (TCon Zero)) KType
        hkLamTy = KArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (KRepBoxed KLevVal) (KRepBoxed KLevVal) (KVarT EHere WKHeadSort) (KCon LHere)
        hkLam ::
            HasKind
                c62LamBoxSig
                (EType KType : [])
                (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
                (KVal (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar Zero) (TCon Zero)))
        hkLam =
            KTm
                ( TyLam
                    KMultMany
                    (ICRBoxed ICLev)
                    (KVarT EHere WKHeadSort)
                    (TyCon (LookupAlg LHere AlgInd) LHere KArgsNil SlotsNil)
                    (FreshTyFlag Zero (TCon Zero) Refl)
                    (liftedResult (KCon LHere))
                )
                (liftedResult hkLamTy)
                Refl
        kLamImg ::
            I.ImageK
                (I.Bounds (Succ Zero) (Succ Zero))
                (KVal (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar Zero) (TCon Zero)))
        kLamImg =
            I.ImageK
                ( Is
                    ( I.KTy
                        (I.IKClassVal (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))))
                        ( I.TArr
                            ModeP
                            (I.TTm (I.EMatch Unmatchable))
                            I.TMultMany
                            (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                            (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                            (I.TVar FZ)
                            (I.TCon Zero)
                        ) ::
                        I.Kind (I.Bounds (Succ Zero) (Succ Zero))
                    )
                )
                Refl
        lamImg :: I.ImageTy (I.Bounds (Succ Zero) (Succ Zero)) (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
        lamImg = I.ImageTy (Is (I.TTm (I.ELam ModeP I.TMultMany (I.TVar FZ) (I.ECon Zero Zero [] [] [] [] [])))) Refl
     in WfDeclsCons
            WfKindsNil
            (WfConsCons (WfCon WfSlotsNil) WfConsNil)
            ( WfDeclsNew
                (WfNew WfKindsNil (KCon LHere) (I.ImageTy (Is (I.TCon Zero :: I.Ty (I.Bounds Zero Zero))) Refl))
                ( WfDeclsCons
                    (WfKindsCons wfKType (I.ImageK (Is (I.KTy I.IKClassSort (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
                    ( WfConsCons
                        (WfCon (WfSlotsEq (WRKBind (wfKTyLifted hkLamTy)) (WRKBind (wfKTyLifted hkLamTy)) hkLam hkLam kLamImg kLamImg lamImg lamImg WfSlotsNil))
                        WfConsNil
                    )
                    WfDeclsNil
                )
            )

-- | Soundness of 'c62LamBoxRT' for 'c62LamBoxSig' under strengthened 'RELam'.
c62LamBoxRolesSig :: RolesSig c62LamBoxSig c62LamBoxRT
c62LamBoxRolesSig =
    let rtLifted = RTTypeHead (RTRepBoxed RTLevVal)
        rkLam = RKTyVal rtLifted (RTArr (RTTm REMatch) RTMultMany rtLifted rtLifted (RTVar LHere RGNom) RTCon)
     in RolesDecl
            RKNil
            (RCCons RSNil RCNil)
            ( RolesNew
                RKNil
                RTCon
                ( RolesDecl
                    (RKCons (RKTySort rtLifted) RKNil)
                    ( RCCons
                        ( RSEq
                            rkLam
                            rkLam
                            (RTTm (RELam RTMultMany (RTVar LHere RGNom) (RECon RTysNil RTysNil REsNil)))
                            (RTTm (RELam RTMultMany (RTVar LHere RGNom) (RECon RTysNil RTysNil REsNil)))
                            RSNil
                        )
                        RCNil
                    )
                    RolesNil
                )
            )

-- | Under strengthened 'RELam', @LamBox@ cannot accept phantom role @[RPhant]@.
c62LamBoxPhantUnsound :: RolesSig c62LamBoxSig ([] : [] : (RPhant : []) : []) -> r
c62LamBoxPhantUnsound rs = case rs of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RELam _ (RTVar LHere rge) _)) _ _) RCNil) RolesNil)) ->
        case rge of {}
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RELam _ (RTDApp ld ra) _)) _ _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTDApp ld ra) _ _) RCNil) RolesNil)) ->
        roleArgsConNotTm ld ra Refl

-- | Under strengthened 'RELam', @LamBox@ cannot accept representational role @[RRep]@.
c62LamBoxRepUnsound :: RolesSig c62LamBoxSig ([] : [] : (RRep : []) : []) -> r
c62LamBoxRepUnsound rs = case rs of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RELam _ (RTVar LHere rge) _)) _ _) RCNil) RolesNil)) ->
        case rge of {}
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RELam _ (RTDApp ld ra) _)) _ _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTDApp ld ra) _ _) RCNil) RolesNil)) ->
        roleArgsConNotTm ld ra Refl

-- | 'c62LamBoxRT' (@[[], [], [RNom]]@) is the least sound role table of 'c62LamBoxSig'.
c62LamBoxLeastRoles :: LeastRoles c62LamBoxSig c62LamBoxRT
c62LamBoxLeastRoles = MkLeastRoles c62LamBoxRolesSig $ \rs' -> case rs' of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RELam _ (RTVar LHere rge) _)) _ _) RCNil) RolesNil)) ->
        ListLECons ListLENil (ListLECons ListLENil (ListLECons (ListLECons (MkRoleLe rge) ListLENil) ListLENil))
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RELam _ (RTDApp ld ra) _)) _ _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTDApp ld ra) _ _) RCNil) RolesNil)) ->
        roleArgsConNotTm ld ra Refl

-- | Representational cast expression used in 'c62CastRBoxSig'.
c62CastRBoxExpr :: Expr
c62CastRBoxExpr =
    ECastR
        (ECon Zero Zero (TMatchability : []) [] [] [] [])
        (RCoCon Zero (RAPhant TMatchability (TVar Zero) : []))

{- | Representational-cast signature:
  * 0: @data Phant (x :: Type) = MkPhant@
  * 1: @data CastRBox (a :: Type) = MkCRB (c :: TTm (ECastR (MkPhant @Matchability) (RCoCon Phant [RAPhant Matchability a])) ~N ...)@
-}
c62CastRBoxSig :: Sig
c62CastRBoxSig =
    let lifted = TTypeHead SortType (TRepBoxed (TLevVal LevLifted))
        phantA = TApp (TCon Zero) (TVar Zero)
     in MkDecl (KTy KClassSort lifted : []) (MkCon [] : [])
            : MkDecl (KTy KClassSort lifted : []) (MkCon (SEq (KTy (KClassVal lifted) phantA) (KTy (KClassVal lifted) phantA) (MkEqn (TTm c62CastRBoxExpr) (TTm c62CastRBoxExpr)) : []) : [])
            : []

-- | Least sound role table of 'c62CastRBoxSig': @Phant@ is @[RPhant]@ and @CastRBox@ is @[RNom]@.
c62CastRBoxRT :: RoleTable
c62CastRBoxRT = (RPhant : []) : (RNom : []) : []

-- | Soundness of 'c62CastRBoxRT' for 'c62CastRBoxSig' under strengthened 'RECastR'/'RoleRCo'.
c62CastRBoxRolesSig :: RolesSig c62CastRBoxSig c62CastRBoxRT
c62CastRBoxRolesSig =
    let rtLifted = RTTypeHead (RTRepBoxed RTLevVal)
        rkPhant = RKTyVal rtLifted (RTDApp LHere (RACons (RTVar LHere RGNom) RANil))
        rCast =
            RTTm
                ( RECastR
                    (RECon (RTysCons RTMatchability RTysNil) RTysNil REsNil)
                    (RRCCon (RRAPhant RTMatchability (RTVar LHere RGNom) RRANil))
                )
     in RolesDecl
            (RKCons (RKTySort rtLifted) RKNil)
            (RCCons RSNil RCNil)
            ( RolesDecl
                (RKCons (RKTySort rtLifted) RKNil)
                (RCCons (RSEq rkPhant rkPhant rCast rCast RSNil) RCNil)
                RolesNil
            )

-- | Well-formedness proof for 'c62CastRBoxSig'.
c62CastRBoxWfSig :: WfSig c62CastRBoxSig
c62CastRBoxWfSig =
    let hkPhantMatch :: HasKind c62CastRBoxSig (EType KType : []) (TApp (TCon Zero) TMatchability) KType
        hkPhantMatch = KApp (KCon LHere) KMatchability TRKType
        hkPhantA :: HasKind c62CastRBoxSig (EType KType : []) (TApp (TCon Zero) (TVar Zero)) KType
        hkPhantA = KApp (KCon LHere) (KVarT EHere WKHeadSort) TRKType
        dPhantRCo ::
            RCoHas
                c62CastRBoxSig
                (EType KType : [])
                (RCoCon Zero (RAPhant TMatchability (TVar Zero) : []))
                (TApp (TCon Zero) TMatchability)
                (TApp (TCon Zero) (TVar Zero))
        dPhantRCo =
            RCCon
                c62CastRBoxRolesSig
                LHere
                (RCoArgsPhant RCoArgsNil)
                hkPhantMatch
                hkPhantA
        dMkPhant :: HasTypeM Irrel c62CastRBoxSig (EType KType : []) (ECon Zero Zero (TMatchability : []) [] [] [] []) (TApp (TCon Zero) TMatchability)
        dMkPhant = TyCon (LookupAlg LHere AlgInd) LHere (KArgsCons KMatchability KArgsNil) SlotsNil
        hkCast ::
            HasKind
                c62CastRBoxSig
                (EType KType : [])
                (TTm c62CastRBoxExpr)
                (KVal (TApp (TCon Zero) (TVar Zero)))
        hkCast = KTm (TyCastR dMkPhant dPhantRCo (liftedResult hkPhantA)) (liftedResult hkPhantA) Refl
        kPhantImg ::
            I.ImageK
                (I.Bounds (Succ Zero) (Succ Zero))
                (KVal (TApp (TCon Zero) (TVar Zero)))
        kPhantImg =
            I.ImageK
                (Is (I.KTy (I.IKClassVal (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))) (I.TApp (I.TCon Zero) (I.TVar FZ)) :: I.Kind (I.Bounds (Succ Zero) (Succ Zero))))
                Refl
        castImg ::
            I.ImageTy
                (I.Bounds (Succ Zero) (Succ Zero))
                (TTm c62CastRBoxExpr)
        castImg =
            I.ImageTy
                ( Is
                    ( I.TTm
                        ( I.ECastR
                            (I.ECon Zero Zero (I.TMatchability : []) [] [] [] [])
                            (I.RCoCon Zero (I.RAPhant I.TMatchability (I.TVar FZ) : []))
                        )
                    )
                )
                Refl
     in WfDeclsCons
            (WfKindsCons wfKType (I.ImageK (Is (I.KTy I.IKClassSort (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
            (WfConsCons (WfCon WfSlotsNil) WfConsNil)
            ( WfDeclsCons
                (WfKindsCons wfKType (I.ImageK (Is (I.KTy I.IKClassSort (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted))) :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
                ( WfConsCons
                    (WfCon (WfSlotsEq (WRKBind (wfKTyLifted hkPhantA)) (WRKBind (wfKTyLifted hkPhantA)) hkCast hkCast kPhantImg kPhantImg castImg castImg WfSlotsNil))
                    WfConsNil
                )
                WfDeclsNil
            )

-- | Under strengthened 'RECastR'/'RoleRCo', @CastRBox@ cannot accept phantom role @[RPhant]@.
c62CastRBoxPhantUnsound :: RolesSig c62CastRBoxSig ((RPhant : []) : (RPhant : []) : []) -> r
c62CastRBoxPhantUnsound rs = case rs of
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTVar LHere rge) RRANil)))) _ _) RCNil) RolesNil) ->
        case rge of {}
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTDApp ld ra) RRANil)))) _ _) RCNil) RolesNil) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTDApp ld ra) _ _) RCNil) RolesNil) ->
        roleArgsConNotTm ld ra Refl

-- | Under strengthened 'RECastR'/'RoleRCo', @CastRBox@ cannot accept representational role @[RRep]@.
c62CastRBoxRepUnsound :: RolesSig c62CastRBoxSig ((RPhant : []) : (RRep : []) : []) -> r
c62CastRBoxRepUnsound rs = case rs of
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTVar LHere rge) RRANil)))) _ _) RCNil) RolesNil) ->
        case rge of {}
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTDApp ld ra) RRANil)))) _ _) RCNil) RolesNil) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTDApp ld ra) _ _) RCNil) RolesNil) ->
        roleArgsConNotTm ld ra Refl

-- | 'c62CastRBoxRT' (@[[RPhant], [RNom]]@) is the least sound role table of 'c62CastRBoxSig'.
c62CastRBoxLeastRoles :: LeastRoles c62CastRBoxSig c62CastRBoxRT
c62CastRBoxLeastRoles = MkLeastRoles c62CastRBoxRolesSig $ \rs' -> case rs' of
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTVar LHere rge) RRANil)))) _ _) RCNil) RolesNil) ->
        ListLECons
            (ListLECons (MkRoleLe RGPhant) ListLENil)
            (ListLECons (ListLECons (MkRoleLe rge) ListLENil) ListLENil)
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTDApp ld ra) RRANil)))) _ _) RCNil) RolesNil) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl (RKCons (RKTySort _) RKNil) _ (RolesDecl (RKCons (RKTySort _) RKNil) (RCCons (RSEq _ _ (RTDApp ld ra) _ _) RCNil) RolesNil) ->
        roleArgsConNotTm ld ra Refl
