{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The judgments of the second kernel: kinding, coercions, index terms and
typing for the Dependent Core of the fork, with expressions in types (slice
1b and slice 6 of PLAN.md). This module is the specification. See Note
[Contexts are telescopes], Note [Expressions in types and their kinds] and
Note [Retained matches].
-}
module DHCore.Dep.Typing (
    Eqn (..),
    Slot (..),
    Con (..),
    Decl (..),
    AlgDecl (..),
    AlgEq (..),
    LookupAlg (..),
    lookupAlgInd (..),
    lookupAlgCo (..),
    lookupAlgUnique (..),
    lookupAlgParams (..),
    lookupAlgRigid (..),
    declParams (..),
    rigidDecl (..),
    familyRulesAt (..),
    idxFamilyRulesAt (..),
    declKind (..),
    Sig,
    Lookup (..),
    LE (..),
    LTNat,
    ScopedK,
    ScopedTy,
    Role (..),
    RoleTable,
    composeRole (..),
    rolesOf (..),
    revRoles (..),
    FieldsOf (..),
    Is (..),
    Is2 (..),
    lookupVal (..),
    Entry (..),
    shiftEntry (..),
    substEntry (..),
    relEntry (..),
    relCtx (..),
    LookupEntry (..),
    TypeRetKind (..),
    HigherKind (..),
    SameHigherKind (..),
    symSameHigherKind (..),
    shiftSameHigherKind (..),
    substSameHigherKind (..),
    declKindTRK (..),
    shiftKindTRK (..),
    substKindTRK (..),
    substParamsKindDTRK (..),
    sameLenKinds (..),
    sameLenKindsShift (..),
    sameLenKindsSubst (..),
    IsConcreteLev (..),
    isConcreteLevShift (..),
    isConcreteLevSubst (..),
    isConcreteLevDec (..),
    IsConcreteRep (..),
    IsConcreteReps (..),
    icrLifted (..),
    isConcretePrimRep (..),
    isConcreteRepShift (..),
    isConcreteRepsShift (..),
    isConcreteRepSubst (..),
    isConcreteRepsSubst (..),
    isConcreteRepDec (..),
    isConcreteRepsDec (..),
    IsRepIndexTy (..),
    isRepIndexTyShift (..),
    isRepIndexTySubst (..),
    WfKind (..),
    WfKindValHead (..),
    wfKType (..),
    wfKTyLifted (..),
    WfResultKind (..),
    castIndex (..),
    kArrLifted (..),
    isConcreteRepKind (..),
    primRepTyKind (..),
    HasKind (..),
    KRepTys (..),
    KUTupleTys (..),
    KArgs (..),
    KFields (..),
    KCoHas (..),
    CoHas (..),
    CoArgs (..),
    SlotAt (..),
    RoleGe (..),
    RoleKind (..),
    RoleKinds (..),
    RoleTy (..),
    RoleTys (..),
    RoleRCo (..),
    RoleRCos (..),
    RoleRArgs (..),
    RoleSubMultCo (..),
    RoleSizeSubEv (..),
    RoleCloseCoTarget (..),
    RoleExpr (..),
    RoleExprs (..),
    RoleArgs (..),
    freshFlagSlots (..),
    fieldSlotRole (..),
    fieldSlotRoleGeRep (..),
    RoleSlots (..),
    RoleCons (..),
    RolesOk (..),
    RolesSig,
    RCoHas (..),
    RCoList (..),
    RCoArgs (..),
    SubMultHas (..),
    sizeOrdLeftKind (..),
    sizeOrdLeftSort (..),
    IsSizeOrdPred (..),
    isSizeOrdPredDec (..),
    isSizeOrdPredShift (..),
    isSizeOrdPredSubst (..),
    FreshSlots (..),
    FreshBelowTy (..),
    SizeMono (..),
    isPrimOrSolo (..),
    PolarField (..),
    PolarSlots (..),
    PolarCons (..),
    CloseCoSlotsOk (..),
    CloseCoConsOk (..),
    CloseCoTargetOk (..),
    IsCloseCoVal (..),
    shiftIsCloseCoVal (..),
    substIsCloseCoVal (..),
    SizeOrdHas (..),
    SizeSubHas (..),
    SlotMultsOk (..),
    FieldMultsOk (..),
    EvalMode (..),
    SMode (..),
    ModeLe (..),
    HasTypeM (..),
    HasType,
    RuntimeType (..),
    SomeRuntimeType (..),
    liftedResult (..),
    soloResult (..),
    primitiveResult (..),
    runtimeTypeRepKind (..),
    runtimeTypeKind (..),
    kutupleRepsKind (..),
    utupleExprsRepsKind (..),
    utupleExprsTypes (..),
    UTupleExprsOkM (..),
    UTupleExprsOk,
    SameLenTys (..),
    sameLenTysShift,
    sameLenTysSubst,
    USumAltsOkM (..),
    USumAltsOk,
    SoloArmMult (..),
    soloArmMultShift (..),
    soloArmMultSubst (..),
    LitBranchesM (..),
    LitBranches,
    SlotsOkM (..),
    SlotsOk,
    AltsOkM (..),
    AltsOk,
    AltsROkM (..),
    AltsROk,
    lenCtx (..),
    paramCtxAcc (..),
    paramCtx (..),
    entryKind (..),
    entryKinds (..),
    WfSig,
    WfDecls (..),
    FamilyFormation (..),
    WfFamilyRules (..),
    WfIdxFamilyRules (..),
    WfNew (..),
    WfCons (..),
    WfCon (..),
    WfKinds (..),
    WfSlots (..),
    MatchHeads (..),
    RigidHead (..),
    rigidHead (..),
    TyHead (..),
    SameRetVis (..),
    FunView (..),
    Apart (..),
    SameKindTag (..),
    sameKindTagDec (..),
    sameKindTagRefl (..),
    typeRetKindAdjust (..),
    typeRetKindInstCo (..),
    shiftSameKindTag (..),
    substSameKindTag (..),
    LamValue (..),
    DelayValue (..),
    FunSubMult (..),
    funSubMultAtom (..),
    PackedWitness (..),
    witnessOfPack (..),
    pushedParts (..),
    CastRValue (..),
    PrimFieldReduction (..),
    Value (..),
    isCast (..),
    CastView (..),
    castView (..),
    isCastNot (..),
    isCastShift (..),
    isCastSubst (..),
    Step (..),
    NonCastSteps (..),
    Star (..),
    StepsTo,
) where

import DHCore.Dep.AlmostDevoid (DevoidCo (..), DevoidKCo (..))
import DHCore.Dep.Ends (
    allFreshPlan (..),
    applyOrd (..),
    conPushTy (..),
    kpushEs (..),
    kpushKos (..),
    kpushParams (..),
    kpushXs (..),
    planMatchesArgs (..),
    pushCloseCoEs (..),
    pushCloseCoKos (..),
    pushCloseCoXs (..),
    pushEsOrdR (..),
    pushKosOrdR (..),
    pushSizeSubEs (..),
    pushSizeSubKos (..),
    pushXsOrdR (..),
    slotsPushTy (..),
 )
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), consistentRules (..), executableRules (..), nextVar (..), patternArgs (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Family.RegistryToken (linkedParameters (..))
import DHCore.Dep.Family.Select (SelectedAt)
import DHCore.Dep.Fresh (FreshK, FreshTy, FreshTys, LetIndexOk (..), Neq, freshBoth (..), freshFlagK (..), freshFlagTy (..))
import DHCore.Dep.Indexed (ScopedK, ScopedTy)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Prim (litLT (..))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.Prim.Ops (
    evalPrimOp1Lit (..),
    evalPrimOp2Lit (..),
    primOp1ArgTy (..),
    primOp1ResTy (..),
    primOp2Arg1Ty (..),
    primOp2Arg2Ty (..),
    primOp2ResTy (..),
 )
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Retained
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields (FieldStep, FieldsReady)
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Contexts are telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A context is a list of entries; index 0 is the most recent entry. The types
of an entry are relative to the entries after it in the list (the entries
that were in scope when it was bound). A binder conses its entry without a
change to the rest. A lookup at position @x@ shifts the entry @x + 1@ times
('LookupEntry'), so that its types are relative to the whole context.
-}

{- Note [Expressions in types and their kinds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
As in Pico (Eisenberg's thesis, chapter 5), any expression of any type @a@
of kind 'KType' can occur in a type (Note [Expressions in types] in
"DHCore.Dep.Syntax"). A variable of type @a@ has the kind @KTy a@ ('KVarR'
for a retained variable, 'KVarO' for an ordinary one, 'KVarTR' for a
relevant type variable), and 'TTm' @e@ has the kind @KTy a@ when @e@ has
the type @a@ and 'TTm' @e@ is its canonical form ('KTm'), with @e@ checked
in @Rel(Γ)@ (Note [Relevance in types]). So kinding and typing depend on
each other, and a kinded type is canonical (Note [Type variables in
expressions] in "DHCore.Dep.Syntax").

The type form of an expression is 'reflect': a variable, a vanilla
constructor tree ('TPro'), or 'TTm' of the expression. A retained function
binds a term of any type of kind 'KType' ('KPi', 'TyLamR'). The argument
of a dependent application has the domain type, and the rule gives the body
type with the argument ('instTm'). A retained match types its alternatives
against an index and a coercion from that index to the form of its
scrutinee.

The rules for an ordinary lambda and a @let@ remove the binder from the
body type ('lowerTy'), so they check that the binder does not occur in it
('FreshTy'). The rule for a coercion application substitutes the coercion
('instCo'), because an expression in a type can mention a coercion
variable.

Equality of types stays syntactic; a cast needs a coercion. The coercion
'CoStep' relates an expression in a type to its reduct, as in Pico, where
equality includes beta reduction (section 5.8.7); only the reduction makes
it.
-}

{- Note [Open matchability metadata]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The metadata of 'KFun', 'TArr' and 'TAll' has kind @KTy TMatchability@.
It is in the scope that encloses the arrow. A substitution visits it
before it enters the binder. Role inference checks the metadata at
nominal role. The congruence rules use the same metadata on both sides.

'KCast' and 'RCInstArr' transport an argument between the two arrow
kinds of a universal coercion. Their metadata can differ syntactically.
The coercion supplies nominal equality of the metadata through its
binder kinds. 'MHTyped' requires the literal 'Matchable' at the head's
checked kind.
-}

{- Note [Concrete unboxed results]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'KPrim' gives each primitive type its runtime representation. 'KSolo'
checks the one lifted field of a native singleton result. 'KArrPrim'
permits a lifted argument and a concrete primitive result. The ordinary
function itself has kind 'KType'. The rules for retained functions, type
abstractions, and coercion abstractions require a lifted body type. A
lifted function that returns a primitive can be the body type of any of
these abstractions. Both strict case forms accept lifted or concrete
primitive results. General quantification over unboxed runtime sorts
requires additional kinding rules.

A term cast can target a lifted type or a concrete primitive. The checker
requires the same runtime representation at both ends. The declarative
rules use the target kind and coercion evidence. This permits
preservation to construct the result cast after it projects an arrow
coercion. Closed progress uses the representational consistency theorem
to discriminate primitive and algebraic heads.
-}

{- Note [Retained matches]
~~~~~~~~~~~~~~~~~~~~~~~~~~
In the fork's Core, an alternative of a match on a retained scrutinee binds
the fields and a coercion @scrut ~# C \@ts fields@. Here an alternative of
'ECaseR' is a retained function of the fields and then a function of that
coercion; 'altTy' gives its type, against the index @i@ and the datatype
type arguments @ts@ of the match. The match carries @i@ and a coercion from
@i@ to the form of its scrutinee. A match on a constructor tree gives this
coercion to the alternative, and a step of the scrutinee extends it with
'CoStep'. The importer gives @i = reflect scrut@ and the reflexive
coercion. See PLAN.md (slice 1b) for why the index is not the scrutinee
itself, as in Pico.
-}

-- | An entry of a context.
data Entry
    = -- | A type variable of a kind.
      EType Kind
    | -- | An ordinary term variable of a type.
      ETerm Ty
    | -- | A retained term variable of a type.
      ERet Ty
    | -- | A coercion variable for @t1 ~ t2@.
      ECoer Ty Ty
    | ECoerR Ty Ty
    | {- | A type variable of the kind @KTy a@, relevant: the variable can
      occur in expressions at type @a@. Only 'relCtx' makes it. See Note
      [Relevance in types].
      -}
      ETypeR Ty
    | -- | A zero-bit size ordering evidence binder for predicate @p@.
      ESizeOrd Ty
    | -- | A zero-bit size subtyping evidence binder for @SizeSub# a b@.
      ESizeSub Ty Ty
    deriving (Eq, Show)

-- | Make a gap at position @c@ in the types of an entry.
shiftEntry :: Nat -> Entry -> Entry
shiftEntry c (EType k) = EType (shiftKind c k)
shiftEntry c (ETerm a) = ETerm (shiftTy c a)
shiftEntry c (ERet a) = ERet (shiftTy c a)
shiftEntry c (ECoer t1 t2) = ECoer (shiftTy c t1) (shiftTy c t2)
shiftEntry c (ECoerR t1 t2) = ECoerR (shiftTy c t1) (shiftTy c t2)
shiftEntry c (ETypeR a) = ETypeR (shiftTy c a)
shiftEntry c (ESizeOrd p) = ESizeOrd (shiftTy c p)
shiftEntry c (ESizeSub a b) = ESizeSub (shiftTy c a) (shiftTy c b)

-- | Substitute at position @c@ in the types of an entry.
substEntry :: Nat -> Repl -> Entry -> Entry
substEntry c s (EType k) = EType (substKind c s k)
substEntry c s (ETerm a) = ETerm (substTy c s a)
substEntry c s (ERet a) = ERet (substTy c s a)
substEntry c s (ECoer t1 t2) = ECoer (substTy c s t1) (substTy c s t2)
substEntry c s (ECoerR t1 t2) = ECoerR (substTy c s t1) (substTy c s t2)
substEntry c s (ETypeR a) = ETypeR (substTy c s a)
substEntry c s (ESizeOrd p) = ESizeOrd (substTy c s p)
substEntry c s (ESizeSub a b) = ESizeSub (substTy c s a) (substTy c s b)

{- Note [Relevance in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
As in Pico (Eisenberg's thesis, section 5.3), only a relevant variable can
occur in an expression ('Ty_Var' needs "a:Rel κ ∈ Γ"). A type variable is
irrelevant: it does not exist at run time. A type and the premises of a
coercion do not exist at run time either, so Pico checks them in @Rel(Γ)@,
"marking all variables relevant": "all premises involving coercions use
Rel(Γ), as all coercions are erased and are thus irrelevant".

The kernel checks the expression of a type ('KTm') and the reduct of a
reduction coercion ('CStep') in 'relCtx' @g@, where a type variable of the
kind @KTy a@ becomes 'ETypeR' @a@. Such a variable has the kind @KTy a@
('KVarTR') and, as an expression, the type @a@ ('TyVarTR'). Other entries
do not change: a type variable of kind 'KType' has no expression, and a
coercion premise mentions expressions only through types and 'CStep'. So
@forall n m. Tag (plus n m)@ is well kinded, but the body of @forall n.
...@ cannot use @n@ as an expression.

A substitution for an 'ETypeR' variable gives a kinded type and its typed
canonical expression ('HitTypeR' in "DHCore.Dep.Subst"). NOTES.md records
why the kernel has this entry form and not a well-formedness invariant of
the context.
-}

-- | The relevant form of an entry. See Note [Relevance in types].
relEntry :: Entry -> Entry
relEntry (EType (KTy KClassSort h)) = EType (KTy KClassSort h)
relEntry (EType (KTy (KClassVal _) a)) = ETypeR a
relEntry (EType (KFun m k1 k2)) = EType (KFun m k1 k2)
relEntry (EType (KCoFun t1 t2 k)) = EType (KCoFun t1 t2 k)
relEntry (ETerm a) = ETerm a
relEntry (ERet a) = ERet a
relEntry (ECoer t1 t2) = ECoer t1 t2
relEntry (ECoerR t1 t2) = ECoerR t1 t2
relEntry (ETypeR a) = ETypeR a
relEntry (ESizeOrd p) = ESizeOrd p
relEntry (ESizeSub a b) = ESizeSub a b

-- | @Rel(Γ)@: every entry in its relevant form. See Note [Relevance in types].
relCtx :: List Entry -> List Entry
relCtx [] = []
relCtx (en : g) = relEntry en : relCtx g

{- | @LookupEntry g x en@: the entry at position @x@ of the context @g@ is
@en@, with its types relative to the whole context. See Note [Contexts are
telescopes].
-}
type LookupEntry :: List Entry -> Nat -> Entry -> Type
data LookupEntry g x en where
    EHere :: LookupEntry (en : g) Zero (shiftEntry Zero en)
    EThere :: LookupEntry g x en -> LookupEntry (b : g) (Succ x) (shiftEntry Zero en)

-- | Every declaration kind returns 'KType'.
declKindTRK :: foreach (ks :: List Kind) -> TypeRetKind (declKind ks)
declKindTRK [] = TRKType
declKindTRK (_ : _) = TRKFun

-- | Depth-tracked parameter substitution preserves 'TypeRetKind'.
substParamsKindDTRK :: forall (d :: Nat) (env :: List Arg) k. TypeRetKind k -> TypeRetKind (substParamsKindD d env k)
substParamsKindDTRK TRKType = TRKType
substParamsKindDTRK TRKFun = TRKFun
substParamsKindDTRK TRKCoFun = TRKCoFun

-- | Witness that a declared existential slot kind uses a 'TagTyArr' slot marker (non-lifted 'KTy KClassSort', 'KFun', or 'KCoFun').
type HigherKind :: Kind -> Type
data HigherKind k where
    HKType :: isLiftedTypeHead h :~: False -> HigherKind (KTy KClassSort h)
    HKFun :: HigherKind (KFun m k1 k2)
    HKCoFun :: HigherKind (KCoFun t1 t2 k)

-- | Witness that two kinds share the same type-level outer constructor ('KTy KClassSort', 'KFun', or 'KCoFun').
type SameHigherKind :: Kind -> Kind -> Type
data SameHigherKind k1 k2 where
    SHKType :: SameHigherKind (KTy KClassSort h1) (KTy KClassSort h2)
    SHKFun :: SameHigherKind (KFun m1 k1a k1b) (KFun m2 k2a k2b)
    SHKCoFun :: SameHigherKind (KCoFun t1 s1 k1) (KCoFun t2 s2 k2)

-- | Symmetry of 'SameHigherKind'.
symSameHigherKind :: SameHigherKind k1 k2 -> SameHigherKind k2 k1
symSameHigherKind SHKType = SHKType
symSameHigherKind SHKFun = SHKFun
symSameHigherKind SHKCoFun = SHKCoFun

-- | Shifting preserves 'SameHigherKind'.
shiftSameHigherKind :: forall (c :: Nat) k1 k2. SameHigherKind k1 k2 -> SameHigherKind (shiftKind c k1) (shiftKind c k2)
shiftSameHigherKind SHKType = SHKType
shiftSameHigherKind SHKFun = SHKFun
shiftSameHigherKind SHKCoFun = SHKCoFun

-- | Substitution preserves 'SameHigherKind'.
substSameHigherKind :: forall (c :: Nat) (s :: Repl) k1 k2. SameHigherKind k1 k2 -> SameHigherKind (substKind c s k1) (substKind c s k2)
substSameHigherKind SHKType = SHKType
substSameHigherKind SHKFun = SHKFun
substSameHigherKind SHKCoFun = SHKCoFun

-- | True when a parameter-kind telescope and a type-argument list have the same length.
sameLenKinds :: List Kind -> List Ty -> Bool
sameLenKinds [] [] = True
sameLenKinds (_ : ks) (_ : ts) = sameLenKinds ks ts
sameLenKinds [] (_ : _) = False
sameLenKinds (_ : _) [] = False

-- | Shifting preserves 'sameLenKinds'.
sameLenKindsShift :: foreach (c :: Nat) (ks :: List Kind) (ts :: List Ty) -> sameLenKinds ks (shiftTys c ts) :~: sameLenKinds ks ts
sameLenKindsShift _ [] [] = Refl
sameLenKindsShift _ [] (_ : _) = Refl
sameLenKindsShift _ (_ : _) [] = Refl
sameLenKindsShift c (_ : ks) (_ : ts) = sameLenKindsShift c ks ts

-- | Substitution preserves 'sameLenKinds'.
sameLenKindsSubst :: foreach (c :: Nat) (s :: Repl) (ks :: List Kind) (ts :: List Ty) -> sameLenKinds ks (substTys c s ts) :~: sameLenKinds ks ts
sameLenKindsSubst _ _ [] [] = Refl
sameLenKindsSubst _ _ [] (_ : _) = Refl
sameLenKindsSubst _ _ (_ : _) [] = Refl
sameLenKindsSubst c s (_ : ks) (_ : ts) = sameLenKindsSubst c s ks ts

-- | Witness that a levity term is concrete ('TLevVal').
type IsConcreteLev :: Ty -> Type
data IsConcreteLev l where
    ICLev :: IsConcreteLev (TLevVal lv)

-- | Shifting preserves 'IsConcreteLev'.
isConcreteLevShift :: forall (c :: Nat) l. IsConcreteLev l -> IsConcreteLev (shiftTy c l)
isConcreteLevShift ICLev = ICLev

-- | Substitution preserves 'IsConcreteLev'.
isConcreteLevSubst :: forall (c :: Nat) (s :: Repl) l. IsConcreteLev l -> IsConcreteLev (substTy c s l)
isConcreteLevSubst ICLev = ICLev

-- | Decide whether a levity term is concrete.
isConcreteLevDec :: foreach (l :: Ty) -> Maybe (IsConcreteLev l)
isConcreteLevDec (TLevVal _) = Just ICLev
isConcreteLevDec _ = Nothing

-- | Witness that a runtime representation term is concrete (no open representation or levity variables).
type IsConcreteRep :: Ty -> Type
data IsConcreteRep r where
    ICRBoxed :: IsConcreteLev l -> IsConcreteRep (TRepBoxed l)
    ICRScalar :: IsConcreteRep (TRepScalar sr)
    ICRTuple :: IsConcreteReps rs -> IsConcreteRep (TRepTuple rs)
    ICRSum :: IsConcreteReps rs -> IsConcreteRep (TRepSum rs)

-- | 'IsConcreteRep' on every element of a representation list.
type IsConcreteReps :: List Ty -> Type
data IsConcreteReps rs where
    ICRsNil :: IsConcreteReps []
    ICRsCons :: IsConcreteRep r -> IsConcreteReps rs -> IsConcreteReps (r : rs)

-- | Concrete witness for 'LiftedRepTy'.
icrLifted :: IsConcreteRep LiftedRepTy
icrLifted = ICRBoxed ICLev

-- | Every primitive type has a concrete runtime representation.
isConcretePrimRep :: foreach (p :: PrimTy) -> IsConcreteRep (primRepTy p)
isConcretePrimRep PInt = ICRScalar
isConcretePrimRep PChar = ICRScalar
isConcretePrimRep PWord = ICRScalar
isConcretePrimRep PFloat = ICRScalar
isConcretePrimRep PDouble = ICRScalar
isConcretePrimRep PByteArray = ICRBoxed ICLev
isConcretePrimRep PUnit = ICRTuple ICRsNil
isConcretePrimRep PAddr = ICRScalar
isConcretePrimRep PInt8 = ICRScalar
isConcretePrimRep PInt16 = ICRScalar
isConcretePrimRep PInt32 = ICRScalar
isConcretePrimRep PInt64 = ICRScalar
isConcretePrimRep PWord8 = ICRScalar
isConcretePrimRep PWord16 = ICRScalar
isConcretePrimRep PWord32 = ICRScalar
isConcretePrimRep PWord64 = ICRScalar

-- | Shifting preserves 'IsConcreteRep'.
isConcreteRepShift :: forall (c :: Nat) r. IsConcreteRep r -> IsConcreteRep (shiftTy c r)
isConcreteRepShift (ICRBoxed cl) = ICRBoxed (isConcreteLevShift @c cl)
isConcreteRepShift ICRScalar = ICRScalar
isConcreteRepShift (ICRTuple crs) = ICRTuple (isConcreteRepsShift @c crs)
isConcreteRepShift (ICRSum crs) = ICRSum (isConcreteRepsShift @c crs)

-- | Shifting preserves 'IsConcreteReps'.
isConcreteRepsShift :: forall (c :: Nat) rs. IsConcreteReps rs -> IsConcreteReps (shiftTys c rs)
isConcreteRepsShift ICRsNil = ICRsNil
isConcreteRepsShift (ICRsCons cr crs) = ICRsCons (isConcreteRepShift @c cr) (isConcreteRepsShift @c crs)

-- | Substitution preserves 'IsConcreteRep'.
isConcreteRepSubst :: forall (c :: Nat) (s :: Repl) r. IsConcreteRep r -> IsConcreteRep (substTy c s r)
isConcreteRepSubst (ICRBoxed cl) = ICRBoxed (isConcreteLevSubst @c @s cl)
isConcreteRepSubst ICRScalar = ICRScalar
isConcreteRepSubst (ICRTuple crs) = ICRTuple (isConcreteRepsSubst @c @s crs)
isConcreteRepSubst (ICRSum crs) = ICRSum (isConcreteRepsSubst @c @s crs)

-- | Substitution preserves 'IsConcreteReps'.
isConcreteRepsSubst :: forall (c :: Nat) (s :: Repl) rs. IsConcreteReps rs -> IsConcreteReps (substTys c s rs)
isConcreteRepsSubst ICRsNil = ICRsNil
isConcreteRepsSubst (ICRsCons cr crs) = ICRsCons (isConcreteRepSubst @c @s cr) (isConcreteRepsSubst @c @s crs)

-- | Decide whether a runtime representation term is concrete.
isConcreteRepDec :: foreach (r :: Ty) -> Maybe (IsConcreteRep r)
isConcreteRepDec (TRepBoxed l) = case isConcreteLevDec l of
    Just cl -> Just (ICRBoxed cl)
    Nothing -> Nothing
isConcreteRepDec (TRepScalar _) = Just ICRScalar
isConcreteRepDec (TRepTuple rs) = case isConcreteRepsDec rs of
    Just crs -> Just (ICRTuple crs)
    Nothing -> Nothing
isConcreteRepDec (TRepSum rs) = case isConcreteRepsDec rs of
    Just crs -> Just (ICRSum crs)
    Nothing -> Nothing
isConcreteRepDec _ = Nothing

-- | Decide whether every element of a representation list is concrete.
isConcreteRepsDec :: foreach (rs :: List Ty) -> Maybe (IsConcreteReps rs)
isConcreteRepsDec [] = Just ICRsNil
isConcreteRepsDec (r : rs) = case isConcreteRepDec r of
    Just cr -> case isConcreteRepsDec rs of
        Just crs -> Just (ICRsCons cr crs)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Witness that a type is a pure levity or runtime-representation index form (used by 'TyRepIndex' at 'Irrel').
type IsRepIndexTy :: Ty -> Type
data IsRepIndexTy t where
    IRILevVal :: IsRepIndexTy (TLevVal lv)
    IRIRepBoxed :: IsRepIndexTy (TRepBoxed l)
    IRIRepScalar :: IsRepIndexTy (TRepScalar sr)
    IRIRepTuple :: IsRepIndexTy (TRepTuple rs)
    IRIRepSum :: IsRepIndexTy (TRepSum rs)

-- | Shifting preserves 'IsRepIndexTy'.
isRepIndexTyShift :: forall (c :: Nat) t. IsRepIndexTy t -> IsRepIndexTy (shiftTy c t)
isRepIndexTyShift IRILevVal = IRILevVal
isRepIndexTyShift IRIRepBoxed = IRIRepBoxed
isRepIndexTyShift IRIRepScalar = IRIRepScalar
isRepIndexTyShift IRIRepTuple = IRIRepTuple
isRepIndexTyShift IRIRepSum = IRIRepSum

-- | Substitution preserves 'IsRepIndexTy'.
isRepIndexTySubst :: forall (c :: Nat) (s :: Repl) t. IsRepIndexTy t -> IsRepIndexTy (substTy c s t)
isRepIndexTySubst IRILevVal = IRILevVal
isRepIndexTySubst IRIRepBoxed = IRIRepBoxed
isRepIndexTySubst IRIRepScalar = IRIRepScalar
isRepIndexTySubst IRIRepTuple = IRIRepTuple
isRepIndexTySubst IRIRepSum = IRIRepSum

-- | Value-head runtime witness needed by 'KVarT' when its entry has a value-index kind.
type WfKindValHead :: Sig -> List Entry -> Kind -> Type
data WfKindValHead sig g k where
    WKHeadSort :: WfKindValHead sig g (KTy KClassSort h)
    WKHeadVal :: RuntimeType sig g h a -> WfKindValHead sig g (KTy (KClassVal h) a)
    WKHeadFun :: WfKindValHead sig g (KFun m k1 k2)
    WKHeadCoFun :: WfKindValHead sig g (KCoFun t1 t2 k)

-- | A well-formed bindable kind in context @g@ (excludes the super-sort @KTy KClassSort TSort@).
type WfKind :: Sig -> List Entry -> Kind -> Type
data WfKind sig g k where
    WfKTypeHead :: HasKind sig g r (KVal TRuntimeRep) -> WfKind sig g (KTy KClassSort (TTypeHead s r))
    WfKTy :: HasKind sig g r (KVal TRuntimeRep) -> HasKind sig g a (KTy KClassSort (TTypeHead s r)) -> WfKind sig g (KTy (KClassVal (TTypeHead s r)) a)
    WfKFun :: HasKind sig g m (KVal TMatchability) -> WfKind sig g k1 -> WfKind sig (EType k1 : g) k2 -> TypeRetKind k2 -> WfKind sig g (KFun m k1 k2)
    WfKCoFun :: HasKind sig g t1 k1 -> HasKind sig g t2 k2 -> WfKind sig (ECoer t1 t2 : g) k -> TypeRetKind k -> WfKind sig g (KCoFun t1 t2 k)

-- | Well-formedness witness for lifted 'KType'.
wfKType :: WfKind sig g KType
wfKType = WfKTypeHead (KRepBoxed KLevVal)

-- | Well-formedness witness for a lifted value-index kind.
wfKTyLifted :: HasKind sig g a KType -> WfKind sig g (KVal a)
wfKTyLifted = WfKTy (KRepBoxed KLevVal)

-- | Well-formed result kind of 'HasKind', extending bindable 'WfKind' with the stratified super-sort @TSort@.
type WfResultKind :: Sig -> List Entry -> Kind -> Type
data WfResultKind sig g k where
    WRKBind :: WfKind sig g k -> WfResultKind sig g k
    WRKSort :: WfResultKind sig g (KTy KClassSort TSort)

-- | Well-kinded list of runtime representations (@RuntimeRep@).
type KRepTys :: Sig -> List Entry -> List Ty -> Type
data KRepTys sig g rs where
    KRepTysNil :: KRepTys sig g []
    KRepTysCons :: HasKind sig g r (KVal TRuntimeRep) -> KRepTys sig g rs -> KRepTys sig g (r : rs)

-- | Well-kinded element representations and types of an unboxed tuple or unboxed sum.
type KUTupleTys :: Sig -> List Entry -> List Ty -> List Ty -> Type
data KUTupleTys sig g rs ts where
    KUTupleTysNil :: KUTupleTys sig g [] []
    KUTupleTysCons ::
        HasKind sig g r (KVal TRuntimeRep) ->
        HasKind sig g t (KTy KClassSort (TTypeHead SortType r)) ->
        KUTupleTys sig g rs ts ->
        KUTupleTys sig g (r : rs) (t : ts)

{- | Kinding. See Note [Expressions in types and their kinds]. The domain of
a dependent function type has kind 'KType'.
-}
type HasKind :: Sig -> List Entry -> Ty -> Kind -> Type
data HasKind sig g t k where
    KVarT :: LookupEntry g x (EType k) -> WfKindValHead sig (relCtx g) k -> HasKind sig g (TVar x) k
    KVarTR :: LookupEntry g x (ETypeR a) -> RuntimeType sig (relCtx g) h a -> HasKind sig g (TVar x) (KTy (KClassVal h) a)
    KVarR :: LookupEntry g x (ERet a) -> RuntimeType sig (relCtx g) h a -> HasKind sig g (TVar x) (KTy (KClassVal h) a)
    KVarO :: LookupEntry g x (ETerm a) -> RuntimeType sig (relCtx g) h a -> HasKind sig g (TVar x) (KTy (KClassVal h) a)
    KHidden :: TypeRetKind k -> HasTypeM Irrel sig (relCtx g) pkg (TExists f k b) -> HasKind sig g (THidden pkg) k
    KFamily :: Lookup sig f (MkFamilyDecl ks mode rules) -> KArgs sig g args ks [] -> HasKind sig g (TFam f args) KType
    KIdxFamily ::
        Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
        KArgs sig g args ks [] ->
        HasKind sig g (substParams (revTys args) res) KType ->
        HasKind sig g (TFam f args) (KVal (substParams (revTys args) res))
    KTypeHead :: HasKind sig g r (KVal TRuntimeRep) -> HasKind sig g (TTypeHead s r) (KTy KClassSort TSort)
    KLevity :: HasKind sig g TLevity KType
    KLevVal :: HasKind sig g (TLevVal lv) (KVal TLevity)
    KRuntimeRep :: HasKind sig g TRuntimeRep KType
    KRepBoxed :: HasKind sig g l (KVal TLevity) -> HasKind sig g (TRepBoxed l) (KVal TRuntimeRep)
    KRepScalar :: HasKind sig g (TRepScalar sr) (KVal TRuntimeRep)
    KRepTuple :: KRepTys sig g rs -> HasKind sig g (TRepTuple rs) (KVal TRuntimeRep)
    KRepSum :: KRepTys sig g rs -> HasKind sig g (TRepSum rs) (KVal TRuntimeRep)
    KStatePrim :: HasKind sig g s KType -> HasKind sig g (TStatePrim s) (KTy KClassSort (TTypeHead SortType (TRepTuple [])))
    KUTuple :: KUTupleTys sig g rs ts -> HasKind sig g (TUnboxedTuple rs ts) (KTy KClassSort (TTypeHead SortType (TRepTuple rs)))
    KUSum :: KUTupleTys sig g rs ts -> HasKind sig g (TUnboxedSum rs ts) (KTy KClassSort (TTypeHead SortType (TRepSum rs)))
    KPrim :: HasKind sig g (TPrim p) (KTy KClassSort (TTypeHead SortType (primRepTy p)))
    KSolo :: HasKind sig g field KType -> HasKind sig g (TSolo field) KSoloRep
    KMatchability :: HasKind sig g TMatchability KType
    KMultiplicity :: HasKind sig g TMultiplicity KType
    KMultOne :: HasKind sig g TMultOne (KVal TMultiplicity)
    KMultMany :: HasKind sig g TMultMany (KVal TMultiplicity)
    KMultMul ::
        HasKind sig g p (KVal TMultiplicity) ->
        HasKind sig g q (KVal TMultiplicity) ->
        HasKind sig g (TMultMul p q) (KVal TMultiplicity)
    KSize :: HasKind sig g TSize KType
    KExtSize :: HasKind sig g TExtSize KType
    KSize0 :: HasKind sig g TSize0 (KVal TSize)
    KSizeUp :: HasKind sig g i (KVal TSize) -> HasKind sig g (TSizeUp i) (KVal TSize)
    KSizeMax :: HasKind sig g i (KVal TSize) -> HasKind sig g j (KVal TSize) -> HasKind sig g (TSizeMax i j) (KVal TSize)
    KSizeFin :: HasKind sig g i (KVal TSize) -> HasKind sig g (TSizeFin i) (KVal TExtSize)
    KSizeInfty :: HasKind sig g TSizeInfty (KVal TExtSize)
    KSizeLt ::
        HasKind sig g i (KVal TSize) ->
        HasKind sig g j (sizeSortKind s) ->
        HasKind sig g (TSizeLt s i j) KZeroBitConstraint
    KSizeLe ::
        HasKind sig g i (sizeSortKind s) ->
        HasKind sig g j (sizeSortKind s) ->
        HasKind sig g (TSizeLe s i j) KZeroBitConstraint
    KSizeSub ::
        HasKind sig g a KType ->
        HasKind sig g b KType ->
        HasKind sig g (TSizeSub a b) KZeroBitConstraint
    KDelayed ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g i (sizeSortKind s) ->
        HasKind sig g f (KFun mf (KVal TSize) KType) ->
        HasKind sig g (TDelayed s mf i f) KType
    KSizeArr ::
        HasKind sig g p KZeroBitConstraint ->
        HasKind sig g b KType ->
        HasKind sig g (TSizeArr p b) KType
    KArr ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g r1 (KVal TRuntimeRep) ->
        HasKind sig g r2 (KVal TRuntimeRep) ->
        HasKind sig g a (KTy KClassSort (TTypeHead s1 r1)) ->
        HasKind sig g b (KTy KClassSort (TTypeHead s2 r2)) ->
        HasKind sig g (TArr tm mf mp (TTypeHead s1 r1) (TTypeHead s2 r2) a b) KType
    KAll :: HasKind sig g mf (KVal TMatchability) -> WfKind sig g k -> HasKind sig (EType k : g) b KType -> HasKind sig g (TAll tm mf k b) KType
    KExists :: WfKind sig g k -> HasKind sig (EType k : g) b KType -> HasKind sig g (TExists flag k b) KType
    KPi ::
        mkRetFun tm vis mp a b :~: TPi tm vis mp a b ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a KType ->
        HasKind sig (ERet a : g) b KType ->
        HasKind sig g (TPi tm vis mp a b) KType
    KCoArr ::
        WfResultKind sig g k1 ->
        WfResultKind sig g k2 ->
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        HasKind sig (ECoer t1 t2 : g) b KType ->
        HasKind sig g (TCoArr k1 k2 t1 t2 b) KType
    KCoArrR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        HasKind sig (ECoerR t1 t2 : g) b KType ->
        HasKind sig g (TCoArrR t1 t2 b) KType
    KCon :: (rigidDecl decl ~ True) => Lookup sig d decl -> HasKind sig g (TCon d) (substParamsKind [] (declKind (declParams decl)))
    KApp ::
        HasKind sig g f (KFun m k1 k2) ->
        HasKind sig g a k1 ->
        TypeRetKind k2 ->
        HasKind sig g (TApp f a) (substKind Zero (typeRepl a) k2)
    KCApp ::
        HasKind sig g f (KCoFun t1 t2 k) ->
        CoHas sig (relCtx g) co t1 t2 ->
        TypeRetKind k ->
        HasKind sig g (TCApp f co) (substKind Zero (coerRepl co) k)
    KCast ::
        SameHigherKind k1 k2 ->
        HasKind sig g t k1 ->
        KCoHas sig g kco k1 k2 ->
        HasKind sig g (TCast t kco) k2
    KPro ::
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        Lookup cs i (MkCon slots) ->
        FieldsOf slots mpis fts ->
        KFields sig g fs fts (tyArgs (revTys ts)) ->
        HasKind sig g (TPro d i ts fs) (KVal (tConApp d ts))
    KTm :: HasTypeM Irrel sig (relCtx g) e a -> RuntimeType sig (relCtx g) h a -> reflect e :~: TTm e -> HasKind sig g (TTm e) (KTy (KClassVal h) a)

{- | The arguments of a datatype against its parameter telescope. The reversed
environment @env@ holds the earlier arguments (most recent at index 0).
-}
type KArgs :: Sig -> List Entry -> List Ty -> List Kind -> List Ty -> Type
data KArgs sig g ts ks env where
    KArgsNil :: KArgs sig g [] [] env
    KArgsCons ::
        HasKind sig g t (substParamsKind env k) ->
        KArgs sig g ts ks (t : env) ->
        KArgs sig g (t : ts) (k : ks) env

-- | The index terms of a promoted constructor at its telescope-instantiated field types.
type KFields :: Sig -> List Entry -> List Ty -> List Ty -> List Arg -> Type
data KFields sig g fs fts env where
    KFieldsNil :: KFields sig g [] [] env
    KFieldsCons ::
        HasKind sig (relCtx g) (substParamsD Zero env ft) KType ->
        HasKind sig g t (KVal (substParamsD Zero env ft)) ->
        KFields sig g fs fts (ArgTy t : env) ->
        KFields sig g (t : fs) (ft : fts) env

-- | First-order kind coercions: @KCoHas sig g kco k1 k2@ shows @k1 ~ k2@.
type KCoHas :: Sig -> List Entry -> KCo -> Kind -> Kind -> Type
data KCoHas sig g kco k1 k2 where
    KCRefl :: WfKind sig g k -> KCoHas sig g (KCoRefl k) k k
    KCSym :: KCoHas sig g kc k1 k2 -> KCoHas sig g (KCoSym kc) k2 k1
    KCTrans :: KCoHas sig g kc1 k1 k2 -> KCoHas sig g kc2 k2 k3 -> KCoHas sig g (KCoTrans kc1 kc2) k1 k3
    KCTy ::
        WfKind sig g (KTy (KClassVal h1) a1) ->
        WfKind sig g (KTy (KClassVal h2) a2) ->
        CoHas sig g co a1 a2 ->
        KCoHas sig g (KCoTy co) (KTy (KClassVal h1) a1) (KTy (KClassVal h2) a2)
    KCTySort ::
        WfKind sig g (KTy KClassSort h1) ->
        WfKind sig g (KTy KClassSort h2) ->
        CoHas sig g co h1 h2 ->
        KCoHas sig g (KCoTy co) (KTy KClassSort h1) (KTy KClassSort h2)
    KCFun ::
        SameKindTag k1a k2a ->
        CoHas sig g cm m1 m2 ->
        HasKind sig g m1 (KVal TMatchability) ->
        HasKind sig g m2 (KVal TMatchability) ->
        KCoHas sig g kc1 k1a k2a ->
        WfKind sig g k1a ->
        WfKind sig g k2a ->
        WfKind sig (EType k1a : g) k1b ->
        WfKind sig (EType k1a : g) k2b ->
        TypeRetKind k1b ->
        TypeRetKind k2b ->
        KCoHas sig (EType k1a : g) kc2 k1b k2b ->
        KCoHas
            sig
            g
            (KCoFunK cm kc1 kc2)
            (KFun m1 k1a k1b)
            (KFun m2 k2a (adjustFunBody k1a kc1 k2b))
    KCCoFun ::
        HasKind sig g t1 k1 ->
        HasKind sig g s1 k1' ->
        HasKind sig g t2 k2 ->
        HasKind sig g s2 k2' ->
        WfKind sig (ECoer t1 s1 : g) kb1 ->
        WfKind sig (ECoer t1 s1 : g) kb2 ->
        TypeRetKind kb1 ->
        TypeRetKind kb2 ->
        CoHas sig g e1 t1 t2 ->
        CoHas sig g e2 s1 s2 ->
        KCoHas sig (ECoer t1 s1 : g) kc kb1 kb2 ->
        DevoidKCo (True : []) kc ->
        KCoHas
            sig
            g
            (KCoCoFun e1 e2 kc)
            (KCoFun t1 s1 kb1)
            (KCoFun t2 s2 (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))))
    KCAllDom ::
        RCoHas sig g rco (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2) ->
        KCoHas sig g (KCoAllDom rco) k1 k2
    KCKind ::
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        WfKind sig g k1 ->
        WfKind sig g k2 ->
        CoHas sig g co t1 t2 ->
        KCoHas sig g (KCoKind co) k1 k2

{- Note [Existential congruence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'CExists' and 'RCExists' follow the Core rule for lifting equality under
an erased existential. The premise relates two universal types at the
role of the conclusion. Each universal type binds its own witness.
The conclusion reuses those binders and payloads and gives both packages
the same existential flag. Both endpoints require kinding derivations
because reflexive coercions admit any type.
-}

{- | Coercions: @CoHas sig g co t1 t2@ says that @co@ shows @t1 ~ t2@. The
rule for reflexivity does not check the kind of its type; the typing rules
that use a coercion do. 'CoStep' and 'CoNth' come from the reduction (Note
[Reduction with expressions in types] in "DHCore.Dep.Step").
-}
type CoHas :: Sig -> List Entry -> Co -> Ty -> Ty -> Type
data CoHas sig g co t1 t2 where
    CRefl :: HasKind sig g t k -> CoHas sig g (CoRefl t) t t
    CSym :: CoHas sig g co t1 t2 -> CoHas sig g (CoSym co) t2 t1
    CTrans :: CoHas sig g c1 t1 t2 -> CoHas sig g c2 t2 t3 -> CoHas sig g (CoTrans c1 c2) t1 t3
    CVar :: LookupEntry g x (ECoer t1 t2) -> CoHas sig g (CoVar x) t1 t2
    CFamily ::
        Lookup sig f (MkFamilyDecl ks mode rules) ->
        Lookup (executableRules mode rules) i (MkFamilyRule binds ps rhs) ->
        KArgs sig g ts binds [] ->
        SelectedAt (executableRules mode rules) i (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) rhs (eraseTys (revTys ts)) ->
        CoHas sig g (CoFamily f i ts (substParamsList (revTys ts) (patternArgs Zero ps))) (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs)
    CFamilyCong ::
        Lookup sig f (MkFamilyDecl ks mode rules) ->
        CoArgs sig g cs as bs ->
        KArgs sig g as ks [] ->
        KArgs sig g bs ks [] ->
        CoHas sig g (CoFamilyCong f cs) (TFam f as) (TFam f bs)
    CFamilyIdx ::
        Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
        Lookup (executableRules mode rules) i (MkFamilyRule binds ps rhs) ->
        KArgs sig g ts binds [] ->
        SelectedAt (executableRules mode rules) i (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) rhs (eraseTys (revTys ts)) ->
        CoHas sig g (CoFamily f i ts (substParamsList (revTys ts) (patternArgs Zero ps))) (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs)
    CFamilyIdxCong ::
        Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
        CoArgs sig g cs as bs ->
        KArgs sig g as ks [] ->
        KArgs sig g bs ks [] ->
        HasKind sig g (substParams (revTys as) res) KType ->
        HasKind sig g (substParams (revTys bs) res) KType ->
        CoHas sig g (CoFamilyCong f cs) (TFam f as) (TFam f bs)
    CCon ::
        CoArgs sig g kos ts1 ts2 ->
        HasKind sig g (tConApp d ts1) k1 ->
        HasKind sig g (tConApp d ts2) k2 ->
        CoHas sig g (CoCon d kos) (tConApp d ts1) (tConApp d ts2)
    CApp ::
        CoHas sig g c1 f1 f2 ->
        CoHas sig g c2 a1 a2 ->
        HasKind sig g (TApp f1 a1) k1 ->
        HasKind sig g (TApp f2 a2) k2 ->
        CoHas sig g (CoApp c1 c2) (TApp f1 a1) (TApp f2 a2)
    CAppE ::
        CoHas sig g cf f1 f2 ->
        CoHas sig g ca a1 a2 ->
        HasTypeM Irrel sig (relCtx g) (EApp (unreflect f1) (unreflect a1)) r1 ->
        HasTypeM Irrel sig (relCtx g) (EApp (unreflect f2) (unreflect a2)) r2 ->
        CoHas
            sig
            g
            (CoAppE cf ca)
            (TTm (EApp (unreflect f1) (unreflect a1)))
            (TTm (EApp (unreflect f2) (unreflect a2)))
    CCApp ::
        CoHas sig g c0 f1 f2 ->
        HasKind sig g (TCApp f1 c1) k1 ->
        HasKind sig g (TCApp f2 c2) k2 ->
        CoHas sig g (CoCApp c0 c1 c2) (TCApp f1 c1) (TCApp f2 c2)
    CAppL :: MatchHeads sig g f1 f2 -> CoHas sig g co (TApp f1 a1) (TApp f2 a2) -> CoHas sig g (CoAppL co) f1 f2
    CAppR :: MatchHeads sig g f1 f2 -> CoHas sig g co (TApp f1 a1) (TApp f2 a2) -> CoHas sig g (CoAppR co) a1 a2
    CPro ::
        CoArgs sig g kos fs1 fs2 ->
        HasKind sig g (TPro d i ts fs1) k1 ->
        HasKind sig g (TPro d i ts fs2) k2 ->
        CoHas sig g (CoPro d i ts kos) (TPro d i ts fs1) (TPro d i ts fs2)
    CStep :: Step sig (relCtx g) e e' -> HasTypeM Irrel sig (relCtx g) e' a -> HasTypeM Irrel sig (relCtx g) e a -> CoHas sig g (CoStep e e') (TTm e) (reflect e')
    CNthCon ::
        CoHas sig g co u1 u2 ->
        tConSpine u1 :~: IsConSpine d1 ts1 ->
        tConSpine u2 :~: IsConSpine d2 ts2 ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        CoHas sig g (CoNth k co) t1 t2
    CNthPro ::
        CoHas sig g co (TPro d1 i1 ts1 fs1) (TPro d2 i2 ts2 fs2) ->
        Lookup fs1 k f1 ->
        Lookup fs2 k f2 ->
        CoHas sig g (CoNth k co) f1 f2
    CCaseR ::
        CoHas sig g i i1 i2 ->
        CoHas sig g r r1 r2 ->
        CoHas sig g s s1 s2 ->
        CoArgs sig g ks as bs ->
        HasTypeM Irrel sig (relCtx g) (retainedCaseTerm q i1 k1 r1 s1 as) r1 ->
        HasTypeM Irrel sig (relCtx g) (retainedCaseTerm q i2 k2 r2 s2 bs) r2 ->
        CoHas
            sig
            g
            (CoCaseR q i k1 k2 r s ks)
            (TTm (retainedCaseTerm q i1 k1 r1 s1 as))
            (TTm (retainedCaseTerm q i2 k2 r2 s2 bs))
    CCase ::
        CoHas sig g r r1 r2 ->
        CoHas sig g s s1 s2 ->
        CoArgs sig g ks as bs ->
        HasTypeM Irrel sig (relCtx g) (caseTerm q r1 s1 as) r1 ->
        HasTypeM Irrel sig (relCtx g) (caseTerm q r2 s2 bs) r2 ->
        CoHas sig g (CoCase q r s ks) (TTm (caseTerm q r1 s1 as)) (TTm (caseTerm q r2 s2 bs))
    CCall ::
        CoArgs sig g kos ts1 ts2 ->
        HasTypeM Irrel sig (relCtx g) (applyArgs f (unreflects ts1)) a1 ->
        HasTypeM Irrel sig (relCtx g) (applyArgs f (unreflects ts2)) a2 ->
        CoHas sig g (CoCall f kos) (reflect (applyArgs f (unreflects ts1))) (reflect (applyArgs f (unreflects ts2)))
    CMultMul ::
        CoHas sig g c1 p1 p2 ->
        CoHas sig g c2 q1 q2 ->
        HasKind sig g p1 (KVal TMultiplicity) ->
        HasKind sig g p2 (KVal TMultiplicity) ->
        HasKind sig g q1 (KVal TMultiplicity) ->
        HasKind sig g q2 (KVal TMultiplicity) ->
        CoHas sig g (CoMultMul c1 c2) (TMultMul p1 q1) (TMultMul p2 q2)
    CSelMult ::
        FunView t1 tm1 mp1 a1 b1 ->
        FunView t2 tm2 mp2 a2 b2 ->
        CoHas sig g co t1 t2 ->
        CoHas sig g (CoSelMult co) mp1 mp2
    CSelMultR ::
        FunView t1 tm1 mp1 a1 b1 ->
        FunView t2 tm2 mp2 a2 b2 ->
        RCoHas sig g rco t1 t2 ->
        CoHas sig g (CoSelMultR rco) mp1 mp2
    CArr ::
        HasKind sig g mf (KVal TMatchability) ->
        CoHas sig g cpi mp1 mp2 ->
        HasKind sig g mp1 (KVal TMultiplicity) ->
        HasKind sig g mp2 (KVal TMultiplicity) ->
        CoHas sig g c1 a1 a2 ->
        RuntimeType sig g (TTypeHead s1 r1) a1 ->
        RuntimeType sig g (TTypeHead s1' r1') a2 ->
        CoHas sig g c2 b1 b2 ->
        RuntimeType sig g (TTypeHead s2 r2) b1 ->
        RuntimeType sig g (TTypeHead s2' r2') b2 ->
        CoHas
            sig
            g
            (CoArr tm mf cpi c1 c2)
            (TArr tm mf mp1 (TTypeHead s1 r1) (TTypeHead s2 r2) a1 b1)
            (TArr tm mf mp2 (TTypeHead s1' r1') (TTypeHead s2' r2') a2 b2)
    CAll ::
        HasKind sig g mf (KVal TMatchability) ->
        WfKind sig g k ->
        HasKind sig (EType k : g) b1 KType ->
        HasKind sig (EType k : g) b2 KType ->
        CoHas sig (EType k : g) c b1 b2 ->
        CoHas sig g (CoAll tm mf k c) (TAll tm mf k b1) (TAll tm mf k b2)
    CAllD ::
        SameKindTag k1 k2 ->
        CoHas sig g cm mf1 mf2 ->
        HasKind sig g mf1 (KVal TMatchability) ->
        HasKind sig g mf2 (KVal TMatchability) ->
        KCoHas sig g kco k1 k2 ->
        WfKind sig g k1 ->
        WfKind sig g k2 ->
        HasKind sig (EType k1 : g) b1 KType ->
        HasKind sig (EType k1 : g) b2 KType ->
        CoHas sig (EType k1 : g) cb b1 b2 ->
        CoHas
            sig
            g
            (CoAllD tm cm kco cb)
            (TAll tm mf1 k1 b1)
            (TAll tm mf2 k2 (adjustAllBody k1 kco b2))
    CExists ::
        CoHas sig g c (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ->
        HasKind sig g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) KType ->
        HasKind sig g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) KType ->
        CoHas sig g (CoExists flag c) (TExists flag k1 b1) (TExists flag k2 b2)
    CPi ::
        SameRetVis vl vr ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a KType ->
        HasKind sig (ERet a : g) b1 KType ->
        HasKind sig (ERet a : g) b2 KType ->
        CoHas sig (ERet a : g) c b1 b2 ->
        CoHas sig g (CoPi tm vl vr mp a c) (mkRetFun tm vl mp a b1) (mkRetFun tm vr mp a b2)
    CPiD ::
        SameRetVis vl vr ->
        CoHas sig g cpi mp1 mp2 ->
        HasKind sig g mp1 (KVal TMultiplicity) ->
        HasKind sig g mp2 (KVal TMultiplicity) ->
        CoHas sig g c1 a1 a2 ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        HasKind sig (ERet a1 : g) b1 KType ->
        HasKind sig (ERet a1 : g) b2 KType ->
        CoHas sig (ERet a1 : g) c2 b1 b2 ->
        CoHas
            sig
            g
            (CoPiD tm vl vr cpi c1 c2)
            (mkRetFun tm vl mp1 a1 b1)
            (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))))
    CCoArr ::
        HasKind sig g t1 k1 ->
        HasKind sig g s1 k1' ->
        HasKind sig g t2 k2 ->
        HasKind sig g s2 k2' ->
        HasKind sig (ECoer t1 s1 : g) b1 KType ->
        HasKind sig (ECoer t1 s1 : g) b2 KType ->
        CoHas sig g e1 t1 t2 ->
        CoHas sig g e2 s1 s2 ->
        CoHas sig (ECoer t1 s1 : g) b b1 b2 ->
        DevoidCo (True : []) b ->
        CoHas
            sig
            g
            (CoCoArr e1 e2 b)
            (TCoArr k1 k1' t1 s1 b1)
            (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))))
    CPiDom ::
        CoHas sig g co (TPi tm1 vl mp1 a1 b1) (TPi tm2 vr mp2 a2 b2) ->
        CoHas sig g (CoPiDom co) a1 a2
    CDom ::
        FunView t1 tm1 mp1 a1 b1 ->
        FunView t2 tm2 mp2 a2 b2 ->
        CoHas sig g co t1 t2 ->
        CoHas sig g (CoDom co) a1 a2
    CCod ::
        CoHas sig g co (TArr tm1 mf1 mp1 h1 h2 a1 b1) (TArr tm2 mf2 mp2 h1' h2' a2 b2) ->
        CoHas sig g (CoCod co) b1 b2
    CInst ::
        CoHas sig g co (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2) ->
        CoHas sig g arg t1 t2 ->
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        CoHas sig g (CoInst co arg) (instTy b1 t1) (instTy b2 t2)
    CInstR ::
        CoHas sig g co (TPi tm1 vl mp1 a1 b1) (TPi tm2 vr mp2 a2 b2) ->
        CoHas sig g arg t1 t2 ->
        HasKind sig g t1 (KVal a1) ->
        HasKind sig g t2 (KVal a2) ->
        CoHas sig g (CoInstR co arg) (instTy b1 t1) (instTy b2 t2)
    CCoInst ::
        CoHas sig g co (TCoArr k1 k1' l1 r1 b1) (TCoArr k2 k2' l2 r2 b2) ->
        CoHas sig g c1 l1 r1 ->
        CoHas sig g c2 l2 r2 ->
        CoHas sig g (CoCoInst co c1 c2) (instCo b1 c1) (instCo b2 c2)
    CGReflFun ::
        HasKind sig g (TCast h kco) k ->
        CoHas sig g (CoGReflFun h kco) h (TCast h kco)
    CGRefl ::
        HasKind sig g t (KTy (KClassVal h1) a1) ->
        CoHas sig g co a1 a2 ->
        HasKind sig g (TTm (ECast (unreflect t) co)) (KTy (KClassVal h2) a2) ->
        CoHas sig g (CoGRefl t co) t (TTm (ECast (unreflect t) co))
    CFieldR ::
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
        CoHas sig g (CoFieldR j k xs kos es rco) t1 t2
    CCoArrL ::
        RCoHas sig g rco (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
        CoHas sig g (CoCoArrL rco) t1 u1
    CCoArrR ::
        RCoHas sig g rco (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
        CoHas sig g (CoCoArrR rco) t2 u2
    CKindDom ::
        KCoHas sig g kco (KTy (KClassVal h1) a1) (KTy (KClassVal h2) a2) ->
        CoHas sig g (CoKindDom kco) a1 a2
    CKindDomSort ::
        KCoHas sig g kco (KTy KClassSort h1) (KTy KClassSort h2) ->
        CoHas sig g (CoKindDom kco) h1 h2
    CLam ::
        HasKind sig g mp (KVal TMultiplicity) ->
        CoHas sig g ca a1 a2 ->
        IsConcreteRep r1 ->
        IsConcreteRep r2 ->
        HasKind sig g a1 (KTy KClassSort (TTypeHead s1 r1)) ->
        HasKind sig g a2 (KTy KClassSort (TTypeHead s2 r2)) ->
        CoHas sig (ETerm a1 : g) cb u1 u2 ->
        HasTypeM Irrel sig (ETerm a1 : relCtx g) (unreflect u1) b1 ->
        FreshTy Zero b1 ->
        RuntimeType sig g (TTypeHead sr rr) (lowerTy b1) ->
        HasTypeM Irrel sig (ETerm a1 : relCtx g) (unreflect u2) b2 ->
        FreshTy Zero b2 ->
        RuntimeType sig g (TTypeHead sr rr) (lowerTy b2) ->
        CoHas
            sig
            g
            (CoLam tm mp ca cb)
            (TTm (ELam tm mp a1 (unreflect u1)))
            (TTm (ELam tm mp a2 (adjustLamBody ca (unreflect u2))))
    CLamR ::
        SameRetVis vl vr ->
        HasKind sig g mp (KVal TMultiplicity) ->
        CoHas sig g ca a1 a2 ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        CoHas sig (ERet a1 : g) cb u1 u2 ->
        HasKind sig (ERet a1 : relCtx g) r1 KType ->
        HasTypeM Irrel sig (ERet a1 : relCtx g) (unreflect u1) r1 ->
        HasKind sig (ERet a1 : relCtx g) r2 KType ->
        HasTypeM Irrel sig (ERet a1 : relCtx g) (unreflect u2) r2 ->
        CoHas
            sig
            g
            (CoLamR tm vl vr mp ca cb)
            (TTm (ELamR tm vl mp a1 (unreflect u1)))
            (TTm (ELamR tm vr mp a2 (adjustLamBody ca (unreflect u2))))
    CTLam ::
        SameKindTag k1 k2 ->
        KCoHas sig g kco k1 k2 ->
        WfKind sig g k1 ->
        WfKind sig g k2 ->
        CoHas sig (EType k1 : g) cb u1 u2 ->
        HasKind sig (EType k1 : relCtx g) r1 KType ->
        HasTypeM Irrel sig (EType k1 : relCtx g) (unreflect u1) r1 ->
        HasKind sig (EType k1 : relCtx g) r2 KType ->
        HasTypeM Irrel sig (EType k1 : relCtx g) (unreflect u2) r2 ->
        CoHas
            sig
            g
            (CoTLam tm kco cb)
            (TTm (ETLam tm k1 (unreflect u1)))
            (TTm (ETLam tm k2 (adjustTLamBody k1 kco (unreflect u2))))
    CCoLam ::
        HasKind sig g t1 k1 ->
        HasKind sig g s1 k1' ->
        HasKind sig g t2 k2 ->
        HasKind sig g s2 k2' ->
        CoHas sig g e1 t1 t2 ->
        CoHas sig g e2 s1 s2 ->
        CoHas sig (ECoer t1 s1 : g) cb u1 u2 ->
        DevoidCo (True : []) cb ->
        HasKind sig (ECoer t1 s1 : relCtx g) r1 KType ->
        HasTypeM Irrel sig (ECoer t1 s1 : relCtx g) (unreflect u1) r1 ->
        HasKind sig (ECoer t1 s1 : relCtx g) r2 KType ->
        HasTypeM Irrel sig (ECoer t1 s1 : relCtx g) (unreflect u2) r2 ->
        CoHas
            sig
            g
            (CoCoLam e1 e2 cb)
            (TTm (ECoLam t1 s1 (unreflect u1)))
            (TTm (ECoLam t2 s2 (adjustCoLamBody e1 e2 (unreflect u2))))
    CFix ::
        CoHas sig g ca a1 a2 ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        CoHas sig (ETerm a1 : g) cb u1 u2 ->
        HasTypeM Irrel sig (ETerm a1 : relCtx g) (unreflect u1) (shiftTy Zero a1) ->
        HasTypeM Irrel sig (ETerm a1 : relCtx g) (unreflect u2) (shiftTy Zero a1) ->
        CoHas
            sig
            g
            (CoFix ca cb)
            (TTm (EFix a1 (unreflect u1)))
            (TTm (EFix a2 (adjustFixBody ca (unreflect u2))))
    CLet ::
        HasKind sig g mp (KVal TMultiplicity) ->
        CoHas sig g ca a1 a2 ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        CoHas sig g ce v1 v2 ->
        HasTypeM Irrel sig (relCtx g) (unreflect v1) a1 ->
        HasTypeM Irrel sig (relCtx g) (unreflect v2) a2 ->
        CoHas sig (ETerm a1 : g) cb u1 u2 ->
        HasTypeM Irrel sig (ETerm a1 : relCtx g) (unreflect u1) r1 ->
        FreshTy Zero r1 ->
        LetIndexOk mp (unreflect u1) ->
        HasTypeM Irrel sig (ETerm a1 : relCtx g) (unreflect u2) r2 ->
        FreshTy Zero r2 ->
        LetIndexOk mp (unreflect u2) ->
        CoHas
            sig
            g
            (CoLet mp ca ce cb)
            (TTm (ELet mp a1 (unreflect v1) (unreflect u1)))
            (TTm (ELet mp a2 (unreflect v2) (adjustLamBody ca (unreflect u2))))
    CAbsurd ::
        CoHas sig g dr r1 r2 ->
        RuntimeType sig g (TTypeHead s1 rep1) r1 ->
        RuntimeType sig g (TTypeHead s2 rep2) r2 ->
        CoHas sig (relCtx g) c1 t1 u1 ->
        Apart t1 u1 ->
        CoHas sig (relCtx g) c2 t2 u2 ->
        Apart t2 u2 ->
        CoHas
            sig
            g
            (CoAbsurd dr c1 c2)
            (TTm (EAbsurd r1 c1))
            (TTm (EAbsurd r2 c2))
    CTypeHead ::
        CoHas sig g cr r1 r2 ->
        HasKind sig g r1 (KVal TRuntimeRep) ->
        HasKind sig g r2 (KVal TRuntimeRep) ->
        CoHas sig g (CoTypeHead s cr) (TTypeHead s r1) (TTypeHead s r2)
    CTypeHeadRep ::
        CoHas sig g co (TTypeHead s1 r1) (TTypeHead s2 r2) ->
        CoHas sig g (CoTypeHeadRep co) r1 r2
    CRepBoxed ::
        CoHas sig g cl l1 l2 ->
        HasKind sig g l1 (KVal TLevity) ->
        HasKind sig g l2 (KVal TLevity) ->
        CoHas sig g (CoRepBoxed cl) (TRepBoxed l1) (TRepBoxed l2)
    CRepBoxedLev ::
        CoHas sig g co (TRepBoxed l1) (TRepBoxed l2) ->
        CoHas sig g (CoRepBoxedLev co) l1 l2
    CRepTuple ::
        CoArgs sig g cs rs1 rs2 ->
        KRepTys sig g rs1 ->
        KRepTys sig g rs2 ->
        CoHas sig g (CoRepTuple cs) (TRepTuple rs1) (TRepTuple rs2)
    CRepTupleNth ::
        CoHas sig g co (TRepTuple rs1) (TRepTuple rs2) ->
        Lookup rs1 k r1 ->
        Lookup rs2 k r2 ->
        CoHas sig g (CoRepTupleNth k co) r1 r2
    CRepSum ::
        CoArgs sig g cs rs1 rs2 ->
        KRepTys sig g rs1 ->
        KRepTys sig g rs2 ->
        CoHas sig g (CoRepSum cs) (TRepSum rs1) (TRepSum rs2)
    CRepSumNth ::
        CoHas sig g co (TRepSum rs1) (TRepSum rs2) ->
        Lookup rs1 k r1 ->
        Lookup rs2 k r2 ->
        CoHas sig g (CoRepSumNth k co) r1 r2
    CStatePrim ::
        CoHas sig g cs s1 s2 ->
        HasKind sig g s1 KType ->
        HasKind sig g s2 KType ->
        CoHas sig g (CoStatePrim cs) (TStatePrim s1) (TStatePrim s2)
    CStatePrimDom ::
        CoHas sig g co (TStatePrim s1) (TStatePrim s2) ->
        CoHas sig g (CoStatePrimDom co) s1 s2
    CUTuple ::
        CoArgs sig g crs rs1 rs2 ->
        CoArgs sig g cts ts1 ts2 ->
        KUTupleTys sig g rs1 ts1 ->
        KUTupleTys sig g rs2 ts2 ->
        CoHas sig g (CoUTuple crs cts) (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2)
    CUTupleRepNth ::
        CoHas sig g co (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        Lookup rs1 k r1 ->
        Lookup rs2 k r2 ->
        CoHas sig g (CoUTupleRepNth k co) r1 r2
    CUTupleElemNth ::
        CoHas sig g co (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        CoHas sig g (CoUTupleElemNth k co) t1 t2
    CUSum ::
        CoArgs sig g crs rs1 rs2 ->
        CoArgs sig g cts ts1 ts2 ->
        KUTupleTys sig g rs1 ts1 ->
        KUTupleTys sig g rs2 ts2 ->
        CoHas sig g (CoUSum crs cts) (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2)
    CUSumRepNth ::
        CoHas sig g co (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        Lookup rs1 k r1 ->
        Lookup rs2 k r2 ->
        CoHas sig g (CoUSumRepNth k co) r1 r2
    CUSumElemNth ::
        CoHas sig g co (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        CoHas sig g (CoUSumElemNth k co) t1 t2
    CSizeUp ::
        CoHas sig g co i1 i2 ->
        HasKind sig g i1 (KVal TSize) ->
        HasKind sig g i2 (KVal TSize) ->
        CoHas sig g (CoSizeUp co) (TSizeUp i1) (TSizeUp i2)
    CSizeUpDom :: CoHas sig g co (TSizeUp i1) (TSizeUp i2) -> CoHas sig g (CoSizeUpDom co) i1 i2
    CSizeMax ::
        CoHas sig g c1 i1 i2 ->
        CoHas sig g c2 j1 j2 ->
        HasKind sig g i1 (KVal TSize) ->
        HasKind sig g i2 (KVal TSize) ->
        HasKind sig g j1 (KVal TSize) ->
        HasKind sig g j2 (KVal TSize) ->
        CoHas sig g (CoSizeMax c1 c2) (TSizeMax i1 j1) (TSizeMax i2 j2)
    CSizeFin ::
        CoHas sig g co i1 i2 ->
        HasKind sig g i1 (KVal TSize) ->
        HasKind sig g i2 (KVal TSize) ->
        CoHas sig g (CoSizeFin co) (TSizeFin i1) (TSizeFin i2)
    CSizeFinDom :: CoHas sig g co (TSizeFin i1) (TSizeFin i2) -> CoHas sig g (CoSizeFinDom co) i1 i2
    CSizeLt ::
        CoHas sig g c1 i1 i2 ->
        CoHas sig g c2 j1 j2 ->
        HasKind sig g i1 (KVal TSize) ->
        HasKind sig g i2 (KVal TSize) ->
        HasKind sig g j1 (sizeSortKind s) ->
        HasKind sig g j2 (sizeSortKind s) ->
        CoHas sig g (CoSizeLt s c1 c2) (TSizeLt s i1 j1) (TSizeLt s i2 j2)
    CSizeLe ::
        CoHas sig g c1 i1 i2 ->
        CoHas sig g c2 j1 j2 ->
        HasKind sig g i1 (sizeSortKind s) ->
        HasKind sig g i2 (sizeSortKind s) ->
        HasKind sig g j1 (sizeSortKind s) ->
        HasKind sig g j2 (sizeSortKind s) ->
        CoHas sig g (CoSizeLe s c1 c2) (TSizeLe s i1 j1) (TSizeLe s i2 j2)
    CSizeOrdLtL :: CoHas sig g co (TSizeLt s1 i1 j1) (TSizeLt s2 i2 j2) -> CoHas sig g (CoSizeOrdL co) i1 i2
    CSizeOrdLtR :: CoHas sig g co (TSizeLt s1 i1 j1) (TSizeLt s2 i2 j2) -> CoHas sig g (CoSizeOrdR co) j1 j2
    CSizeOrdLeL :: CoHas sig g co (TSizeLe s1 i1 j1) (TSizeLe s2 i2 j2) -> CoHas sig g (CoSizeOrdL co) i1 i2
    CSizeOrdLeR :: CoHas sig g co (TSizeLe s1 i1 j1) (TSizeLe s2 i2 j2) -> CoHas sig g (CoSizeOrdR co) j1 j2
    CSizeSub ::
        CoHas sig g c1 a1 a2 ->
        CoHas sig g c2 b1 b2 ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        HasKind sig g b1 KType ->
        HasKind sig g b2 KType ->
        CoHas sig g (CoSizeSub c1 c2) (TSizeSub a1 b1) (TSizeSub a2 b2)
    CSizeSubL :: CoHas sig g co (TSizeSub a1 b1) (TSizeSub a2 b2) -> CoHas sig g (CoSizeSubL co) a1 a2
    CSizeSubR :: CoHas sig g co (TSizeSub a1 b1) (TSizeSub a2 b2) -> CoHas sig g (CoSizeSubR co) b1 b2
    CDelayed ::
        CoHas sig g c1 i1 i2 ->
        CoHas sig g c2 f1 f2 ->
        HasKind sig g mf1 (KVal TMatchability) ->
        HasKind sig g mf2 (KVal TMatchability) ->
        HasKind sig g i1 (sizeSortKind s) ->
        HasKind sig g i2 (sizeSortKind s) ->
        HasKind sig g f1 (KFun mf1 (KVal TSize) KType) ->
        HasKind sig g f2 (KFun mf2 (KVal TSize) KType) ->
        CoHas sig g (CoDelayed s c1 c2) (TDelayed s mf1 i1 f1) (TDelayed s mf2 i2 f2)
    CDelayedSize :: RCoHas sig g rco (TDelayed s1 mf1 i1 f1) (TDelayed s2 mf2 i2 f2) -> CoHas sig g (CoDelayedSize rco) i1 i2
    CDelayedFn :: RCoHas sig g rco (TDelayed s1 mf1 i1 f1) (TDelayed s2 mf2 i2 f2) -> CoHas sig g (CoDelayedFn rco) f1 f2
    CSizeArr ::
        CoHas sig g c1 p1 p2 ->
        CoHas sig g c2 b1 b2 ->
        HasKind sig g p1 KZeroBitConstraint ->
        HasKind sig g p2 KZeroBitConstraint ->
        HasKind sig g b1 KType ->
        HasKind sig g b2 KType ->
        CoHas sig g (CoSizeArr c1 c2) (TSizeArr p1 b1) (TSizeArr p2 b2)
    CSizeArrDom :: RCoHas sig g rco (TSizeArr p1 b1) (TSizeArr p2 b2) -> CoHas sig g (CoSizeArrDom rco) p1 p2
    CSizeArrCod :: CoHas sig g co (TSizeArr p1 b1) (TSizeArr p2 b2) -> CoHas sig g (CoSizeArrCod co) b1 b2

{- | Witness that slot-type position @k@ of @slots@ has uninstantiated type
@f@ and role demand @r@ ('RNom' for dependent existential kinds and equation
sides; 'RRep' for field types).
-}
type SlotAt :: List Slot -> Nat -> Ty -> Role -> Type
data SlotAt slots k f r where
    SAExKHere :: SlotAt (SEx (KTy (KClassVal h) f) : slots) Zero f RNom
    SAExArrHere ::
        HigherKind k ->
        SlotAt
            (SEx k : slots)
            Zero
            (TAll ModeP (TTm (EMatch Unmatchable)) k unitBody)
            RNom
    SAExTThere :: SlotAt slots k f r -> SlotAt (SEx KType : slots) k f r
    SAExKThere :: SlotAt slots k f r -> SlotAt (SEx (KTy (KClassVal h) a) : slots) (Succ k) f r
    SAExArrThere :: HigherKind k -> SlotAt slots n f r -> SlotAt (SEx k : slots) (Succ n) f r
    SAEqL :: SlotAt (SEq k1 k2 (MkEqn l rt) : slots) Zero l RNom
    SAEqLRep :: SlotAt (SEqR (MkEqn l rt) : slots) Zero l RRep
    SAEqR :: SlotAt (SEq k1 k2 (MkEqn l rt) : slots) (Succ Zero) rt RNom
    SAEqRRep :: SlotAt (SEqR (MkEqn l rt) : slots) (Succ Zero) rt RRep
    SAEqThere :: SlotAt slots k f r -> SlotAt (SEq k1 k2 eqn : slots) (Succ (Succ k)) f r
    SAEqThereRep :: SlotAt slots k f r -> SlotAt (SEqR eqn : slots) (Succ (Succ k)) f r
    SAPrimThere :: SlotAt slots k f r -> SlotAt (SPrimField p : slots) (Succ k) f r
    SASizeOrdL :: SlotAt (SSizeOrd rel s l rt : slots) Zero l RNom
    SASizeOrdR :: SlotAt (SSizeOrd rel s l rt : slots) (Succ Zero) rt RNom
    SASizeOrdThere :: SlotAt slots k f r -> SlotAt (SSizeOrd rel s l rt : slots) (Succ (Succ k)) f r
    SAFieldHere :: SlotAt (SField mp f : slots) Zero f RRep
    SAFieldThere :: SlotAt slots k f r -> SlotAt (SField mp a : slots) (Succ k) f r

-- | 'CoHas' on each coercion of a list.
type CoArgs :: Sig -> List Entry -> List Co -> List Ty -> List Ty -> Type
data CoArgs sig g kos ts1 ts2 where
    CoArgsNil :: CoArgs sig g [] [] []
    CoArgsCons :: CoHas sig g co t1 t2 -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g (co : kos) (t1 : ts1) (t2 : ts2)

{- Note [Representational coercions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Representational coercions ('RCoHas') form a second judgment, separate from
nominal coercions ('CoHas'). No nominal consumer ('CoNth' on promoted
constructors, 'Apart', 'TyCaseR') accepts a representational coercion.

Each declaration in the signature has a list of parameter roles ('Role':
phantom, representational, or nominal). 'RolesSig' checks that a role table
is sound for the whole signature: every equation slot demands 'RNom', every
field slot and every newtype representation type demands 'RRep', and type
constructor arguments compose the outer demand with their declared roles
('composeRole'). Under 'RCoHas', 'RCCon' requires nominal coercions at
'RNom' parameters, representational coercions at 'RRep' parameters, and any
two types at 'RPhant' parameters.
-}

-- | @RoleGe r req@: a parameter of role @r@ satisfies a demand @req@.
type RoleGe :: Role -> Role -> Type
data RoleGe r req where
    RGPhant :: RoleGe r RPhant
    RGRep :: RoleGe RRep RRep
    RGNom :: RoleGe RNom req

-- | @RoleKind rt rs k@: every type inside @k@ respects nominal role demand in @rs@.
type RoleKind :: RoleTable -> List Role -> Kind -> Type
data RoleKind rt rs k where
    RKTySort :: RoleTy rt rs h RNom -> RoleKind rt rs (KTy KClassSort h)
    RKTyVal :: RoleTy rt rs h RNom -> RoleTy rt rs a RNom -> RoleKind rt rs (KTy (KClassVal h) a)
    RKFun :: RoleTy rt rs m RNom -> RoleKind rt rs k1 -> RoleKind rt (RNom : rs) k2 -> RoleKind rt rs (KFun m k1 k2)
    RKCoFun :: RoleTy rt rs t1 RNom -> RoleTy rt rs t2 RNom -> RoleKind rt (RNom : rs) k -> RoleKind rt rs (KCoFun t1 t2 k)

-- | @RoleTy rt rs t req@: @t@ respects role demand @req@ in parameter roles @rs@.
type RoleTy :: RoleTable -> List Role -> Ty -> Role -> Type
data RoleTy rt rs t req where
    RTPhant :: RoleTy rt rs t RPhant
    RTVar :: Lookup rs x r -> RoleGe r req -> RoleTy rt rs (TVar x) req
    RTSort :: RoleTy rt rs TSort req
    RTTypeHead :: RoleTy rt rs r RNom -> RoleTy rt rs (TTypeHead s r) req
    RTLevity :: RoleTy rt rs TLevity req
    RTLevVal :: RoleTy rt rs (TLevVal lv) req
    RTRuntimeRep :: RoleTy rt rs TRuntimeRep req
    RTRepBoxed :: RoleTy rt rs l RNom -> RoleTy rt rs (TRepBoxed l) req
    RTRepScalar :: RoleTy rt rs (TRepScalar sr) req
    RTRepTuple :: RoleTys rt rs rs' RNom -> RoleTy rt rs (TRepTuple rs') req
    RTRepSum :: RoleTys rt rs rs' RNom -> RoleTy rt rs (TRepSum rs') req
    RTStatePrim :: RoleTy rt rs s RNom -> RoleTy rt rs (TStatePrim s) req
    RTUTuple :: RoleTys rt rs reps RNom -> RoleTys rt rs ts req -> RoleTy rt rs (TUnboxedTuple reps ts) req
    RTUSum :: RoleTys rt rs reps RNom -> RoleTys rt rs ts req -> RoleTy rt rs (TUnboxedSum reps ts) req
    RTMatchability :: RoleTy rt rs TMatchability req
    RTMultiplicity :: RoleTy rt rs TMultiplicity req
    RTMultOne :: RoleTy rt rs TMultOne req
    RTMultMany :: RoleTy rt rs TMultMany req
    RTMultMul :: RoleTy rt rs p RNom -> RoleTy rt rs q RNom -> RoleTy rt rs (TMultMul p q) req
    RTSize :: RoleTy rt rs TSize req
    RTExtSize :: RoleTy rt rs TExtSize req
    RTSize0 :: RoleTy rt rs TSize0 req
    RTSizeUp :: RoleTy rt rs i RNom -> RoleTy rt rs (TSizeUp i) req
    RTSizeMax :: RoleTy rt rs i RNom -> RoleTy rt rs j RNom -> RoleTy rt rs (TSizeMax i j) req
    RTSizeFin :: RoleTy rt rs i RNom -> RoleTy rt rs (TSizeFin i) req
    RTSizeInfty :: RoleTy rt rs TSizeInfty req
    RTSizeLt :: RoleTy rt rs i RNom -> RoleTy rt rs j RNom -> RoleTy rt rs (TSizeLt s i j) req
    RTSizeLe :: RoleTy rt rs i RNom -> RoleTy rt rs j RNom -> RoleTy rt rs (TSizeLe s i j) req
    RTSizeSub :: RoleTy rt rs a RNom -> RoleTy rt rs b RNom -> RoleTy rt rs (TSizeSub a b) req
    RTDelayed :: RoleTy rt rs mf RNom -> RoleTy rt rs i RNom -> RoleTy rt rs f RNom -> RoleTy rt rs (TDelayed s mf i f) req
    RTSizeArr :: RoleTy rt rs p RNom -> RoleTy rt rs b req -> RoleTy rt rs (TSizeArr p b) req
    RTArr ::
        RoleTy rt rs mf RNom ->
        RoleTy rt rs mp RNom ->
        RoleTy rt rs h1 RNom ->
        RoleTy rt rs h2 RNom ->
        RoleTy rt rs a req ->
        RoleTy rt rs b req ->
        RoleTy rt rs (TArr tm mf mp h1 h2 a b) req
    RTAll :: RoleTy rt rs mf RNom -> RoleKind rt rs k -> RoleTy rt (RNom : rs) b req -> RoleTy rt rs (TAll tm mf k b) req
    RTExists :: RoleKind rt rs k -> RoleTy rt (RNom : rs) b req -> RoleTy rt rs (TExists flag k b) req
    RTPi :: RoleTy rt rs mp RNom -> RoleTy rt rs a RNom -> RoleTy rt (RNom : rs) b req -> RoleTy rt rs (TPi tm vis mp a b) req
    RTCoArr ::
        RoleKind rt rs k1 ->
        RoleKind rt rs k2 ->
        RoleTy rt rs t1 RNom ->
        RoleTy rt rs t2 RNom ->
        RoleTy rt (RNom : rs) b req ->
        RoleTy rt rs (TCoArr k1 k2 t1 t2 b) req
    RTCoArrR ::
        RoleTy rt rs t1 req ->
        RoleTy rt rs t2 req ->
        RoleTy rt (RNom : rs) b req ->
        RoleTy rt rs (TCoArrR t1 t2 b) req
    RTSolo :: RoleTy rt rs a req -> RoleTy rt rs (TSolo a) req
    RTPrim :: RoleTy rt rs (TPrim p) req
    RTCon :: RoleTy rt rs (TCon d) req
    RTApp ::
        RoleTy rt rs f req ->
        RoleTy rt rs a (composeRole req RNom) ->
        RoleTy rt rs (TApp f a) req
    RTDApp ::
        Lookup rt d drs ->
        RoleArgs rt rs us drs req ->
        RoleTy rt rs (tConApp d us) req
    RTCApp :: RoleTy rt rs f req -> RoleTy rt rs (TCApp f co) req
    RTCast :: RoleTy rt rs t req -> RoleTy rt rs (TCast t rco) req
    RTFamily :: RoleTys rt rs args RNom -> RoleTy rt rs (TFam f args) req
    RTPro :: RoleTys rt rs ts RNom -> RoleTys rt rs fs RNom -> RoleTy rt rs (TPro d i ts fs) req
    RTHidden :: RoleExpr rt rs p -> RoleTy rt rs (THidden p) req
    RTTm :: RoleExpr rt rs e -> RoleTy rt rs (TTm e) req

{- Note [Expression annotation and cast roles in RoleExpr]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An expression embedded inside a type ('TTm' or 'THidden') affects both the
erased term and its kind ('KTy a' for @e :: a@, or @k@ for @p :: TExists f k b@).
If 'RoleExpr' checked only variables surviving erasure, a datatype whose
equality slot mentions an expression with a type annotation or representational
cast (for example @ELam ModeP TMultMany a MkUnit@ or
@ECastR MkPhant (RCoCon Phant [RAPhant Unit a])@) could receive role 'RPhant'
or 'RRep' for @a@, allowing 'CFieldR' to derive a closed nominal coercion
between endpoints of non-joinable kinds.

'RoleExpr' therefore checks at 'RNom' both every variable surviving erasure
and every type, kind, representational coercion ('RoleRCo'), directed
sub-multiplicity coercion ('RoleSubMultCo'), size-subtyping witness
('RoleSizeSubEv'), and continuity target ('closeCoInftyTy') annotation that
can influence the expression's type, matching GHC's nominal role inference
on type-level expressions. Nominal casts ('ECast', 'TCast', 'RCoSub') do
not need a separate @RoleCo@ or @RoleKCo@ judgment because nominal
completeness ('DHCore.Dep.Complete.completeN' and 'completeKCo') already
equates their source and target up to nominal joinability.
-}

-- | @RoleSubMultCo rt rs sc@: annotations in a directed sub-multiplicity witness have role 'RNom'.
type RoleSubMultCo :: RoleTable -> List Role -> SubMultCo -> Type
data RoleSubMultCo rt rs sc where
    RSMRefl :: RoleSubMultCo rt rs (SMCoRefl t)
    RSMOne ::
        RoleTy rt rs mf RNom ->
        RoleTy rt rs w RNom ->
        RoleTy rt rs ha RNom ->
        RoleTy rt rs hb RNom ->
        RoleTy rt rs a RNom ->
        RoleTy rt rs b RNom ->
        RoleSubMultCo rt rs (SMCoOne tm mf w ha hb a b)
    RSMArr ::
        RoleTy rt rs mf RNom ->
        RoleTy rt rs mp RNom ->
        RoleTy rt rs ha RNom ->
        RoleTy rt rs hb RNom ->
        RoleSubMultCo rt rs sc1 ->
        RoleSubMultCo rt rs sc2 ->
        RoleSubMultCo rt rs (SMCoArr tm mf mp ha hb sc1 sc2)
    RSMAll ::
        RoleTy rt rs mf RNom ->
        RoleKind rt rs k ->
        RoleSubMultCo rt (RNom : rs) sc ->
        RoleSubMultCo rt rs (SMCoAll tm mf k sc)
    RSMPi ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs a RNom ->
        RoleSubMultCo rt (RNom : rs) sc ->
        RoleSubMultCo rt rs (SMCoPi tm vis mp a sc)
    RSMTrans ::
        RoleSubMultCo rt rs c1 ->
        RoleSubMultCo rt rs c2 ->
        RoleSubMultCo rt rs (SMCoTrans c1 c2)

-- | @RoleSizeSubEv rt rs sc@: annotations in a size-subtyping witness have role 'RNom'.
type RoleSizeSubEv :: RoleTable -> List Role -> SizeSubEv -> Type
data RoleSizeSubEv rt rs sc where
    RSSubVar :: Lookup rs x r -> RoleGe r RNom -> RoleSizeSubEv rt rs (SSubVar x)
    RSSubCast :: RoleSizeSubEv rt rs sc -> RoleSizeSubEv rt rs (SubCast sc co)
    RSSubRefl :: RoleTy rt rs a RNom -> RoleSizeSubEv rt rs (SubRefl a)
    RSSubTrans :: RoleSizeSubEv rt rs s1 -> RoleSizeSubEv rt rs s2 -> RoleSizeSubEv rt rs (SubTrans s1 s2)
    RSSubFun ::
        RoleTy rt rs mf RNom ->
        RoleTy rt rs mp RNom ->
        RoleSizeSubEv rt rs s1 ->
        RoleSizeSubEv rt rs s2 ->
        RoleSizeSubEv rt rs (SubFun tm mf mp s1 s2)
    RSSubDelay ::
        RoleTy rt rs i RNom ->
        RoleTy rt rs k RNom ->
        RoleTy rt rs f RNom ->
        RoleTy rt rs h RNom ->
        RoleSizeSubEv rt (RNom : RNom : rs) pw ->
        RoleSizeSubEv rt rs (SubDelay s i k f h le pw)
    RSSubCov ::
        RoleTys rt rs pre RNom ->
        RoleTys rt rs post RNom ->
        RoleTy rt rs i RNom ->
        RoleTy rt rs j RNom ->
        RoleSizeSubEv rt rs (SubCov s d pre post i j ev)
    RSSubContra ::
        RoleTys rt rs pre RNom ->
        RoleTys rt rs post RNom ->
        RoleTy rt rs i RNom ->
        RoleTy rt rs j RNom ->
        RoleSizeSubEv rt rs (SubContra s d pre post i j ev)

-- | @RoleCloseCoTarget rt rs tgt@: type annotations in a coinductive continuity target have role 'RNom'.
type RoleCloseCoTarget :: RoleTable -> List Role -> CloseCoTarget -> Type
data RoleCloseCoTarget rt rs tgt where
    RCCTCon ::
        RoleTys rt rs pre RNom ->
        RoleTys rt rs post RNom ->
        RoleCloseCoTarget rt rs (CCTCon d pre post plans)
    RCCTDelay ::
        RoleTy rt rs mf RNom ->
        RoleTy rt rs fn RNom ->
        RoleCloseCoTarget rt rs (CCTDelay mf fn)
    RCCTArr ::
        RoleTy rt rs mf RNom ->
        RoleTy rt rs mp RNom ->
        RoleTy rt rs a RNom ->
        RoleCloseCoTarget rt rs tgt ->
        RoleCloseCoTarget rt rs (CCTArr tm mf mp a tgt)

-- | @RoleRArgs rt rs rargs@: representational and phantom arguments in @rargs@ have role 'RNom'.
type RoleRArgs :: RoleTable -> List Role -> List RArg -> Type
data RoleRArgs rt rs rargs where
    RRANil :: RoleRArgs rt rs []
    RRANom :: RoleRArgs rt rs rest -> RoleRArgs rt rs (RANom co : rest)
    RRARep :: RoleRCo rt rs rco -> RoleRArgs rt rs rest -> RoleRArgs rt rs (RARep rco : rest)
    RRAPhant :: RoleTy rt rs t1 RNom -> RoleTy rt rs t2 RNom -> RoleRArgs rt rs rest -> RoleRArgs rt rs (RAPhant t1 t2 : rest)
    RRASizeOrd :: RoleRArgs rt rs rest -> RoleRArgs rt rs (RASizeOrd ev : rest)
    RRASizeSub :: RoleSizeSubEv rt rs sc -> RoleRArgs rt rs rest -> RoleRArgs rt rs (RASizeSub sc : rest)

-- | @RoleRCo rt rs rco@: type, kind, expression, and sub-coercion terms in a representational coercion have role 'RNom'.
type RoleRCo :: RoleTable -> List Role -> RCo -> Type
data RoleRCo rt rs rco where
    RRCRefl :: RoleTy rt rs t RNom -> RoleRCo rt rs (RCoRefl t)
    RRCVar :: Lookup rs x r -> RoleGe r RNom -> RoleRCo rt rs (RCoVar x)
    RRCCoArrRR :: RoleRCo rt rs r -> RoleRCo rt rs (RCoRCoArrR r)
    RRCCoArrLR :: RoleRCo rt rs r -> RoleRCo rt rs (RCoRCoArrL r)
    RRCSym :: RoleRCo rt rs r -> RoleRCo rt rs (RCoSym r)
    RRCTrans :: RoleRCo rt rs r1 -> RoleRCo rt rs r2 -> RoleRCo rt rs (RCoTrans r1 r2)
    RRCSub :: RoleRCo rt rs (RCoSub co)
    RRCNew :: RoleTys rt rs ts RNom -> RoleRCo rt rs (RCoNew d ts)
    RRCArr ::
        RoleTy rt rs mf RNom ->
        RoleRCo rt rs r1 ->
        RoleRCo rt rs r2 ->
        RoleRCo rt rs (RCoArr tm mf cpi r1 r2)
    RRCAll ::
        RoleTy rt rs mf RNom ->
        RoleKind rt rs k ->
        RoleRCo rt (RNom : rs) r ->
        RoleRCo rt rs (RCoAll tm mf k r)
    RRCAllD ::
        RoleRCo rt (RNom : rs) rb ->
        RoleRCo rt rs (RCoAllD tm cm kco rb)
    RRCExists :: RoleRCo rt rs r -> RoleRCo rt rs (RCoExists flag r)
    RRCReplay ::
        RoleExpr rt rs orig ->
        RoleExpr rt rs cur ->
        RoleRCo rt rs (RCoReplay lhs rhs orig cur)
    RRCPackPush ::
        RoleExpr rt rs pkg ->
        RoleRCo rt rs co ->
        RoleRCo rt rs (RCoPackPush lhs rhs pkg co)
    RRCPi ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs a RNom ->
        RoleRCo rt (RNom : rs) r ->
        RoleRCo rt rs (RCoPi tm vl vr mp a r)
    RRCPiD ::
        RoleRCo rt (RNom : rs) c2 ->
        RoleRCo rt rs (RCoPiD tm vl vr cpi c1 c2)
    RRCCon :: RoleRArgs rt rs rargs -> RoleRCo rt rs (RCoCon d rargs)
    RRCApp :: RoleRCo rt rs r -> RoleRCo rt rs (RCoApp r co)
    RRCFunDom :: RoleRCo rt rs r -> RoleRCo rt rs (RCoFunDom r)
    RRCFunInst :: RoleRCo rt rs r -> RoleExpr rt rs e -> RoleRCo rt rs (RCoFunInst r e)
    RRCDom :: RoleRCo rt rs r -> RoleRCo rt rs (RCoDom r)
    RRCCod :: RoleRCo rt rs r -> RoleRCo rt rs (RCoCod r)
    RRCSoloField :: RoleRCo rt rs r -> RoleRCo rt rs (RCoSoloField r)
    RRCInst :: RoleRCo rt rs r -> RoleTy rt rs t RNom -> RoleRCo rt rs (RCoInst r t)
    RRCInstK :: RoleRCo rt rs r -> RoleTy rt rs t RNom -> RoleRCo rt rs (RCoInstK r t)
    RRCInstArr :: RoleRCo rt rs r -> RoleTy rt rs t RNom -> RoleRCo rt rs (RCoInstArr r t)
    RRCPiDom :: RoleRCo rt rs r -> RoleRCo rt rs (RCoPiDom r)
    RRCInstR :: RoleRCo rt rs r -> RoleExpr rt rs e -> RoleRCo rt rs (RCoInstR r e)
    RRCCoInst :: RoleRCo rt rs r -> RoleRCo rt rs (RCoCoInst r co)
    RRCCoInstR :: RoleRCo rt rs r -> RoleRCo rt rs co -> RoleRCo rt rs (RCoRCoInst r co)
    RRCField ::
        RoleTys rt rs xs RNom ->
        RoleRArgs rt rs kos ->
        RoleExprs rt rs es ->
        RoleRCo rt rs rco ->
        RoleRCo rt rs (RCoField j k xs kos es rco)
    RRCSizeArr :: RoleRCo rt rs r -> RoleRCo rt rs (RCoSizeArr c r)
    RRCSizeArrCod :: RoleRCo rt rs r -> RoleRCo rt rs (RCoSizeArrCod r)
    RRCUTuple :: RoleTys rt rs reps RNom -> RoleRCos rt rs rcos -> RoleRCo rt rs (RCoUTuple reps rcos)
    RRCUTupleElem :: RoleRCo rt rs r -> RoleRCo rt rs (RCoUTupleElem i r)
    RRCUSum :: RoleTys rt rs reps RNom -> RoleRCos rt rs rcos -> RoleRCo rt rs (RCoUSum reps rcos)
    RRCUSumElem :: RoleRCo rt rs r -> RoleRCo rt rs (RCoUSumElem i r)

-- | 'RoleRCo' on each representational coercion of a list.
type RoleRCos :: RoleTable -> List Role -> List RCo -> Type
data RoleRCos rt rs rcos where
    RRCsNil :: RoleRCos rt rs []
    RRCsCons :: RoleRCo rt rs r -> RoleRCos rt rs rcos -> RoleRCos rt rs (r : rcos)

{- | @RoleExpr rt rs e@: every variable surviving erasure of @e@ and every
type-influencing annotation or representational/subtyping cast in @e@ has
role 'RNom' in @rs@. See Note [Expression annotation and cast roles in RoleExpr].
-}
type RoleExpr :: RoleTable -> List Role -> Expr -> Type
data RoleExpr rt rs e where
    REVar :: Lookup rs x r -> RoleGe r RNom -> RoleExpr rt rs (EVar x)
    REMatch :: RoleExpr rt rs (EMatch m)
    REMultOne :: RoleExpr rt rs EMultOne
    REMultMany :: RoleExpr rt rs EMultMany
    REMultMul :: RoleExpr rt rs p -> RoleExpr rt rs q -> RoleExpr rt rs (EMultMul p q)
    RESize0 :: RoleExpr rt rs ESize0
    RESizeUp :: RoleExpr rt rs i -> RoleExpr rt rs (ESizeUp i)
    RESizeMax :: RoleExpr rt rs i -> RoleExpr rt rs j -> RoleExpr rt rs (ESizeMax i j)
    RESizeFin :: RoleExpr rt rs i -> RoleExpr rt rs (ESizeFin i)
    RESizeInfty :: RoleExpr rt rs ESizeInfty
    RELit :: RoleExpr rt rs (ELit l)
    RELam ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs a RNom ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ELam tm mp a b)
    RELamR ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs a RNom ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ELamR tm vis mp a b)
    REApp :: RoleExpr rt rs f -> RoleExpr rt rs a -> RoleExpr rt rs (EApp f a)
    RETLam ::
        RoleKind rt rs k ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ETLam tm k b)
    RETApp :: RoleExpr rt rs e -> RoleTy rt rs t RNom -> RoleExpr rt rs (ETApp e t)
    RECoLam ::
        RoleTy rt rs t1 RNom ->
        RoleTy rt rs t2 RNom ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ECoLam t1 t2 b)
    RECoLamR ::
        RoleTy rt rs t1 RNom ->
        RoleTy rt rs t2 RNom ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ECoLamR t1 t2 b)
    REPack ::
        RoleTy rt rs schema RNom ->
        RoleTy rt rs w RNom ->
        RoleExpr rt rs e ->
        RoleExpr rt rs (EPack schema w e)
    REUnpack ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs schema RNom ->
        RoleExpr rt rs p ->
        RoleExpr rt (RNom : RNom : rs) body ->
        RoleExpr rt rs (EUnpack mp schema p r body)
    REObservedCase ::
        RoleTy rt rs schema RNom ->
        RoleExpr rt rs orig ->
        RoleExpr rt rs cur ->
        RoleTy rt rs r RNom ->
        RoleExprs rt (RNom : RNom : rs) arms ->
        RoleExpr rt rs (EObservedCase schema orig cur r arms)
    REObservedField ::
        RoleExpr rt rs cur ->
        RoleExpr rt rs terminal ->
        RoleExpr rt rs (EObservedField schema cur terminal)
    REPrivateField ::
        RoleTy rt rs schema RNom ->
        RoleExpr rt rs orig ->
        RoleExpr rt rs current ->
        RoleExpr rt rs (EPrivateField schema orig current)
    REUnpackNested ::
        RoleTy rt rs schema RNom ->
        RoleExpr rt rs pkg ->
        RoleTy rt rs r RNom ->
        RoleExprs rt (RNom : RNom : rs) arms ->
        RoleExpr rt rs (EUnpackNested schema pkg r arms)
    REUnpackCase ::
        RoleTy rt rs schema RNom ->
        RoleExpr rt rs pkg ->
        RoleTy rt rs r RNom ->
        RoleExprs rt (RNom : rs) arms ->
        RoleExpr rt rs (EUnpackCase schema pkg r arms)
    REUnpackPack ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs schema RNom ->
        RoleTy rt rs w RNom ->
        RoleExpr rt rs payload ->
        RoleExpr rt (RNom : RNom : rs) body ->
        RoleExpr rt rs (EUnpackPack mp schema w payload body)
    RECoApp :: RoleExpr rt rs f -> RoleExpr rt rs (ECoApp f co)
    RECoAppR :: RoleExpr rt rs f -> RoleExpr rt rs (ECoAppR f co)
    RECast :: RoleExpr rt rs e -> RoleExpr rt rs (ECast e co)
    RECastR :: RoleExpr rt rs e -> RoleRCo rt rs rco -> RoleExpr rt rs (ECastR e rco)
    RESubMult :: RoleExpr rt rs e -> RoleSubMultCo rt rs sc -> RoleExpr rt rs (ESubMult e sc)
    RECon ::
        RoleTys rt rs ts RNom ->
        RoleTys rt rs xs RNom ->
        RoleExprs rt rs es ->
        RoleExpr rt rs (ECon d i ts ord xs kos es)
    RECaseMatch ::
        RoleExpr rt rs e ->
        RoleTy rt rs r RNom ->
        RoleExpr rt rs m ->
        RoleExpr rt rs u ->
        RoleExpr rt rs (ECaseMatch e r m u)
    RESolo :: RoleExpr rt rs e -> RoleExpr rt rs (ESolo e)
    RECaseSolo :: RoleExpr rt rs e -> RoleExpr rt rs arm -> RoleExpr rt rs (ECaseSolo e arm)
    REIntAdd :: RoleExpr rt rs a -> RoleExpr rt rs b -> RoleExpr rt rs (EIntAdd w a b)
    REPrimOp1 :: RoleExpr rt rs a -> RoleExpr rt rs (EPrimOp1 w op a)
    REPrimOp2 :: RoleExpr rt rs a -> RoleExpr rt rs b -> RoleExpr rt rs (EPrimOp2 w op a b)
    REUTuple :: RoleTys rt rs reps RNom -> RoleTys rt rs ts RNom -> RoleExprs rt rs es -> RoleExpr rt rs (EUTuple reps ts es)
    RECaseUTuple :: RoleExpr rt rs e -> RoleTy rt rs r RNom -> RoleExpr rt rs arm -> RoleExpr rt rs (ECaseUTuple e r arm)
    REUSum :: RoleTys rt rs reps RNom -> RoleTys rt rs ts RNom -> RoleExpr rt rs e -> RoleExpr rt rs (EUSum reps ts i e)
    RECaseUSum :: RoleExpr rt rs e -> RoleTy rt rs r RNom -> RoleExprs rt rs arms -> RoleExpr rt rs (ECaseUSum e r arms)
    RECaseLit ::
        RoleExpr rt rs e ->
        RoleTy rt rs r RNom ->
        RoleExprs rt (RNom : rs) arms ->
        RoleExpr rt (RNom : rs) def ->
        RoleExpr rt rs (ECaseLit e r ks arms def)
    RECase ::
        RoleTy rt rs q RNom ->
        RoleExpr rt rs e ->
        RoleTy rt rs r RNom ->
        RoleExprs rt rs alts ->
        RoleExpr rt rs (ECase q e r alts)
    RECaseR ::
        RoleTy rt rs q RNom ->
        RoleTy rt rs i RNom ->
        RoleExpr rt rs e ->
        RoleTy rt rs r RNom ->
        RoleExprs rt rs alts ->
        RoleExpr rt rs (ECaseR q i e co r alts)
    RELet ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs ty RNom ->
        RoleExpr rt rs a ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ELet mp ty a b)
    REFix ::
        RoleTy rt rs a RNom ->
        RoleExpr rt (RNom : rs) e ->
        RoleExpr rt rs (EFix a e)
    RETy :: RoleTy rt rs t RNom -> RoleExpr rt rs (ETy t)
    REAbsurd :: RoleTy rt rs r RNom -> RoleExpr rt rs (EAbsurd r co)
    RESizeOrdLam ::
        RoleTy rt rs p RNom ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ESizeOrdLam p b)
    RESizeSubLam ::
        RoleTy rt rs a RNom ->
        RoleTy rt rs b0 RNom ->
        RoleExpr rt (RNom : rs) b ->
        RoleExpr rt rs (ESizeSubLam a b0 b)
    RESizeOrdApp :: RoleExpr rt rs f -> RoleExpr rt rs (ESizeOrdApp f ev)
    RESizeSubApp :: RoleExpr rt rs f -> RoleExpr rt rs (ESizeSubApp f sc)
    REDelay ::
        RoleTy rt rs i RNom ->
        RoleTy rt rs f RNom ->
        RoleExpr rt rs g ->
        RoleExpr rt rs (EDelay s i f g)
    REForce :: RoleTy rt rs j RNom -> RoleExpr rt rs d -> RoleExpr rt rs (EForce j ev d)
    RECoerceSize :: RoleExpr rt rs e -> RoleSizeSubEv rt rs sc -> RoleExpr rt rs (ECoerceSize e sc)
    RECloseCo ::
        RoleCloseCoTarget rt rs tgt ->
        RoleExpr rt (RNom : rs) body ->
        RoleExpr rt rs (ECloseCo tgt body)

-- | 'RoleExpr' on each expression of a list.
type RoleExprs :: RoleTable -> List Role -> List Expr -> Type
data RoleExprs rt rs es where
    REsNil :: RoleExprs rt rs []
    REsCons :: RoleExpr rt rs e -> RoleExprs rt rs es -> RoleExprs rt rs (e : es)

-- | 'RoleTy' on a prefix of arguments of a type constructor against its declared roles.
type RoleArgs :: RoleTable -> List Role -> List Ty -> List Role -> Role -> Type
data RoleArgs rt rs us drs req where
    RANil :: RoleArgs rt rs [] drs req
    RACons ::
        RoleTy rt rs u (composeRole req r) ->
        RoleArgs rt rs us drs req ->
        RoleArgs rt rs (u : us) (r : drs) req

-- | 'RoleTy' on each type of a list at one demand.
type RoleTys :: RoleTable -> List Role -> List Ty -> Role -> Type
data RoleTys rt rs us req where
    RTysNil :: RoleTys rt rs [] req
    RTysCons :: RoleTy rt rs u req -> RoleTys rt rs us req -> RoleTys rt rs (u : us) req

{- | Role checking on a parameter telescope in source order, accumulating the
reversed roles @rsRev@ of earlier parameters. Each parameter kind is checked
against @rsRev@ at nominal demand.
-}
type RoleKinds :: RoleTable -> List Role -> List Kind -> List Role -> Type
data RoleKinds rt rs ks rsRev where
    RKNil :: RoleKinds rt [] [] rsRev
    RKCons ::
        RoleKind rt rsRev k ->
        RoleKinds rt rs ks (r : rsRev) ->
        RoleKinds rt (r : rs) (k : ks) rsRev

{- Note [Dependent field roles in RSField]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A constructor field @SField mp f@ binds term variable @Zero@ across the
remaining telescope @slots@. When @Zero@ does not occur free in @slots@
(@freshFlagSlots Zero slots ~ True@), the field type @f@ is only used at
the term level and representational demand ('RRep') is sound.

When any later slot mentions @Zero@ (@freshFlagSlots Zero slots ~ False@),
for example in an equality slot @x ~N x@ or a dependent field type, a
representational coercion on the field type changes the kind @KTy f@ of
the reflected field variable inside nominal coercions produced by
'CFieldR'. Matching GHC's role inference, 'fieldSlotRole' therefore
demands 'RNom' on @f@ whenever a later slot references the bound field
variable.
-}

-- | True when variable @x@ does not occur free in @slots@.
freshFlagSlots :: Nat -> List Slot -> Bool
freshFlagSlots _ [] = True
freshFlagSlots x (SEx k : slots) = freshBoth (freshFlagK x k) (freshFlagSlots (Succ x) slots)
freshFlagSlots x (SEq k1 k2 (MkEqn l r) : slots) =
    freshBoth
        (freshFlagK x k1)
        (freshBoth (freshFlagK x k2) (freshBoth (freshFlagTy x l) (freshBoth (freshFlagTy x r) (freshFlagSlots (Succ x) slots))))
freshFlagSlots x (SEqR (MkEqn l r) : slots) =
    freshBoth (freshFlagTy x l) (freshBoth (freshFlagTy x r) (freshFlagSlots x slots))
freshFlagSlots x (SPrimField _ : slots) = freshFlagSlots x slots
freshFlagSlots x (SSizeOrd _ _ l r : slots) =
    freshBoth (freshFlagTy x l) (freshBoth (freshFlagTy x r) (freshFlagSlots x slots))
freshFlagSlots x (SField mp f : slots) =
    freshBoth (freshFlagTy x mp) (freshBoth (freshFlagTy x f) (freshFlagSlots (Succ x) slots))

-- | Use a nominal role when the later slots refer to the field.
freshFieldRole :: Bool -> Role
freshFieldRole True = RRep
freshFieldRole False = RNom

-- | Role demand on a constructor field type: 'RRep' if later slots ignore its binder, else 'RNom'.
fieldSlotRole :: List Slot -> Role
fieldSlotRole slots = freshFieldRole (freshFlagSlots Zero slots)

-- | Every constructor field role demand is at least representational.
fieldSlotRoleGeRep :: foreach (slots :: List Slot) -> RoleGe (fieldSlotRole slots) RRep
fieldSlotRoleGeRep slots = case freshFlagSlots Zero slots of
    True -> RGRep
    False -> RGNom

-- | Role checking on the slots of a constructor telescope (with reversed roles).
type RoleSlots :: RoleTable -> List Role -> List Slot -> Type
data RoleSlots rt rs slots where
    RSNil :: RoleSlots rt rs []
    RSEx ::
        RoleKind rt rs k ->
        RoleSlots rt (RNom : rs) slots ->
        RoleSlots rt rs (SEx k : slots)
    RSEq ::
        RoleKind rt rs k1 ->
        RoleKind rt rs k2 ->
        RoleTy rt rs l RNom ->
        RoleTy rt rs r RNom ->
        RoleSlots rt (RNom : rs) slots ->
        RoleSlots rt rs (SEq k1 k2 (MkEqn l r) : slots)
    RSEqR ::
        RoleTy rt rs l RRep ->
        RoleTy rt rs r RRep ->
        RoleSlots rt rs slots ->
        RoleSlots rt rs (SEqR (MkEqn l r) : slots)
    RSPrim :: RoleSlots rt rs slots -> RoleSlots rt rs (SPrimField p : slots)
    RSSizeOrd ::
        RoleTy rt rs l RNom ->
        RoleTy rt rs r RNom ->
        RoleSlots rt rs slots ->
        RoleSlots rt rs (SSizeOrd rel s l r : slots)
    RSField ::
        RoleTy rt rs mp RNom ->
        RoleTy rt rs f (fieldSlotRole slots) ->
        RoleSlots rt (RNom : rs) slots ->
        RoleSlots rt rs (SField mp f : slots)

-- | Role checking on each constructor of a datatype.
type RoleCons :: RoleTable -> List Role -> List Con -> Type
data RoleCons rt rs cs where
    RCNil :: RoleCons rt rs []
    RCCons :: RoleSlots rt rs slots -> RoleCons rt rs cs -> RoleCons rt rs (MkCon slots : cs)

-- | Role checking on a list of declarations against the role table @rt@.
type RolesOk :: Sig -> RoleTable -> List Decl -> RoleTable -> Type
data RolesOk sig rt ds rts where
    RolesFamily :: RolesOk sig rt ds rts -> RolesOk sig rt (MkFamilyDecl ks mode rules : ds) (nominalParams ks : rts)
    RolesIdxFamily :: RolesOk sig rt ds rts -> RolesOk sig rt (MkIdxFamilyDecl ks res mode rules : ds) (nominalParams ks : rts)
    RolesNil :: RolesOk sig rt [] []
    RolesDecl ::
        RoleKinds rt rs ks [] ->
        RoleCons rt (revRoles rs) cs ->
        RolesOk sig rt ds rts ->
        RolesOk sig rt (MkDecl ks cs : ds) (rs : rts)
    RolesCoDecl ::
        RoleKinds rt rs ks [] ->
        RoleCons rt (revRoles rs) cs ->
        RolesOk sig rt ds rts ->
        RolesOk sig rt (MkCoDecl ks cs : ds) (rs : rts)
    RolesNew ::
        RoleKinds rt rs ks [] ->
        RoleTy rt (revRoles rs) rep RRep ->
        RolesOk sig rt ds rts ->
        RolesOk sig rt (MkNewDecl ks rep : ds) (rs : rts)

-- | A sound role table for the whole signature. See Note [Representational coercions].
type RolesSig :: Sig -> RoleTable -> Type
type RolesSig sig rt = RolesOk sig rt sig rt

{- | Representational coercions: @RCoHas sig g rco t1 t2@ says that @rco@
shows @t1 ~R t2@. See Note [Representational coercions].
-}
type RCoHas :: Sig -> List Entry -> RCo -> Ty -> Ty -> Type
data RCoHas sig g rco t1 t2 where
    RCRefl :: HasKind sig g t k -> RCoHas sig g (RCoRefl t) t t
    RCVar :: LookupEntry g x (ECoerR t1 t2) -> RCoHas sig g (RCoVar x) t1 t2
    RCCoArrRR ::
        RCoHas sig g rco (TCoArrR t1 t2 b1) (TCoArrR u1 u2 b2) ->
        RCoHas sig g (RCoRCoArrR rco) t2 u2
    RCCoArrLR ::
        RCoHas sig g rco (TCoArrR t1 t2 b1) (TCoArrR u1 u2 b2) ->
        RCoHas sig g (RCoRCoArrL rco) t1 u1
    RCSym :: RCoHas sig g rco t1 t2 -> RCoHas sig g (RCoSym rco) t2 t1
    RCTrans :: RCoHas sig g r1 t1 t2 -> RCoHas sig g r2 t2 t3 -> RCoHas sig g (RCoTrans r1 r2) t1 t3
    RCSub :: CoHas sig g co t1 t2 -> RCoHas sig g (RCoSub co) t1 t2
    RCNew ::
        Lookup sig d (MkNewDecl ks rep) ->
        KArgs sig g ts ks [] ->
        RCoHas sig g (RCoNew d ts) (tConApp d ts) (substParams (revTys ts) rep)
    RCArr ::
        HasKind sig g mf (KVal TMatchability) ->
        CoHas sig g cpi mp1 mp2 ->
        HasKind sig g mp1 (KVal TMultiplicity) ->
        HasKind sig g mp2 (KVal TMultiplicity) ->
        RCoHas sig g r1 a1 a2 ->
        RuntimeType sig g (TTypeHead s1 rep1) a1 ->
        RuntimeType sig g (TTypeHead s1 rep1) a2 ->
        RCoHas sig g r2 b1 b2 ->
        RuntimeType sig g (TTypeHead s2 rep2) b1 ->
        RuntimeType sig g (TTypeHead s2 rep2) b2 ->
        RCoHas
            sig
            g
            (RCoArr tm mf cpi r1 r2)
            (TArr tm mf mp1 (TTypeHead s1 rep1) (TTypeHead s2 rep2) a1 b1)
            (TArr tm mf mp2 (TTypeHead s1 rep1) (TTypeHead s2 rep2) a2 b2)
    RCAll ::
        HasKind sig g mf (KVal TMatchability) ->
        WfKind sig g k ->
        HasKind sig (EType k : g) b1 KType ->
        HasKind sig (EType k : g) b2 KType ->
        RCoHas sig (EType k : g) r b1 b2 ->
        RCoHas sig g (RCoAll tm mf k r) (TAll tm mf k b1) (TAll tm mf k b2)
    RCAllD ::
        SameKindTag k1 k2 ->
        CoHas sig g cm mf1 mf2 ->
        HasKind sig g mf1 (KVal TMatchability) ->
        HasKind sig g mf2 (KVal TMatchability) ->
        KCoHas sig g kco k1 k2 ->
        WfKind sig g k1 ->
        WfKind sig g k2 ->
        HasKind sig (EType k1 : g) b1 KType ->
        HasKind sig (EType k1 : g) b2 KType ->
        RCoHas sig (EType k1 : g) rb b1 b2 ->
        RCoHas
            sig
            g
            (RCoAllD tm cm kco rb)
            (TAll tm mf1 k1 b1)
            (TAll tm mf2 k2 (adjustAllBody k1 kco b2))
    RCExists ::
        RCoHas sig g r (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ->
        HasKind sig g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) KType ->
        HasKind sig g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) KType ->
        RCoHas sig g (RCoExists flag r) (TExists flag k1 b1) (TExists flag k2 b2)
    RCReplay ::
        TypeRetKind k ->
        PackedWitness sig g current (TExists f k b) w ->
        HasTypeM Irrel sig g orig (TExists f k b) ->
        HasTypeM Irrel sig g current (TExists f k b) ->
        HasKind sig g w k ->
        StepsTo sig g orig current ->
        RCoHas sig g (RCoReplay (instTy b w) (instTy b (THidden orig)) orig current) (instTy b w) (instTy b (THidden orig))
    RCPackKind ::
        Value sig g e ->
        HasTypeM Irrel sig g (EPack (TExists f k1 b1) w e) (TExists f k1 b1) ->
        HasKind sig g (TExists h k2 b2) KType ->
        RCoHas sig g co (TExists f k1 b1) (TExists h k2 b2) ->
        RCoHas sig g (PackKindCo k1 k2 (EPack (TExists f k1 b1) w e) co) (PackMarker k1) (PackMarker k2)
    RCPackField ::
        Value sig g e ->
        SameKindTag k1 k2 ->
        HasTypeM Irrel sig g (EPack (TExists f k1 b1) w e) (TExists f k1 b1) ->
        HasKind sig g (TExists h k2 b2) KType ->
        RCoHas sig g co (TExists f k1 b1) (TExists h k2 b2) ->
        RCoHas
            sig
            g
            (RCoPackPush (instTy b1 w) (instTy b2 (adjustPackWitness k2 w (PackKindCo k1 k2 (EPack (TExists f k1 b1) w e) co))) (EPack (TExists f k1 b1) w e) co)
            (instTy b1 w)
            (instTy b2 (adjustPackWitness k2 w (PackKindCo k1 k2 (EPack (TExists f k1 b1) w e) co)))
    RCPi ::
        isDictionary vl :~: isDictionary vr ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a KType ->
        HasKind sig (ERet a : g) b1 KType ->
        HasKind sig (ERet a : g) b2 KType ->
        RCoHas sig (ERet a : g) c b1 b2 ->
        RCoHas sig g (RCoPi tm vl vr mp a c) (mkRetFun tm vl mp a b1) (mkRetFun tm vr mp a b2)
    RCPiD ::
        isDictionary vl :~: isDictionary vr ->
        CoHas sig g cpi mp1 mp2 ->
        HasKind sig g mp1 (KVal TMultiplicity) ->
        HasKind sig g mp2 (KVal TMultiplicity) ->
        CoHas sig g c1 a1 a2 ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        HasKind sig (ERet a1 : g) b1 KType ->
        HasKind sig (ERet a1 : g) b2 KType ->
        RCoHas sig (ERet a1 : g) c2 b1 b2 ->
        RCoHas
            sig
            g
            (RCoPiD tm vl vr cpi c1 c2)
            (mkRetFun tm vl mp1 a1 b1)
            (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))))
    RCCon ::
        RolesSig sig rt ->
        Lookup rt d rs ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        HasKind sig g (tConApp d ts1) k1 ->
        HasKind sig g (tConApp d ts2) k2 ->
        RCoHas sig g (RCoCon d rargs) (tConApp d ts1) (tConApp d ts2)
    RCApp ::
        RCoHas sig g rco f1 f2 ->
        CoHas sig g co a1 a2 ->
        HasKind sig g (TApp f1 a1) k ->
        HasKind sig g (TApp f2 a2) k ->
        RCoHas sig g (RCoApp rco co) (TApp f1 a1) (TApp f2 a2)
    RCFunDom ::
        FunView t1 tm1 mp1 a1 b1 ->
        FunView t2 tm2 mp2 a2 b2 ->
        RCoHas sig g rco t1 t2 ->
        RCoHas sig g (RCoFunDom rco) a1 a2
    RCFunInst ::
        FunView t1 tm1 mp1 a1 b1 ->
        FunView t2 tm2 mp2 a2 b2 ->
        RCoHas sig g rco t1 t2 ->
        HasTypeM Irrel sig g e a2 ->
        RCoHas sig g (RCoFunInst rco e) (instTm b1 (ECastR e (RCoSym (RCoFunDom rco)))) (instTm b2 e)
    RCDom ::
        RCoHas sig g rco (TArr tm1 mf1 mp1 h1 h2 a1 b1) (TArr tm2 mf2 mp2 h1' h2' a2 b2) ->
        RCoHas sig g (RCoDom rco) a1 a2
    RCCod ::
        RCoHas sig g rco (TArr tm1 mf1 mp1 h1 h2 a1 b1) (TArr tm2 mf2 mp2 h1' h2' a2 b2) ->
        RCoHas sig g (RCoCod rco) b1 b2
    RCSoloField ::
        HasKind sig g a KType ->
        HasKind sig g b KType ->
        RCoHas sig g rco (TSolo a) (TSolo b) ->
        RCoHas sig g (RCoSoloField rco) a b
    RCInst ::
        RCoHas sig g rco (TAll tm1 mf1 k b1) (TAll tm2 mf2 k b2) ->
        HasKind sig g t k ->
        RCoHas sig g (RCoInst rco t) (instTy b1 t) (instTy b2 t)
    RCInstK ::
        RCoHas sig g rco (TAll tm1 mf1 (KTy (KClassVal h1) a1) b1) (TAll tm2 mf2 (KTy (KClassVal h2) a2) b2) ->
        HasKind sig g t (KTy (KClassVal h2) a2) ->
        RCoHas
            sig
            g
            (RCoInstK rco t)
            (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco))))))
            (instTy b2 t)
    RCInstArr ::
        SameHigherKind k1 k2 ->
        RCoHas sig g rco (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2) ->
        HasKind sig g t k2 ->
        RCoHas
            sig
            g
            (RCoInstArr rco t)
            (instTy b1 (TCast t (KCoSym (KCoAllDom rco))))
            (instTy b2 t)
    RCPiDom ::
        RCoHas sig g rco (TPi tm1 vl mp1 a1 b1) (TPi tm2 vr mp2 a2 b2) ->
        RCoHas sig g (RCoPiDom rco) a1 a2
    RCInstR ::
        RCoHas sig g rco (TPi tm1 vl mp1 a1 b1) (TPi tm2 vr mp2 a2 b2) ->
        HasTypeM Irrel sig g e a2 ->
        RCoHas sig g (RCoInstR rco e) (instTm b1 (ECastR e (RCoSym (RCoPiDom rco)))) (instTm b2 e)
    RCCoInst ::
        RCoHas sig g rco (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) ->
        CoHas sig g co u1 u2 ->
        RCoHas
            sig
            g
            (RCoCoInst rco co)
            (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))))
            (instCo b2 co)
    RCCoInstR ::
        RCoHas sig g rco (TCoArrR t1 t2 b1) (TCoArrR u1 u2 b2) ->
        RCoHas sig g co u1 u2 ->
        RCoHas
            sig
            g
            (RCoRCoInst rco co)
            (instRCo b1 (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco)))))
            (instRCo b2 co)
    RCField ::
        RCoHas sig g rco u1 u2 ->
        tConSpine u1 :~: IsConSpine d ts1 ->
        tConSpine u2 :~: IsConSpine d ts2 ->
        LookupAlg sig d ks cs ->
        Lookup cs j (MkCon slots) ->
        sameLenKinds ks ts1 :~: True ->
        sameLenKinds ks ts2 :~: True ->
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
        RCoHas sig g (RCoField j k xs kos es rco) t1 t2
    RCSizeArr ::
        CoHas sig g c1 p1 p2 ->
        RCoHas sig g r2 b1 b2 ->
        HasKind sig g p1 KZeroBitConstraint ->
        HasKind sig g p2 KZeroBitConstraint ->
        HasKind sig g b1 KType ->
        HasKind sig g b2 KType ->
        RCoHas sig g (RCoSizeArr c1 r2) (TSizeArr p1 b1) (TSizeArr p2 b2)
    RCSizeArrCod ::
        RCoHas sig g rco (TSizeArr p1 b1) (TSizeArr p2 b2) ->
        RCoHas sig g (RCoSizeArrCod rco) b1 b2
    RCUTuple ::
        RCoList sig g rcos ts1 ts2 ->
        KUTupleTys sig g rs ts1 ->
        KUTupleTys sig g rs ts2 ->
        RCoHas sig g (RCoUTuple rs rcos) (TUnboxedTuple rs ts1) (TUnboxedTuple rs ts2)
    RCUTupleElem ::
        RCoHas sig g rco (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        RCoHas sig g (RCoUTupleElem k rco) t1 t2
    RCUSum ::
        RCoList sig g rcos ts1 ts2 ->
        KUTupleTys sig g rs ts1 ->
        KUTupleTys sig g rs ts2 ->
        RCoHas sig g (RCoUSum rs rcos) (TUnboxedSum rs ts1) (TUnboxedSum rs ts2)
    RCUSumElem ::
        RCoHas sig g rco (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        RCoHas sig g (RCoUSumElem k rco) t1 t2

-- | 'RCoHas' on each element of a representational coercion list.
type RCoList :: Sig -> List Entry -> List RCo -> List Ty -> List Ty -> Type
data RCoList sig g rcos ts1 ts2 where
    RCoListNil :: RCoList sig g [] [] []
    RCoListCons :: RCoHas sig g rco t1 t2 -> RCoList sig g rcos ts1 ts2 -> RCoList sig g (rco : rcos) (t1 : ts1) (t2 : ts2)

-- | 'RCoHas' on a prefix of role-tagged arguments of 'RCoCon'.
type RCoArgs :: Sig -> List Entry -> List RArg -> List Role -> List Ty -> List Ty -> Type
data RCoArgs sig g rargs rs ts1 ts2 where
    RCoArgsNil :: RCoArgs sig g [] rs [] []
    RCoArgsNom ::
        CoHas sig g co t1 t2 ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgs sig g (RANom co : rargs) (RNom : rs) (t1 : ts1) (t2 : ts2)
    RCoArgsRep ::
        RCoHas sig g rco t1 t2 ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgs sig g (RARep rco : rargs) (RRep : rs) (t1 : ts1) (t2 : ts2)
    RCoArgsPhant ::
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgs sig g (RAPhant t1 t2 : rargs) (RPhant : rs) (t1 : ts1) (t2 : ts2)

{- | The arguments of a construction at a telescope: the existential types
@xs@, the equation coercions @kos@ and the fields @es@, checked in
telescope order. The reversed environment @env@ holds the types of the
parameters, of the existential slots and of the retained fields before the
current slot (most recent at index 0): a retained field gives the form
'reflect' of its value. See Note [Constructor telescopes] in
"DHCore.Dep.Sig".
-}

{- Note [Evaluation mode for neutral index families]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Runtime expressions ('EvalMode' = 'Runtime') satisfy closed progress
("DHCore.Dep.Eval"). Type-level expressions inside 'KTm', 'KHidden', and
coercion premises ('EvalMode' = 'Irrel') are erased at run time and checked
only for kinding, substitution, preservation, and coercion consistency.

An index-valued type family ('MkIdxFamilyDecl') returns a lifted index type
@KTy (substParams (revTys args) res)@ via 'KIdxFamily'. Its unreflected form
@ETy (TFam f args)@ is typed by 'TyIdxFamily' only at 'Irrel'. Thus
'unreflectTyping' stays total on 'KIdxFamily', while 'TyIdxFamily' is
uninhabited at 'Runtime' so closed progress remains unchanged.
-}

-- | Whether an expression derivation is executable at run time or erased in a type.
data EvalMode = Runtime | Irrel
    deriving (Eq, Show)

-- | Retained singleton for 'EvalMode'.
type SMode :: EvalMode -> Type
data SMode m where
    SRuntime :: SMode Runtime
    SIrrel :: SMode Irrel

-- | Subsumption order on evaluation modes: 'Runtime' embeds into 'Irrel'.
type ModeLe :: EvalMode -> EvalMode -> Type
data ModeLe m1 m2 where
    MRefl :: ModeLe m m
    MToIrrel :: ModeLe Runtime Irrel

type SlotsOkM :: EvalMode -> Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data SlotsOkM m sig g slots xs kos es env where
    SlotsNil :: SlotsOkM m sig g [] [] [] [] env
    SlotsEx ::
        HasKind sig g x (substParamsKindD Zero env k) ->
        SlotsOkM m sig g slots xs kos es (ArgTy x : env) ->
        SlotsOkM m sig g (SEx k : slots) (x : xs) kos es env
    SlotsEq ::
        CoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        SlotsOkM m sig g slots xs kos es (ArgCo ko : env) ->
        SlotsOkM m sig g (SEq k1 k2 (MkEqn l rt) : slots) xs (RANom ko : kos) es env
    SlotsEqR ::
        RCoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        SlotsOkM m sig g slots xs kos es env ->
        SlotsOkM m sig g (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env
    SlotsPrim :: HasTypeM m sig g e (TPrim p) -> SlotsOkM m sig g slots xs kos es env -> SlotsOkM m sig g (SPrimField p : slots) xs kos (e : es) env
    SlotsSizeOrd ::
        SizeOrdHas sig g ev (sizeOrdPred rel s (substParamsD Zero env l) (substParamsD Zero env rt)) ->
        SlotsOkM m sig g slots xs kos es env ->
        SlotsOkM m sig g (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env
    SlotsField ::
        HasKind sig (relCtx g) (substParamsD Zero env f) KType ->
        HasTypeM m sig g e (substParamsD Zero env f) ->
        SlotsOkM m sig g slots xs kos es (ArgTy (reflect e) : env) ->
        SlotsOkM m sig g (SField mp f : slots) xs kos (e : es) env

-- | Runtime constructor-slot typing.
type SlotsOk :: Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
type SlotsOk = SlotsOkM Runtime

{- Note [Directed sub-multiplicity coercions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'SubMultHas' types directed sub-multiplicity coercions ('SubMultCo'),
representing GHC's @SubMultProv@ subtyping (@a %1 -> b <: a %w -> b@) without
symmetry. Placing @SubMultProv@ inside symmetric 'CoHas' or 'RCoHas' would
allow @SymCo SubMultProv@ to forge linear functions from unrestricted ones
(refuted in "DHCore.Dep.Linear.Usage" by @symSubMultBreaksLinearity@).

'SMCoOne' and 'SMCoArr' store the domain and codomain classifiers of
'TArr'. The 'RuntimeType' premises must justify these exact classifiers.
Thus the syntax fixes both classifiers even when comparing derivations
in different contexts. Only the child coercions can change the domain
and codomain types in 'SMCoArr'.

'ESubMult' erases in zero steps ('eraseTerm (ESubMult e _) = eraseTerm e').
Every non-atomic coercion reduces immediately ('SSubMultRefl', 'SSubMultTrans'),
so any value of form @ESubMult v sc@ carries an atomic function coercion
('SMCoOne', 'SMCoArr', 'SMCoAll', or 'SMCoPi') and pushes cleanly at 'EApp'
and 'ETApp', including behind 'ECastR'.
-}

-- | Strictly directed (non-symmetric) sub-multiplicity coercions. See Note [Directed sub-multiplicity coercions].
type SubMultHas :: Sig -> List Entry -> SubMultCo -> Ty -> Ty -> Type
data SubMultHas sig g sc t1 t2 where
    SMRefl :: SubMultHas sig g (SMCoRefl t) t t
    SMOne ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g w (KVal TMultiplicity) ->
        RuntimeType sig g (TTypeHead s1 rep1) a ->
        RuntimeType sig g (TTypeHead s2 rep2) b ->
        SubMultHas
            sig
            g
            (SMCoOne tm mf w (TTypeHead s1 rep1) (TTypeHead s2 rep2) a b)
            (TArr tm mf TMultOne (TTypeHead s1 rep1) (TTypeHead s2 rep2) a b)
            (TArr tm mf w (TTypeHead s1 rep1) (TTypeHead s2 rep2) a b)
    SMArr ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g mp (KVal TMultiplicity) ->
        RuntimeType sig g (TTypeHead s1 rep1) a1 ->
        RuntimeType sig g (TTypeHead s1 rep1) a2 ->
        RuntimeType sig g (TTypeHead s2 rep2) b1 ->
        RuntimeType sig g (TTypeHead s2 rep2) b2 ->
        SubMultHas sig g sc1 a2 a1 ->
        SubMultHas sig g sc2 b1 b2 ->
        SubMultHas
            sig
            g
            (SMCoArr tm mf mp (TTypeHead s1 rep1) (TTypeHead s2 rep2) sc1 sc2)
            (TArr tm mf mp (TTypeHead s1 rep1) (TTypeHead s2 rep2) a1 b1)
            (TArr tm mf mp (TTypeHead s1 rep1) (TTypeHead s2 rep2) a2 b2)
    SMAll ::
        HasKind sig g mf (KVal TMatchability) ->
        WfKind sig g k ->
        HasKind sig (EType k : g) b1 KType ->
        HasKind sig (EType k : g) b2 KType ->
        SubMultHas sig (EType k : g) sc b1 b2 ->
        SubMultHas sig g (SMCoAll tm mf k sc) (TAll tm mf k b1) (TAll tm mf k b2)
    SMPi ::
        mkRetFun tm vis mp a b1 :~: TPi tm vis mp a b1 ->
        mkRetFun tm vis mp a b2 :~: TPi tm vis mp a b2 ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a KType ->
        HasKind sig (ERet a : g) b1 KType ->
        HasKind sig (ERet a : g) b2 KType ->
        SubMultHas sig (ERet a : g) sc b1 b2 ->
        SubMultHas sig g (SMCoPi tm vis mp a sc) (TPi tm vis mp a b1) (TPi tm vis mp a b2)
    SMTrans ::
        SubMultHas sig g c1 t1 t2 ->
        SubMultHas sig g c2 t2 t3 ->
        SubMultHas sig g (SMCoTrans c1 c2) t1 t3

-- | Expected kind of the left-hand side of a size ordering relation.
sizeOrdLeftKind :: SizeOrdRel -> SizeSort -> Kind
sizeOrdLeftKind SizeLt _ = kVal TSize
sizeOrdLeftKind SizeLe s = sizeSortKind s

-- | Expected size sort of the left-hand side of a size ordering relation.
sizeOrdLeftSort :: SizeOrdRel -> SizeSort -> SizeSort
sizeOrdLeftSort SizeLt _ = SortSize
sizeOrdLeftSort SizeLe s = s

-- | Index @x@ does not occur free in any slot of a constructor telescope.
type FreshSlots :: Nat -> List Slot -> Type
data FreshSlots x slots where
    FSNil :: FreshSlots x []
    FSEx :: FreshK x k -> FreshSlots (Succ x) slots -> FreshSlots x (SEx k : slots)
    FSEq :: FreshK x k1 -> FreshK x k2 -> FreshTy x l -> FreshTy x r -> FreshSlots (Succ x) slots -> FreshSlots x (SEq k1 k2 (MkEqn l r) : slots)
    FSEqR :: FreshTy x l -> FreshTy x r -> FreshSlots x slots -> FreshSlots x (SEqR (MkEqn l r) : slots)
    FSPrim :: FreshSlots x slots -> FreshSlots x (SPrimField p : slots)
    FSSizeOrd :: FreshTy x l -> FreshTy x r -> FreshSlots x slots -> FreshSlots x (SSizeOrd rel s l r : slots)
    FSField :: FreshTy x mp -> FreshTy x f -> FreshSlots (Succ x) slots -> FreshSlots x (SField mp f : slots)

-- | Every index strictly below @k@ is fresh in type @t@.
type FreshBelowTy :: Nat -> Ty -> Type
data FreshBelowTy k t where
    FBTZero :: FreshBelowTy Zero t
    FBTSucc :: FreshTy k t -> FreshBelowTy k t -> FreshBelowTy (Succ k) t

{- | Constructive monotonicity of a size expression @t@ in parameter index @x@
of sort @sIn@, producing a size expression of sort @sOut@.
-}
type SizeMono :: Nat -> SizeSort -> SizeSort -> Ty -> Type
data SizeMono x sIn sOut t where
    SMFresh :: FreshTy x t -> SizeMono x sIn sOut t
    SMVar :: SizeMono x s s (TVar x)
    SMUp :: SizeMono x sIn SortSize t -> SizeMono x sIn SortSize (TSizeUp t)
    SMFin :: SizeMono x sIn SortSize t -> SizeMono x sIn SortExtSize (TSizeFin t)
    SMMax :: SizeMono x sIn SortSize t1 -> SizeMono x sIn SortSize t2 -> SizeMono x sIn SortSize (TSizeMax t1 t2)

-- | True when a type is syntactically an unboxed primitive or native singleton.
isPrimOrSolo :: Ty -> Bool
isPrimOrSolo (TPrim _) = True
isPrimOrSolo (TSolo _) = True
isPrimOrSolo _ = False

{- | Constructive polarized variance proof for one constructor field type @f@
with respect to size parameter index @x@ of sort @sIn@ in direction @dir@.
-}
type PolarField :: Sig -> Nat -> SizeSort -> VarianceDir -> Ty -> Type
data PolarField sig x sIn dir f where
    PFFresh :: FreshTy x f -> PolarField sig x sIn dir f
    PFArr ::
        isPrimOrSolo b :~: False ->
        FreshTy x mf ->
        FreshTy x mp ->
        PolarField sig x sIn (flipVarDir dir) a ->
        PolarField sig x sIn dir b ->
        PolarField sig x sIn dir (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b)
    PFDelay ::
        FreshTy x mf ->
        SizeMono x sIn s bound ->
        FreshTy x fn ->
        PolarField sig x sIn VarContra (TDelayed s mf bound fn)
    PFConCov ::
        Lookup sig d' (MkDecl ks' cs') ->
        Lookup ks' (lenTys pre') (sizeSortKind s') ->
        sameLenKinds ks' (appendTys pre' (mid' : post')) :~: True ->
        FreshTys x pre' ->
        FreshTys x post' ->
        SizeMono x sIn s' mid' ->
        freshFlagTy x mid' :~: False ->
        PolarCons sig (lenTys post') s' VarCov cs' ->
        PolarField sig x sIn VarCov (tConApp d' (appendTys pre' (mid' : post')))
    PFConContra ::
        Lookup sig d' (MkCoDecl ks' cs') ->
        Lookup ks' (lenTys pre') (sizeSortKind s') ->
        sameLenKinds ks' (appendTys pre' (mid' : post')) :~: True ->
        FreshTys x pre' ->
        FreshTys x post' ->
        SizeMono x sIn s' mid' ->
        freshFlagTy x mid' :~: False ->
        PolarCons sig (lenTys post') s' VarContra cs' ->
        PolarField sig x sIn VarContra (tConApp d' (appendTys pre' (mid' : post')))

-- | Constructive polarized variance proof across a constructor slot telescope.
type PolarSlots :: Sig -> Nat -> SizeSort -> VarianceDir -> List Slot -> Type
data PolarSlots sig x sIn dir slots where
    PSNil :: PolarSlots sig x sIn dir []
    PSEx :: FreshK x k -> PolarSlots sig (Succ x) sIn dir slots -> PolarSlots sig x sIn dir (SEx k : slots)
    PSEq :: FreshK x k1 -> FreshK x k2 -> FreshTy x l -> FreshTy x r -> PolarSlots sig (Succ x) sIn dir slots -> PolarSlots sig x sIn dir (SEq k1 k2 (MkEqn l r) : slots)
    PSEqR :: FreshTy x l -> FreshTy x r -> PolarSlots sig x sIn dir slots -> PolarSlots sig x sIn dir (SEqR (MkEqn l r) : slots)
    PSPrim :: PolarSlots sig x sIn dir slots -> PolarSlots sig x sIn dir (SPrimField p : slots)
    PSSizeOrdCov ::
        FreshTy x l ->
        SizeMono x sIn s r ->
        PolarSlots sig x sIn VarCov slots ->
        PolarSlots sig x sIn VarCov (SSizeOrd rel s l r : slots)
    PSSizeOrdContra ::
        SizeMono x sIn (sizeOrdLeftSort rel s) l ->
        FreshTy x r ->
        PolarSlots sig x sIn VarContra slots ->
        PolarSlots sig x sIn VarContra (SSizeOrd rel s l r : slots)
    PSFieldFresh ::
        FreshTy x mp ->
        FreshTy x f ->
        PolarSlots sig (Succ x) sIn dir slots ->
        PolarSlots sig x sIn dir (SField mp f : slots)
    PSFieldCoerce ::
        FreshTy x mp ->
        PolarField sig x sIn dir f ->
        FreshSlots Zero slots ->
        PolarSlots sig (Succ x) sIn dir slots ->
        PolarSlots sig x sIn dir (SField mp f : slots)

-- | Constructive polarized variance proof across all constructors of a declaration.
type PolarCons :: Sig -> Nat -> SizeSort -> VarianceDir -> List Con -> Type
data PolarCons sig x sIn dir cs where
    PCNil :: PolarCons sig x sIn dir []
    PCCons ::
        PolarSlots sig x sIn dir slots ->
        PolarCons sig x sIn dir cs ->
        PolarCons sig x sIn dir (MkCon slots : cs)

-- | Slot-level continuity judgment for one field-only constructor under 'ECloseCo'.
type CloseCoSlotsOk :: Sig -> List Entry -> Nat -> Nat -> List Ty -> List Ty -> List Slot -> List CloseCoSlot -> Type
data CloseCoSlotsOk sig g k x pre post slots plan where
    CCSNil :: CloseCoSlotsOk sig g k x pre post [] []
    CCSPrim ::
        CloseCoSlotsOk sig g k x pre post slots plan ->
        CloseCoSlotsOk sig g k x pre post (SPrimField p : slots) (CCSlotFresh : plan)
    CCSFieldFresh ::
        FreshBelowTy k mp ->
        FreshBelowTy k f ->
        FreshTy (addNat k x) mp ->
        FreshTy (addNat k x) f ->
        CloseCoSlotsOk sig g (Succ k) x pre post slots plan ->
        CloseCoSlotsOk sig g k x pre post (SField mp f : slots) (CCSlotFresh : plan)
    CCSFieldClose ::
        FreshBelowTy k mp ->
        FreshBelowTy k f ->
        FreshTy (addNat k x) mp ->
        CloseCoTargetOk sig g tgt ->
        substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))) f :~: closeCoBodyTy tgt ->
        substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))) f :~: closeCoInftyTy tgt ->
        CloseCoSlotsOk sig g (Succ k) x pre post slots plan ->
        CloseCoSlotsOk sig g k x pre post (SField mp f : slots) (CCSlotClose tgt : plan)

-- | Constructor-list continuity judgment for a coinductive 'CCTCon' target.
type CloseCoConsOk :: Sig -> List Entry -> Nat -> List Ty -> List Ty -> List Con -> List (List CloseCoSlot) -> Type
data CloseCoConsOk sig g x pre post cs plans where
    CCCNil :: CloseCoConsOk sig g x pre post [] []
    CCCConsFresh ::
        FreshSlots x slots ->
        CloseCoConsOk sig g x pre post cs plans ->
        CloseCoConsOk sig g x pre post (MkCon slots : cs) (allFreshPlan slots : plans)
    CCCConsFields ::
        CloseCoSlotsOk sig g Zero x pre post slots plan ->
        CloseCoConsOk sig g x pre post cs plans ->
        CloseCoConsOk sig g x pre post (MkCon slots : cs) (plan : plans)

-- | Well-formedness and continuity of a 'CloseCoTarget' in context @g@.
type CloseCoTargetOk :: Sig -> List Entry -> CloseCoTarget -> Type
data CloseCoTargetOk sig g tgt where
    CCTOkCon ::
        Lookup sig d (MkCoDecl ks cs) ->
        Lookup ks (lenTys pre) (KVal TExtSize) ->
        sameLenKinds ks (appendTys pre (TSizeInfty : post)) :~: True ->
        HasKind sig g (tConApp d (appendTys pre (TSizeInfty : post))) KType ->
        HasKind sig (EType (KVal TSize) : g) (tConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) KType ->
        CloseCoConsOk sig g (lenTys post) pre post cs plans ->
        CloseCoTargetOk sig g (CCTCon d pre post plans)
    CCTOkDelay ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g fn (KFun mf (KVal TSize) KType) ->
        CloseCoTargetOk sig g (CCTDelay mf fn)
    CCTOkArr ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a KType ->
        CloseCoTargetOk sig g tgt ->
        CloseCoTargetOk sig g (CCTArr tm mf mp a tgt)

-- | Targets where @ECloseCo tgt v@ is a value when @v@ is a value.
type IsCloseCoVal :: CloseCoTarget -> Type
data IsCloseCoVal tgt where
    ICCVDelay :: IsCloseCoVal (CCTDelay mf fn)
    ICCVArr :: IsCloseCoVal (CCTArr tm mf mp a tgt)

-- | Shifting preserves 'IsCloseCoVal'.
shiftIsCloseCoVal :: foreach (c :: Nat) -> IsCloseCoVal tgt -> IsCloseCoVal (shiftCloseCoTarget c tgt)
shiftIsCloseCoVal _ ICCVDelay = ICCVDelay
shiftIsCloseCoVal _ ICCVArr = ICCVArr

-- | Substitution preserves 'IsCloseCoVal'.
substIsCloseCoVal :: foreach (c :: Nat) (s :: Repl) -> IsCloseCoVal tgt -> IsCloseCoVal (substCloseCoTarget c s tgt)
substIsCloseCoVal _ _ ICCVDelay = ICCVDelay
substIsCloseCoVal _ _ ICCVArr = ICCVArr

-- | Witness that a type is a size ordering predicate ('TSizeLt' or 'TSizeLe').
type IsSizeOrdPred :: Ty -> Type
data IsSizeOrdPred p where
    ISOPLt :: IsSizeOrdPred (TSizeLt s i j)
    ISOPLe :: IsSizeOrdPred (TSizeLe s i j)

-- | Decide whether a type is a size ordering predicate.
isSizeOrdPredDec :: foreach (p :: Ty) -> Maybe (IsSizeOrdPred p)
isSizeOrdPredDec (TSizeLt _ _ _) = Just ISOPLt
isSizeOrdPredDec (TSizeLe _ _ _) = Just ISOPLe
isSizeOrdPredDec _ = Nothing

-- | Shifting preserves 'IsSizeOrdPred'.
isSizeOrdPredShift :: forall (c :: Nat) p. IsSizeOrdPred p -> IsSizeOrdPred (shiftTy c p)
isSizeOrdPredShift ISOPLt = ISOPLt
isSizeOrdPredShift ISOPLe = ISOPLe

-- | Substitution preserves 'IsSizeOrdPred'.
isSizeOrdPredSubst :: forall (c :: Nat) (s :: Repl) p. IsSizeOrdPred p -> IsSizeOrdPred (substTy c s p)
isSizeOrdPredSubst ISOPLt = ISOPLt
isSizeOrdPredSubst ISOPLe = ISOPLe

{- | Directed zero-bit size ordering judgment matching GHC's 27 wired-in
@size*#@ ordering combinators (no symmetry rule).
-}
type SizeOrdHas :: Sig -> List Entry -> SizeOrdEv -> Ty -> Type
data SizeOrdHas sig g ev p where
    SO_Var :: LookupEntry g x (ESizeOrd p) -> SizeOrdHas sig g (SOrdVar x) p
    SO_CastLt ::
        SizeOrdHas sig g ev (TSizeLt s i1 j1) ->
        CoHas sig g c1 i1 i2 ->
        CoHas sig g c2 j1 j2 ->
        HasKind sig g i2 (KVal TSize) ->
        HasKind sig g j2 (sizeSortKind s) ->
        SizeOrdHas sig g (SOrdCast ev c1 c2) (TSizeLt s i2 j2)
    SO_CastLe ::
        SizeOrdHas sig g ev (TSizeLe s i1 j1) ->
        CoHas sig g c1 i1 i2 ->
        CoHas sig g c2 j1 j2 ->
        HasKind sig g i2 (sizeSortKind s) ->
        HasKind sig g j2 (sizeSortKind s) ->
        SizeOrdHas sig g (SOrdCast ev c1 c2) (TSizeLe s i2 j2)
    SO_ReflLe :: HasKind sig g i (sizeSortKind s) -> SizeOrdHas sig g (SOrdReflLe s i) (TSizeLe s i i)
    SO_ZeroLe :: HasKind sig g i (KVal TSize) -> SizeOrdHas sig g (SOrdZeroLe i) (TSizeLe SortSize TSize0 i)
    SO_UpLt :: HasKind sig g i (KVal TSize) -> SizeOrdHas sig g (SOrdUpLt i) (TSizeLt SortSize i (TSizeUp i))
    SO_TransLe ::
        SizeOrdHas sig g e1 (TSizeLe s i j) ->
        SizeOrdHas sig g e2 (TSizeLe s j m) ->
        SizeOrdHas sig g (SOrdTransLe s e1 e2) (TSizeLe s i m)
    SO_TransLt ::
        SizeOrdHas sig g e1 (TSizeLt SortSize i j) ->
        SizeOrdHas sig g e2 (TSizeLt s j m) ->
        SizeOrdHas sig g (SOrdTransLt s e1 e2) (TSizeLt s i m)
    SO_TransLtLe ::
        SizeOrdHas sig g e1 (TSizeLt s i j) ->
        SizeOrdHas sig g e2 (TSizeLe s j m) ->
        SizeOrdHas sig g (SOrdTransLtLe s e1 e2) (TSizeLt s i m)
    SO_TransLeLt ::
        SizeOrdHas sig g e1 (TSizeLe SortSize i j) ->
        SizeOrdHas sig g e2 (TSizeLt s j m) ->
        SizeOrdHas sig g (SOrdTransLeLt s e1 e2) (TSizeLt s i m)
    SO_LtToLe :: SizeOrdHas sig g e (TSizeLt SortSize i j) -> SizeOrdHas sig g (SOrdLtToLe e) (TSizeLe SortSize i j)
    SO_UpMonoLe ::
        SizeOrdHas sig g e (TSizeLe SortSize i j) ->
        SizeOrdHas sig g (SOrdUpMonoLe e) (TSizeLe SortSize (TSizeUp i) (TSizeUp j))
    SO_UpMonoLt ::
        SizeOrdHas sig g e (TSizeLt SortSize i j) ->
        SizeOrdHas sig g (SOrdUpMonoLt e) (TSizeLt SortSize (TSizeUp i) (TSizeUp j))
    SO_LtUp :: SizeOrdHas sig g e (TSizeLt SortSize i (TSizeUp j)) -> SizeOrdHas sig g (SOrdLtUp e) (TSizeLe SortSize i j)
    SO_UpLe :: SizeOrdHas sig g e (TSizeLe SortSize (TSizeUp i) j) -> SizeOrdHas sig g (SOrdUpLe e) (TSizeLt SortSize i j)
    SO_MaxL ::
        HasKind sig g i (KVal TSize) ->
        HasKind sig g j (KVal TSize) ->
        SizeOrdHas sig g (SOrdMaxL i j) (TSizeLe SortSize i (TSizeMax i j))
    SO_MaxR ::
        HasKind sig g i (KVal TSize) ->
        HasKind sig g j (KVal TSize) ->
        SizeOrdHas sig g (SOrdMaxR i j) (TSizeLe SortSize j (TSizeMax i j))
    SO_MaxLubLe ::
        SizeOrdHas sig g e1 (TSizeLe SortSize i m) ->
        SizeOrdHas sig g e2 (TSizeLe SortSize j m) ->
        SizeOrdHas sig g (SOrdMaxLubLe e1 e2) (TSizeLe SortSize (TSizeMax i j) m)
    SO_MaxLubLt ::
        SizeOrdHas sig g e1 (TSizeLt s i m) ->
        SizeOrdHas sig g e2 (TSizeLt s j m) ->
        SizeOrdHas sig g (SOrdMaxLubLt s e1 e2) (TSizeLt s (TSizeMax i j) m)
    SO_FinInf :: HasKind sig g i (KVal TSize) -> SizeOrdHas sig g (SOrdFinInf i) (TSizeLt SortExtSize i TSizeInfty)
    SO_LeInf :: HasKind sig g x (KVal TExtSize) -> SizeOrdHas sig g (SOrdLeInf x) (TSizeLe SortExtSize x TSizeInfty)
    SO_ExtZeroLe :: HasKind sig g x (KVal TExtSize) -> SizeOrdHas sig g (SOrdExtZeroLe x) (TSizeLe SortExtSize (TSizeFin TSize0) x)
    SO_FinMonoLe ::
        SizeOrdHas sig g e (TSizeLe SortSize i j) ->
        SizeOrdHas sig g (SOrdFinMonoLe e) (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j))
    SO_FinUnpackLe ::
        SizeOrdHas sig g e (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j)) ->
        SizeOrdHas sig g (SOrdFinUnpackLe e) (TSizeLe SortSize i j)
    SO_FinLt ::
        SizeOrdHas sig g e (TSizeLt SortSize i j) ->
        SizeOrdHas sig g (SOrdFinLt e) (TSizeLt SortExtSize i (TSizeFin j))
    SO_FinUnpackLt ::
        SizeOrdHas sig g e (TSizeLt SortExtSize i (TSizeFin j)) ->
        SizeOrdHas sig g (SOrdFinUnpackLt e) (TSizeLt SortSize i j)
    SO_ExtLtToLe ::
        SizeOrdHas sig g e (TSizeLt SortExtSize i x) ->
        SizeOrdHas sig g (SOrdExtLtToLe e) (TSizeLe SortExtSize (TSizeFin i) x)
    SO_ExtUpLe ::
        SizeOrdHas sig g e (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x) ->
        SizeOrdHas sig g (SOrdExtUpLe e) (TSizeLt SortExtSize i x)
    SO_ExtLtToUpLe ::
        SizeOrdHas sig g e (TSizeLt SortExtSize i x) ->
        SizeOrdHas sig g (SOrdExtLtToUpLe e) (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x)
    SO_ExtMaxLubLe ::
        SizeOrdHas sig g e1 (TSizeLe SortExtSize (TSizeFin i) x) ->
        SizeOrdHas sig g e2 (TSizeLe SortExtSize (TSizeFin j) x) ->
        SizeOrdHas sig g (SOrdExtMaxLubLe e1 e2) (TSizeLe SortExtSize (TSizeFin (TSizeMax i j)) x)

-- | Directed zero-bit size subtyping judgment (@SizeSub# a b@, no symmetry rule).
type SizeSubHas :: Sig -> List Entry -> SizeSubEv -> Ty -> Ty -> Type
data SizeSubHas sig g sc a b where
    SSubVarEv :: LookupEntry g x (ESizeSub a b) -> SizeSubHas sig g (SSubVar x) a b
    SSubCast ::
        SizeSubHas sig g sc a1 b1 ->
        CoHas sig g co (TSizeSub a1 b1) (TSizeSub a2 b2) ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        HasKind sig g b2 KType ->
        SizeSubHas sig g (SubCast sc co) a2 b2
    SSubRefl :: HasKind sig g a KType -> SizeSubHas sig g (SubRefl a) a a
    SSubTrans ::
        SizeSubHas sig g s1 a b ->
        SizeSubHas sig g s2 b c ->
        SizeSubHas sig g (SubTrans s1 s2) a c
    SSubFun ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a1 KType ->
        HasKind sig g a2 KType ->
        HasKind sig g b1 KType ->
        HasKind sig g b2 KType ->
        SizeSubHas sig g s1 a2 a1 ->
        SizeSubHas sig g s2 b1 b2 ->
        SizeSubHas
            sig
            g
            (SubFun tm mf mp s1 s2)
            (TArr tm mf mp TypeHeadLifted TypeHeadLifted a1 b1)
            (TArr tm mf mp TypeHeadLifted TypeHeadLifted a2 b2)
    SSubDelay ::
        HasKind sig g mf1 (KVal TMatchability) ->
        HasKind sig g mf2 (KVal TMatchability) ->
        HasKind sig g i (sizeSortKind s) ->
        HasKind sig g k (sizeSortKind s) ->
        HasKind sig g f (KFun mf1 (KVal TSize) KType) ->
        HasKind sig g h (KFun mf2 (KVal TSize) KType) ->
        SizeOrdHas sig g le (TSizeLe s k i) ->
        SizeSubHas
            sig
            (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KVal TSize) : g)
            pw
            (TApp (shiftTy Zero (shiftTy Zero f)) (TVar (Succ Zero)))
            (TApp (shiftTy Zero (shiftTy Zero h)) (TVar (Succ Zero))) ->
        SizeSubHas sig g (SubDelay s i k f h le pw) (TDelayed s mf1 i f) (TDelayed s mf2 k h)
    SSubCov ::
        Lookup sig d (MkDecl ks cs) ->
        Lookup ks (lenTys pre) (sizeSortKind s) ->
        sameLenKinds ks (appendTys pre (i : post)) :~: True ->
        HasKind sig g (tConApp d (appendTys pre (i : post))) KType ->
        HasKind sig g (tConApp d (appendTys pre (j : post))) KType ->
        HasKind sig g i (sizeSortKind s) ->
        HasKind sig g j (sizeSortKind s) ->
        PolarCons sig (lenTys post) s VarCov cs ->
        SizeOrdHas sig g ev (TSizeLe s i j) ->
        SizeSubHas sig g (SubCov s d pre post i j ev) (tConApp d (appendTys pre (i : post))) (tConApp d (appendTys pre (j : post)))
    SSubContra ::
        Lookup sig d (MkCoDecl ks cs) ->
        Lookup ks (lenTys pre) (sizeSortKind s) ->
        sameLenKinds ks (appendTys pre (i : post)) :~: True ->
        HasKind sig g (tConApp d (appendTys pre (i : post))) KType ->
        HasKind sig g (tConApp d (appendTys pre (j : post))) KType ->
        HasKind sig g i (sizeSortKind s) ->
        HasKind sig g j (sizeSortKind s) ->
        PolarCons sig (lenTys post) s VarContra cs ->
        SizeOrdHas sig g ev (TSizeLe s j i) ->
        SizeSubHas sig g (SubContra s d pre post i j ev) (tConApp d (appendTys pre (i : post))) (tConApp d (appendTys pre (j : post)))

{- Note [Congruence into calls]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core rewrites an argument of a call in a type with a coercion, for
example @T:plus co <m>@ with @co : n ~ Z@ from a GADT match. The coercion
'CoCall' @f cos@ relates the call of @f@ at the canonical expressions of
the left types of @cos@ to the call at their right types ('CCall'). It is
Pico's application congruence (@Co_AppRel@, @Co_AppIrrel@, section 5.8)
iterated over the arguments, with a reflexive function. 'CCase' checks
Pico's case congruence (Figure 5.8, page 108). 'CCaseR' extends it to
retained matches and checks each saved refinement. Both rules check the
two complete case terms in the relevant context. GHC Core has no
case-congruence coercion constructor. General congruence under
expression binders remains separate.
-}

{- Note [Omitted alternatives]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core omits the alternatives of a match that the equations of a GADT
make impossible. The kernel types such an alternative with 'EAbsurd':
@EAbsurd r co@ has the type @r@ when @co@ relates two types with distinct
outer heads ('Apart'): distinct promoted constructors ('ApartPro'),
distinct type constructors ('ApartCon'), or distinct type-former heads
('ApartHead'). A closed 'EAbsurd' is not well typed: by nominal
consistency, a closed nominal coercion relates two 'ParNom'-joinable
types, and 'ParNom' keeps every outer head (including newtypes). So
'EAbsurd' needs no step. NOTES.md has the argument.
-}

{- Note [Rigid application heads]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Inverse application at nominal role requires both heads to be matchable.
An algebraic type constructor spine or a head with a matchable arrow kind
satisfies this condition. Apartness needs the stronger rigid-spine condition
because the type constructor of an abstract matchable head is unknown.
-}

{- Note [Literal term-arrow matchability]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Ordinary and type lambdas introduce unmatchable arrows. Application consumes
either literal flag. Nominal and representational congruence copy one flag
to both endpoints. GHC checks the metadata coercion at nominal role in both
cases. The existential rule requires an unmatchable scoped forall. Retained
term binders use 'TPi' and have their own visibility rules.
-}

-- | Evidence that nominal application equality can be projected at two heads.
type MatchHeads :: Sig -> List Entry -> Ty -> Ty -> Type
data MatchHeads sig g f1 f2 where
    MHsRigid :: RigidHead f1 -> RigidHead f2 -> MatchHeads sig g f1 f2
    MHsSameKind ::
        HasKind sig g f1 (KFun (TTm (EMatch Matchable)) k1 k2) ->
        HasKind sig g f2 (KFun (TTm (EMatch Matchable)) k1 k2) ->
        MatchHeads sig g f1 f2

-- | A bare or partially applied algebraic type constructor.
type RigidHead :: Ty -> Type
data RigidHead f where
    RigidCon :: RigidHead (TCon d)
    RigidApp :: RigidHead f -> RigidHead (TApp f a)

-- | Decide whether an application head is a type constructor spine.
rigidHead :: foreach (f :: Ty) -> Maybe (RigidHead f)
rigidHead (TCon _) = Just RigidCon
rigidHead (TApp f _) = case rigidHead f of
    Just h -> Just (RigidApp h)
    Nothing -> Nothing
rigidHead _ = Nothing

-- | The outer head tag of a type with a rigid outer form.
type TyHead :: Ty -> Nat -> Type
data TyHead t h where
    THArr :: TyHead (TArr tm mf mp h1 h2 a b) Zero
    THAll :: TyHead (TAll tm mf k b) (Succ Zero)
    THPi :: TyHead (TPi tm vis mp a b) (retHeadTag vis)
    THCoArr :: TyHead (TCoArr k1 k2 t1 t2 b) (Succ (Succ (Succ Zero)))
    THCoArrR :: TyHead (TCoArrR t1 t2 b) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
    THCon :: TyHead (TCon d) (Succ (Succ (Succ (Succ Zero))))
    THPro :: TyHead (TPro d i ts fs) (Succ (Succ (Succ (Succ (Succ Zero)))))
    THApp :: RigidHead f -> TyHead (TApp f a) (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
    THMatchability :: TyHead TMatchability (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
    THPrim :: TyHead (TPrim p) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
    THExists :: TyHead (TExists flag k b) (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
    THMultiplicity :: TyHead TMultiplicity (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
    THMultOne :: TyHead TMultOne (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))
    THMultMany :: TyHead TMultMany (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
    THMultMul :: TyHead (TMultMul p q) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))
    THSize :: TyHead TSize (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))
    THExtSize :: TyHead TExtSize (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
    THSize0 :: TyHead TSize0 (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
    THSizeUp :: TyHead (TSizeUp i) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
    THSizeFin :: TyHead (TSizeFin i) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
    THSizeInfty :: TyHead TSizeInfty (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))
    THSizeLtFin :: TyHead (TSizeLt SortSize i j) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))
    THSizeLtExt :: TyHead (TSizeLt SortExtSize i j) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))
    THSizeLeFin :: TyHead (TSizeLe SortSize i j) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))
    THSizeLeExt :: TyHead (TSizeLe SortExtSize i j) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))
    THSizeSub :: TyHead (TSizeSub a b) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))
    THDelayedFin :: TyHead (TDelayed SortSize mf i f) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))
    THDelayedExt :: TyHead (TDelayed SortExtSize mf i f) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))
    THSizeArr :: TyHead (TSizeArr p b) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))
    THSort :: TyHead TSort (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))
    THTypeHeadType :: TyHead (TTypeHead SortType r) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))
    THTypeHeadConstraint :: TyHead (TTypeHead SortConstraint r) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))
    THLevity :: TyHead TLevity (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))
    THLevLifted :: TyHead (TLevVal LevLifted) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))
    THLevUnlifted :: TyHead (TLevVal LevUnlifted) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))
    THRuntimeRep :: TyHead TRuntimeRep (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))
    THRepBoxed :: TyHead (TRepBoxed l) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))
    THRepScalar :: TyHead (TRepScalar sr) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))))
    THRepTuple :: TyHead (TRepTuple rs) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))))
    THRepSum :: TyHead (TRepSum rs) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))))))
    THStatePrim :: TyHead (TStatePrim s) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))))))
    THUTuple :: TyHead (TUnboxedTuple rs ts) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))))))))))
    THUSum :: TyHead (TUnboxedSum rs ts) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))))))))

-- | Two types with different outer heads. See Note [Omitted alternatives].
type Apart :: Ty -> Ty -> Type
data Apart t1 t2 where
    ApartLit ::
        litType a :~: litType b ->
        Either (litLT a b :~: True) (litLT b a :~: True) ->
        Apart (TTm (ELit a)) (TTm (ELit b))
    ApartMatch :: Neq (matchFlagTag m) (matchFlagTag u) -> Apart (TTm (EMatch m)) (TTm (EMatch u))
    ApartScalarRep :: Neq (scalarRepTag r1) (scalarRepTag r2) -> Apart (TRepScalar r1) (TRepScalar r2)
    ApartArrMatch :: Neq (matchFlagTag m) (matchFlagTag u) -> Apart (TArr tm1 (TTm (EMatch m)) mp1 h1 h2 a b) (TArr tm2 (TTm (EMatch u)) mp2 h1' h2' c d)
    ApartArrMode :: Neq (termModeTag tm1) (termModeTag tm2) -> Apart (TArr tm1 mf1 mp1 h1 h2 a b) (TArr tm2 mf2 mp2 h1' h2' c d)
    ApartAllMode :: Neq (termModeTag tm1) (termModeTag tm2) -> Apart (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2)
    ApartPiMode :: Neq (termModeTag tm1) (termModeTag tm2) -> Apart (TPi tm1 v1 mp1 a1 b1) (TPi tm2 v2 mp2 a2 b2)
    ApartPro :: Neq i j -> Apart (TPro d1 i ts1 fs1) (TPro d2 j ts2 fs2)
    ApartCon :: Neq d1 d2 -> Apart (TCon d1) (TCon d2)
    ApartHead :: TyHead t1 h1 -> TyHead t2 h2 -> Neq h1 h2 -> Apart t1 t2

-- | Runtime value type @t@ with its explicit sort classifier @h = TTypeHead s rep@ and representation kinding.
type RuntimeType :: Sig -> List Entry -> Ty -> Ty -> Type
data RuntimeType sig g h t where
    RuntimeType ::
        HasKind sig g rep (KVal TRuntimeRep) ->
        HasKind sig g t (KTy KClassSort (TTypeHead s rep)) ->
        RuntimeType sig g (TTypeHead s rep) t

-- | Construct a lifted-to-lifted 'KArr' derivation.
kArrLifted ::
    HasKind sig g mf (KVal TMatchability) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g a KType ->
    HasKind sig g b KType ->
    HasKind sig g (TArr tm mf mp TypeHeadLifted TypeHeadLifted a b) KType
kArrLifted km kmp ka kb = KArr km kmp (KRepBoxed KLevVal) (KRepBoxed KLevVal) ka kb

-- | Every concrete runtime representation is well-kinded at @RuntimeRep@.
isConcreteRepKind :: IsConcreteRep r -> HasKind sig g r (KVal TRuntimeRep)
isConcreteRepKind (ICRBoxed ICLev) = KRepBoxed KLevVal
isConcreteRepKind ICRScalar = KRepScalar
isConcreteRepKind (ICRTuple crs) = KRepTuple (isConcreteRepsKind crs)
isConcreteRepKind (ICRSum crs) = KRepSum (isConcreteRepsKind crs)

-- | Every list of concrete runtime representations is well-kinded.
isConcreteRepsKind :: IsConcreteReps rs -> KRepTys sig g rs
isConcreteRepsKind ICRsNil = KRepTysNil
isConcreteRepsKind (ICRsCons cr crs) = KRepTysCons (isConcreteRepKind cr) (isConcreteRepsKind crs)

-- | Every primitive type's runtime representation is well-kinded at @RuntimeRep@.
primRepTyKind :: foreach (p :: PrimTy) -> HasKind sig g (primRepTy p) (KVal TRuntimeRep)
primRepTyKind p = isConcreteRepKind (isConcretePrimRep p)

-- | Extract the representation kinding list from 'KUTupleTys'.
kutupleRepsKind :: KUTupleTys sig g rs ts -> KRepTys sig g rs
kutupleRepsKind KUTupleTysNil = KRepTysNil
kutupleRepsKind (KUTupleTysCons kr _ rest) = KRepTysCons kr (kutupleRepsKind rest)

-- | Extract the representation kinding list from 'UTupleExprsOkM'.
utupleExprsRepsKind :: UTupleExprsOkM em sig g rs ts es -> KRepTys sig g rs
utupleExprsRepsKind UTupleNil = KRepTysNil
utupleExprsRepsKind (UTupleCons kr _ _ rest) = KRepTysCons kr (utupleExprsRepsKind rest)

-- | Extract 'KUTupleTys' from 'UTupleExprsOkM'.
utupleExprsTypes :: UTupleExprsOkM em sig g rs ts es -> KUTupleTys sig g rs ts
utupleExprsTypes UTupleNil = KUTupleTysNil
utupleExprsTypes (UTupleCons kr kt _ rest) = KUTupleTysCons kr kt (utupleExprsTypes rest)

-- | Existential wrapper for a 'RuntimeType' carrying its classifier head.
type SomeRuntimeType :: Sig -> List Entry -> Ty -> Type
data SomeRuntimeType sig g t where
    SomeRuntimeType :: RuntimeType sig g h t -> SomeRuntimeType sig g t

-- | Construct a lifted 'RuntimeType' witness.
liftedResult :: HasKind sig g t KType -> RuntimeType sig g TypeHeadLifted t
liftedResult = RuntimeType (KRepBoxed KLevVal)

-- | Construct a lifted-solo 'RuntimeType' witness.
soloResult :: HasKind sig g field KType -> RuntimeType sig g (TTypeHead SortType (TRepTuple [LiftedRepTy])) (TSolo field)
soloResult kf = RuntimeType (KRepTuple (KRepTysCons (KRepBoxed KLevVal) KRepTysNil)) (KSolo kf)

-- | Construct a primitive 'RuntimeType' witness.
primitiveResult :: foreach (p :: PrimTy) -> RuntimeType sig g (TTypeHead SortType (primRepTy p)) (TPrim p)
primitiveResult p = RuntimeType (primRepTyKind p) KPrim

-- | Extract the representation kinding derivation from a 'RuntimeType' witness.
runtimeTypeRepKind :: RuntimeType sig g (TTypeHead s rep) t -> HasKind sig g rep (KVal TRuntimeRep)
runtimeTypeRepKind (RuntimeType kr _) = kr

-- | Extract the kinding derivation from a 'RuntimeType' witness.
runtimeTypeKind :: RuntimeType sig g h t -> HasKind sig g t (KTy KClassSort h)
runtimeTypeKind (RuntimeType _ kt) = kt

-- | Element typing for an unboxed tuple 'EUTuple'.
type UTupleExprsOkM :: EvalMode -> Sig -> List Entry -> List Ty -> List Ty -> List Expr -> Type
data UTupleExprsOkM em sig g rs ts es where
    UTupleNil :: UTupleExprsOkM em sig g [] [] []
    UTupleCons ::
        HasKind sig g r (KVal TRuntimeRep) ->
        HasKind sig g t (KTy KClassSort (TTypeHead SortType r)) ->
        HasTypeM em sig g e t ->
        UTupleExprsOkM em sig g rs ts es ->
        UTupleExprsOkM em sig g (r : rs) (t : ts) (e : es)

-- | Inductive witness that two type lists have the same length.
type SameLenTys :: List Ty -> List Ty -> Type
data SameLenTys ts1 ts2 where
    SLTNil :: SameLenTys [] []
    SLTCons :: SameLenTys ts1 ts2 -> SameLenTys (t1 : ts1) (t2 : ts2)

-- | Shifting preserves equal length of type lists.
sameLenTysShift :: foreach (c :: Nat) -> SameLenTys ts1 ts2 -> SameLenTys (shiftTys c ts1) (shiftTys c ts2)
sameLenTysShift _ SLTNil = SLTNil
sameLenTysShift c (SLTCons rest) = SLTCons (sameLenTysShift c rest)

-- | Substitution preserves equal length of type lists.
sameLenTysSubst :: foreach (c :: Nat) (r :: Repl) -> SameLenTys ts1 ts2 -> SameLenTys (substTys c r ts1) (substTys c r ts2)
sameLenTysSubst _ _ SLTNil = SLTNil
sameLenTysSubst c r (SLTCons rest) = SLTCons (sameLenTysSubst c r rest)

-- | Runtime element typing for an unboxed tuple.
type UTupleExprsOk :: Sig -> List Entry -> List Ty -> List Ty -> List Expr -> Type
type UTupleExprsOk = UTupleExprsOkM Runtime

-- | Alternative typing for an unboxed sum case 'ECaseUSum'.
type USumAltsOkM :: EvalMode -> Sig -> List Entry -> List Ty -> List Ty -> Ty -> Ty -> List Expr -> Type
data USumAltsOkM em sig g rs ts hr r arms where
    USumAltsNil :: USumAltsOkM em sig g [] [] hr r []
    USumAltsCons ::
        HasTypeM em sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType rep) hr t r) ->
        USumAltsOkM em sig g rs ts hr r arms ->
        USumAltsOkM em sig g (rep : rs) (t : ts) hr r (arm : arms)

-- | Runtime alternative typing for an unboxed sum case.
type USumAltsOk :: Sig -> List Entry -> List Ty -> List Ty -> Ty -> Ty -> List Expr -> Type
type USumAltsOk = USumAltsOkM Runtime

-- | Each literal key has one branch, and all branches have the indicated type.
type LitBranchesM :: EvalMode -> Sig -> List Entry -> List PrimLit -> List Expr -> Ty -> Type
data LitBranchesM m sig g ks es t where
    LBNil :: LitBranchesM m sig g [] [] t
    LBCons :: HasTypeM m sig g e t -> LitBranchesM m sig g ks es t -> LitBranchesM m sig g (l : ks) (e : es) t

-- | Runtime literal branches.
type LitBranches :: Sig -> List Entry -> List PrimLit -> List Expr -> Ty -> Type
type LitBranches = LitBranchesM Runtime

-- | Runtime typing judgment. See Note [Evaluation mode for neutral index families].
type HasType :: Sig -> List Entry -> Expr -> Ty -> Type
type HasType = HasTypeM Runtime

-- | Mode-indexed typing judgment. See Note [Evaluation mode for neutral index families].
type HasTypeM :: EvalMode -> Sig -> List Entry -> Expr -> Ty -> Type
data HasTypeM em sig g e a where
    TyVar :: LookupEntry g x (ETerm a) -> HasTypeM em sig g (EVar x) a
    TyVarR :: LookupEntry g x (ERet a) -> HasTypeM em sig g (EVar x) a
    TyVarTR :: LookupEntry g x (ETypeR a) -> HasTypeM em sig g (EVar x) a
    TyIdxFamily ::
        Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
        KArgs sig g args ks [] ->
        HasKind sig g (substParams (revTys args) res) KType ->
        HasTypeM Irrel sig g (ETy (TFam f args)) (substParams (revTys args) res)
    TyRepIndex ::
        IsRepIndexTy t ->
        HasKind sig g t (KVal a) ->
        HasTypeM Irrel sig g (ETy t) a
    TyMatch :: HasTypeM em sig g (EMatch m) TMatchability
    TyMultOne :: HasTypeM em sig g EMultOne TMultiplicity
    TyMultMany :: HasTypeM em sig g EMultMany TMultiplicity
    TyMultMul :: HasTypeM em sig g p TMultiplicity -> HasTypeM em sig g q TMultiplicity -> HasTypeM em sig g (EMultMul p q) TMultiplicity
    TySize0 :: HasTypeM em sig g ESize0 TSize
    TySizeUp :: HasTypeM em sig g i TSize -> HasTypeM em sig g (ESizeUp i) TSize
    TySizeMax :: HasTypeM em sig g i TSize -> HasTypeM em sig g j TSize -> HasTypeM em sig g (ESizeMax i j) TSize
    TySizeFin :: HasTypeM em sig g i TSize -> HasTypeM em sig g (ESizeFin i) TExtSize
    TySizeInfty :: HasTypeM em sig g ESizeInfty TExtSize
    TyLit :: HasTypeM em sig g (ELit l) (TPrim (litType l))
    TyLam ::
        HasKind sig g mp (KVal TMultiplicity) ->
        IsConcreteRep r1 ->
        HasKind sig g a (KTy KClassSort (TTypeHead s1 r1)) ->
        HasTypeM em sig (ETerm a : g) e b ->
        FreshTy Zero b ->
        RuntimeType sig g (TTypeHead s2 r2) (lowerTy b) ->
        HasTypeM em sig g (ELam tm mp a e) (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead s1 r1) (TTypeHead s2 r2) a (lowerTy b))
    TyLamR ::
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a KType ->
        HasKind sig (ERet a : g) b KType ->
        HasTypeM em sig (ERet a : g) e b ->
        HasTypeM em sig g (ELamR tm vis mp a e) (mkRetFun tm vis mp a b)
    TyApp :: HasTypeM em sig g f (TArr tm mf mp h1 h2 a b) -> HasTypeM em sig g e a -> HasTypeM em sig g (EApp f e) b
    TyAppR :: HasTypeM em sig g f (TPi tm vis mp a b) -> HasTypeM em sig g e a -> HasTypeM em sig g (EApp f e) (instTm b e)
    TyTLam :: WfKind sig g k -> HasKind sig (EType k : g) b KType -> HasTypeM em sig (EType k : g) e b -> HasTypeM em sig g (ETLam tm k e) (TAll tm (TTm (EMatch Unmatchable)) k b)
    TyTApp :: HasTypeM em sig g e (TAll tm mf k b) -> HasKind sig g t k -> HasTypeM em sig g (ETApp e t) (instTy b t)
    TyCoLam ::
        WfResultKind sig g k1 ->
        WfResultKind sig g k2 ->
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        HasKind sig (ECoer t1 t2 : g) b KType ->
        HasTypeM em sig (ECoer t1 t2 : g) e b ->
        HasTypeM em sig g (ECoLam t1 t2 e) (TCoArr k1 k2 t1 t2 b)
    TyCoLamR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        HasKind sig (ECoerR t1 t2 : g) b KType ->
        HasTypeM em sig (ECoerR t1 t2 : g) e b ->
        HasTypeM em sig g (ECoLamR t1 t2 e) (TCoArrR t1 t2 b)
    TyPack ::
        HasKind sig g (TExists flag k b) KType ->
        HasKind sig g w k ->
        HasTypeM em sig g e (instTy b w) ->
        HasTypeM em sig g (EPack (TExists flag k b) w e) (TExists flag k b)
    TyUnpack ::
        HasKind sig g mp (KVal TMultiplicity) ->
        TypeRetKind k ->
        HasKind sig g (TExists f k b) KType ->
        HasTypeM em sig g p (TExists f k b) ->
        HasTypeM em sig (ETerm b : EType k : g) body (shiftTy Zero (shiftTy Zero r)) ->
        HasTypeM em sig g (EUnpack mp (TExists f k b) p r body) r
    TyPrivateField ::
        TypeRetKind k ->
        HasKind sig g (TExists f k b) KType ->
        HasTypeM em sig g orig (TExists f k b) ->
        HasTypeM em sig g cur (TExists f k b) ->
        StepsTo sig g orig cur ->
        HasTypeM em sig g (EPrivateField (TExists f k b) orig cur) (instTy b (THidden orig))
    -- See Note [Repeated fields at an observed witness] in DHCore.Dep.Step.
    TyObservedCase ::
        Is d ->
        Is ts ->
        HasKind sig g (TExists f k (tConApp d ts)) KType ->
        HasTypeM em sig g orig (TExists f k (tConApp d ts)) ->
        HasTypeM em sig g cur (TExists f k (tConApp d ts)) ->
        StepsTo sig g orig cur ->
        LookupAlg sig d ks cs ->
        KArgs sig (EType k : g) ts ks [] ->
        RuntimeType sig g hr r ->
        AltsOkM em sig (ETerm (tConApp d ts) : EType k : g) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) ->
        HasTypeM em sig g (EObservedCase (TExists f k (tConApp d ts)) orig cur r arms) r
    TyObservedField ::
        PackedWitness sig g terminal (TExists f k b) w ->
        HasTypeM em sig g cur (TExists f k b) ->
        HasTypeM em sig g terminal (TExists f k b) ->
        StepsTo sig g cur terminal ->
        HasTypeM em sig g (EObservedField (TExists f k b) cur terminal) (instTy b w)
    TyUnpackNested ::
        Is d ->
        Is ts ->
        HasKind sig g (TExists f k1 (TExists h k2 (tConApp d ts))) KType ->
        HasTypeM em sig g pkg (TExists f k1 (TExists h k2 (tConApp d ts))) ->
        LookupAlg sig d ks cs ->
        KArgs sig (EType k2 : EType k1 : g) ts ks [] ->
        RuntimeType sig g hr r ->
        AltsOkM em sig (EType k2 : EType k1 : g) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) ->
        HasTypeM em sig g (EUnpackNested (TExists f k1 (TExists h k2 (tConApp d ts))) pkg r arms) r
    TyUnpackCase ::
        Is d ->
        Is ts ->
        HasKind sig g (TExists f k (tConApp d ts)) KType ->
        HasTypeM em sig g pkg (TExists f k (tConApp d ts)) ->
        LookupAlg sig d ks cs ->
        KArgs sig (EType k : g) ts ks [] ->
        RuntimeType sig g hr r ->
        AltsOkM em sig (EType k : g) TMultMany arms cs ts (shiftTy Zero hr) (shiftTy Zero r) ->
        HasTypeM em sig g (EUnpackCase (TExists f k (tConApp d ts)) pkg r arms) r
    TyUnpackPack ::
        HasKind sig g mp (KVal TMultiplicity) ->
        Is r ->
        HasTypeM em sig g (EPack (TExists flag k schema) w payload) (TExists flag k schema) ->
        HasTypeM em sig (ETerm schema : EType k : g) body (shiftTy Zero (shiftTy Zero r)) ->
        HasTypeM em sig g (EUnpackPack mp (TExists flag k schema) w payload body) r
    TyCoApp :: HasTypeM em sig g f (TCoArr k1 k2 t1 t2 b) -> CoHas sig g co t1 t2 -> HasTypeM em sig g (ECoApp f co) (instCo b co)
    TyCoAppR :: HasTypeM em sig g f (TCoArrR t1 t2 b) -> RCoHas sig g co t1 t2 -> HasTypeM em sig g (ECoAppR f co) (instRCo b co)
    TyCast :: HasTypeM em sig g e t1 -> CoHas sig g co t1 t2 -> RuntimeType sig g h t2 -> HasTypeM em sig g (ECast e co) t2
    TyCastR :: HasTypeM em sig g e t1 -> RCoHas sig g rco t1 t2 -> RuntimeType sig g h t2 -> HasTypeM em sig g (ECastR e rco) t2
    TySubMult :: HasTypeM em sig g e t1 -> SubMultHas sig g sc t1 t2 -> HasTypeM em sig g (ESubMult e sc) t2
    TyCon ::
        LookupAlg sig d ks cs ->
        Lookup cs i (MkCon slots) ->
        KArgs sig g ts ks [] ->
        SlotsOkM em sig g slots xs kos es (tyArgs (revTys ts)) ->
        HasTypeM em sig g (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts)
    TyCaseMatch ::
        HasTypeM em sig g e TMatchability ->
        RuntimeType sig g hr r ->
        HasTypeM em sig g m r ->
        HasTypeM em sig g u r ->
        HasTypeM em sig g (ECaseMatch e r m u) r
    TySolo :: HasKind sig g field KType -> HasTypeM em sig g e field -> HasTypeM em sig g (ESolo e) (TSolo field)
    TyCaseSolo ::
        SoloArmMult q ->
        HasTypeM em sig g e (TSolo field) ->
        HasTypeM em sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted h field r) ->
        RuntimeType sig g h r ->
        HasTypeM em sig g (ECaseSolo e arm) r
    TyIntAdd :: HasTypeM em sig g a (TPrim PInt) -> HasTypeM em sig g b (TPrim PInt) -> HasTypeM em sig g (EIntAdd w a b) (TPrim PInt)
    TyPrimOp1 :: HasTypeM em sig g a (TPrim (primOp1ArgTy op)) -> HasTypeM em sig g (EPrimOp1 w op a) (TPrim (primOp1ResTy op))
    TyPrimOp2 ::
        HasTypeM em sig g a (TPrim (primOp2Arg1Ty op)) ->
        HasTypeM em sig g b (TPrim (primOp2Arg2Ty op)) ->
        HasTypeM em sig g (EPrimOp2 w op a b) (TPrim (primOp2ResTy op))
    TyUTuple :: UTupleExprsOkM em sig g rs ts es -> HasTypeM em sig g (EUTuple rs ts es) (TUnboxedTuple rs ts)
    TyCaseUTuple ::
        HasTypeM em sig g e (TUnboxedTuple rs ts) ->
        KUTupleTys sig g rs ts ->
        RuntimeType sig g hr r ->
        HasTypeM em sig g arm (utupleAltTy rs ts hr r) ->
        HasTypeM em sig g (ECaseUTuple e r arm) r
    TyUSum ::
        KUTupleTys sig g rs ts ->
        Lookup ts i t ->
        HasTypeM em sig g e t ->
        HasTypeM em sig g (EUSum rs ts i e) (TUnboxedSum rs ts)
    TyCaseUSum ::
        HasTypeM em sig g e (TUnboxedSum rs ts) ->
        KUTupleTys sig g rs ts ->
        RuntimeType sig g hr r ->
        USumAltsOkM em sig g rs ts hr r arms ->
        HasTypeM em sig g (ECaseUSum e r arms) r
    TyCaseLit ::
        HasTypeM em sig g e (TPrim p) ->
        RuntimeType sig g hr r ->
        validKeys p ks :~: True ->
        LitBranchesM em sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
        HasTypeM em sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
        HasTypeM em sig g (ECaseLit e r ks arms def) r
    TyCase ::
        HasKind sig g q (KVal TMultiplicity) ->
        HasTypeM em sig g e (tConApp d ts) ->
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        RuntimeType sig g hr r ->
        AltsOkM em sig g q alts cs ts hr r ->
        HasTypeM em sig g (ECase q e r alts) r
    TyCaseR ::
        HasKind sig g q (KVal TMultiplicity) ->
        HasTypeM em sig g e (tConApp d ts) ->
        HasKind sig g i (KVal (tConApp d ts)) ->
        CoHas sig g co i (reflect e) ->
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        HasKind sig g r KType ->
        AltsROkM em sig g q alts cs ts i d Zero r ->
        HasTypeM em sig g (ECaseR q i e co r alts) r
    TyLet ::
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g a KType ->
        HasTypeM em sig g e a ->
        HasTypeM em sig (ETerm a : g) b r ->
        FreshTy Zero r ->
        LetIndexOk mp b ->
        HasTypeM em sig g (ELet mp a e b) (lowerTy r)
    TyFix :: HasKind sig g a KType -> HasTypeM em sig (ETerm a : g) e (shiftTy Zero a) -> HasTypeM em sig g (EFix a e) a
    TyAbsurd :: CoHas sig g co t1 t2 -> Apart t1 t2 -> RuntimeType sig g h r -> HasTypeM em sig g (EAbsurd r co) r
    TySizeOrdLam ::
        IsSizeOrdPred p ->
        HasKind sig g p KZeroBitConstraint ->
        Is r ->
        HasKind sig g r KType ->
        HasTypeM em sig (ESizeOrd p : g) e (shiftTy Zero r) ->
        HasTypeM em sig g (ESizeOrdLam p e) (TSizeArr p r)
    TySizeSubLam ::
        HasKind sig g a KType ->
        HasKind sig g b KType ->
        Is r ->
        HasKind sig g r KType ->
        HasTypeM em sig (ESizeSub a b : g) e (shiftTy Zero r) ->
        HasTypeM em sig g (ESizeSubLam a b e) (TSizeArr (TSizeSub a b) r)
    TySizeOrdApp ::
        HasTypeM em sig g f (TSizeArr p r) ->
        SizeOrdHas sig g ev p ->
        HasTypeM em sig g (ESizeOrdApp f ev) r
    TySizeSubApp ::
        HasTypeM em sig g f (TSizeArr (TSizeSub a b) r) ->
        SizeSubHas sig g sc a b ->
        HasTypeM em sig g (ESizeSubApp f sc) r
    TyDelay ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g i (sizeSortKind s) ->
        HasKind sig g f (KFun mf (KVal TSize) KType) ->
        HasTypeM em sig g body (TAll tm mfa (KVal TSize) (TSizeArr (TSizeLt s (TVar Zero) (shiftTy Zero i)) (TApp (shiftTy Zero f) (TVar Zero)))) ->
        HasTypeM em sig g (EDelay s i f body) (TDelayed s mf i f)
    TyForce ::
        HasTypeM em sig g d (TDelayed s mf i f) ->
        HasKind sig g j (KVal TSize) ->
        SizeOrdHas sig g ev (TSizeLt s j i) ->
        HasTypeM em sig g (EForce j ev d) (TApp f j)
    TyCoerceSize ::
        HasTypeM em sig g e a ->
        SizeSubHas sig g sc a b ->
        HasTypeM em sig g (ECoerceSize e sc) b
    TyCloseCo ::
        CloseCoTargetOk sig g tgt ->
        HasTypeM em sig (EType (KVal TSize) : g) body (closeCoBodyTy tgt) ->
        HasTypeM em sig g (ECloseCo tgt body) (closeCoInftyTy tgt)

-- | The branch binds its field at multiplicity One or Many.
data SoloArmMult (q :: Ty) where
    SoloOne :: SoloArmMult TMultOne
    SoloMany :: SoloArmMult TMultMany

-- | Shifting leaves the branch multiplicity fixed.
soloArmMultShift :: foreach (c :: Nat) -> SoloArmMult q -> shiftTy c q :~: q
soloArmMultShift _ SoloOne = Refl
soloArmMultShift _ SoloMany = Refl

-- | Substitution leaves the branch multiplicity fixed.
soloArmMultSubst :: foreach (c :: Nat) (r :: Repl) -> SoloArmMult q -> substTy c r q :~: q
soloArmMultSubst _ _ SoloOne = Refl
soloArmMultSubst _ _ SoloMany = Refl

-- | Transport an expression at an erased index kind to the target index type.
castIndex ::
    WfKind sig g (KTy (KClassVal h) b) ->
    HasTypeM m sig g e a ->
    CoHas sig g co a b ->
    HasTypeM m sig g (ECast e co) b
castIndex (WfKTy kr kb) de dc = TyCast de dc (RuntimeType kr kb)

{- | Telescope-scoped check that each field slot's alternative multiplicity
matches the product of the scrutinee multiplicity @q@ and the instantiated
field multiplicity (matching @GHC.Core.Lint.checkCaseLinearity@).
-}
type SlotMultsOk :: Ty -> List Slot -> List Arg -> List Ty -> Type
data SlotMultsOk q slots env pis where
    SlotMultsNil :: SlotMultsOk q [] env []
    SlotMultsEx ::
        SlotMultsOk (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) pis ->
        SlotMultsOk q (SEx k : slots) env pis
    SlotMultsEq ::
        SlotMultsOk (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) pis ->
        SlotMultsOk q (SEq k1 k2 (MkEqn l rt) : slots) env pis
    SlotMultsEqR ::
        SlotMultsOk (shiftTy Zero q) slots (shiftArgs Zero env) pis ->
        SlotMultsOk q (SEqR (MkEqn l rt) : slots) env pis
    SlotMultsPrim ::
        SlotMultsOk q slots env pis ->
        SlotMultsOk q (SPrimField p : slots) env pis
    SlotMultsSizeOrd ::
        SlotMultsOk q slots env pis ->
        SlotMultsOk q (SSizeOrd rel s l rt : slots) env pis
    SlotMultsField ::
        MultProd q (substParamsD Zero env fieldPi) altPi ->
        SlotMultsOk (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) pis ->
        SlotMultsOk q (SField fieldPi f : slots) env (altPi : pis)

{- | Telescope-scoped check for the field multiplicities of a retained-match
alternative ('ECaseR'), where all constructor slots are fields ('FieldsOf').
-}
type FieldMultsOk :: Ty -> List Ty -> List Arg -> List Ty -> Type
data FieldMultsOk q mpis env pis where
    FieldMultsNil :: FieldMultsOk q [] env []
    FieldMultsCons ::
        MultProd q (substParamsD Zero env fieldPi) altPi ->
        FieldMultsOk (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) pis ->
        FieldMultsOk q (fieldPi : mpis) env (altPi : pis)

{- | The alternatives of an ordinary match: one for each constructor, as a
function of its telescope ('galtTyH') with field multiplicities satisfying
'SlotMultsOk' and result classifier @hr@.
-}
type AltsOkM :: EvalMode -> Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Ty -> Type
data AltsOkM m sig g q alts cs ts hr r where
    AltsNil :: AltsOkM m sig g q [] [] ts hr r
    AltsCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        HasTypeM m sig g alt (galtTyH slots pis (tyArgs (revTys ts)) hr r) ->
        AltsOkM m sig g q alts cs ts hr r ->
        AltsOkM m sig g q (alt : alts) (MkCon slots : cs) ts hr r

-- | Runtime match alternatives.
type AltsOk :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Ty -> Type
type AltsOk = AltsOkM Runtime

{- | The alternatives of a retained match on the index @i@ of datatype @d@
applied to @ts@, from constructor @j@ on. See Note [Retained matches].
-}
type AltsROkM :: EvalMode -> Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data AltsROkM m sig g q alts cs ts i d j r where
    AltsRNil :: AltsROkM m sig g q [] [] ts i d j r
    AltsRCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        HasTypeM m sig g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        AltsROkM m sig g q alts cs ts i d (Succ j) r ->
        AltsROkM m sig g q (alt : alts) (MkCon slots : cs) ts i d j r
    AltsRConsGadt ::
        NonVanillaRetSlots slots ->
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        HasTypeM m sig g alt (galtRTy slots pis (tyArgs (revTys ts)) i d j ts (slotOrder slots) r [] [] []) ->
        AltsROkM m sig g q alts cs ts i d (Succ j) r ->
        AltsROkM m sig g q (alt : alts) (MkCon slots : cs) ts i d j r

-- | Runtime retained-match alternatives.
type AltsROk :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
type AltsROk = AltsROkM Runtime

-- | The number of entries in a context.
lenCtx :: List Entry -> Nat
lenCtx [] = Zero
lenCtx (_ : g) = Succ (lenCtx g)

{- | Build a parameter telescope context by consing each parameter kind in
source order (so the last parameter is at index 0).
-}
paramCtxAcc :: List Entry -> List Kind -> List Entry
paramCtxAcc ps [] = ps
paramCtxAcc ps (k : ks) = paramCtxAcc (EType k : ps) ks

{- | The context of the parameters of a declaration: parameter kinds are
consed in source order, matching standard de Bruijn telescope scoping.
-}
paramCtx :: List Kind -> List Entry
paramCtx ks = paramCtxAcc [] ks

{- | The kind of the type at an entry: a type variable entry gives its kind,
a relevant type variable, retained term, or ordinary term entry of type @a@
gives @KTy a@, and a coercion entry gives 'KType'.
-}
entryKind :: Entry -> Kind
entryKind (EType k) = k
entryKind (ETypeR a) = kVal a
entryKind (ETerm a) = kVal a
entryKind (ERet a) = kVal a
entryKind (ECoer _ _) = KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
entryKind (ECoerR _ _) = KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
entryKind (ESizeOrd _) = KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
entryKind (ESizeSub _ _) = KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))

-- | The kinds of the entries of a context. See 'entryKind'.
entryKinds :: List Entry -> List Kind
entryKinds [] = []
entryKinds (en : ps) = entryKind en : entryKinds ps

{- | Each kind of a parameter telescope is well formed and scoped in the
earlier parameters.
-}
type WfKinds :: Sig -> List Entry -> List Kind -> Type
data WfKinds sig ps ks where
    WfKindsNil :: WfKinds sig ps []
    WfKindsCons ::
        WfKind sig ps k ->
        I.ImageK (I.Bounds Zero (lenCtx ps)) k ->
        WfKinds sig (EType k : ps) ks ->
        WfKinds sig ps (k : ks)

{- | @WfSlots sig ps slots@: each slot is well formed and scoped in @ps@. An
'SEx', 'SEq', or 'SField' slot conses its entry onto @ps@ (standard de Bruijn
telescope order), so a slot type mentions only the parameters and the
'SEx'/'SEq'/'SField' slots before it (Note [Constructor telescopes] in
"DHCore.Dep.Sig"). 'SEqR' and 'SPrimField' do not extend @ps@.
-}
type WfSlots :: Sig -> List Entry -> List Slot -> Type
data WfSlots sig ps slots where
    WfSlotsNil :: WfSlots sig ps []
    WfSlotsEx ::
        WfKind sig ps k ->
        I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k ->
        WfSlots sig (EType k : ps) slots ->
        WfSlots sig ps (SEx k : slots)
    WfSlotsEq ::
        WfResultKind sig ps k1 ->
        WfResultKind sig ps k2 ->
        HasKind sig ps l k1 ->
        HasKind sig ps rt k2 ->
        I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k1 ->
        I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k2 ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) rt ->
        WfSlots sig (ECoer l rt : ps) slots ->
        WfSlots sig ps (SEq k1 k2 (MkEqn l rt) : slots)
    WfSlotsEqR ::
        HasKind sig ps l KType ->
        HasKind sig ps rt KType ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) rt ->
        WfSlots sig ps slots ->
        WfSlots sig ps (SEqR (MkEqn l rt) : slots)
    WfSlotsPrim :: WfSlots sig ps slots -> WfSlots sig ps (SPrimField p : slots)
    WfSlotsSizeOrd ::
        HasKind sig ps l (sizeOrdLeftKind rel s) ->
        HasKind sig ps rt (sizeSortKind s) ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) rt ->
        WfSlots sig ps slots ->
        WfSlots sig ps (SSizeOrd rel s l rt : slots)
    WfSlotsField ::
        HasKind sig ps mp (KVal TMultiplicity) ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) mp ->
        HasKind sig ps f KType ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
        WfSlots sig (ERet f : ps) slots ->
        WfSlots sig ps (SField mp f : slots)

{- | A constructor is well formed for the parameter kinds @ks@: its
telescope is well formed in the parameters. See Note [Constructor
telescopes] in "DHCore.Dep.Sig".
-}
type WfCon :: Sig -> List Kind -> Con -> Type
data WfCon sig ks con where
    WfCon ::
        WfSlots sig (paramCtx ks) slots ->
        WfCon sig ks (MkCon slots)

-- | Each constructor is well formed for the parameter kinds @ks@.
type WfCons :: Sig -> List Kind -> List Con -> Type
data WfCons sig ks cs where
    WfConsNil :: WfCons sig ks []
    WfConsCons :: WfCon sig ks con -> WfCons sig ks cs -> WfCons sig ks (con : cs)

{- Note [Newtype declarations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A newtype declaration @MkNewDecl ks rep@ introduces a type constructor of
parameter kinds @ks@ and representation type @rep@. Unlike an algebraic
datatype ('MkDecl'), it has no runtime constructors: 'TyCon', 'TyCase',
'TyCaseR', 'CFieldR', 'RCField' and 'KPro' all require 'MkDecl'.

Well-formedness ('WfNew') checks that each parameter kind is well formed
and scoped, that @rep@ has kind 'KType' in @paramCtx ks@, and that @rep@ is
scoped in @paramCtx ks@ ('ScopedTy'). Recursive newtypes are well formed
because @rep@ is checked against the whole signature @sig@.
-}

{- | A newtype declaration is well formed for the parameter kinds @ks@. See
Note [Newtype declarations].
-}
type WfNew :: Sig -> List Kind -> Ty -> Type
data WfNew sig ks rep where
    WfNew ::
        WfKinds sig [] ks ->
        HasKind sig (paramCtx ks) rep KType ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx ks))) rep ->
        WfNew sig ks rep

-- | Ordinary families check their rows. A neutral family checks its linked header.
type FamilyFormation :: List Kind -> FamilyMode -> List FamilyRule -> Type
data FamilyFormation ks mode rules where
    OrdinaryFamilyFormation :: consistentRules mode rules :~: True -> FamilyFormation ks mode rules
    RegisteredFamilyFormation ::
        linkedParameters reference :~: ks ->
        FamilyFormation ks (RegisteredNeutral reference) []

{- | Each declaration is well formed: each datatype checks its parameter
kinds and its constructors with its parameters as type variables, and each
newtype checks its parameter kinds and representation type.
-}
type WfDecls :: Sig -> List Decl -> Type
data WfDecls sig ds where
    WfDeclsFamily :: WfKinds sig [] ks -> FamilyFormation ks mode rules -> WfFamilyRules sig ks rules -> WfDecls sig ds -> WfDecls sig (MkFamilyDecl ks mode rules : ds)
    WfDeclsIdxFamily ::
        WfKinds sig [] ks ->
        HasKind sig (paramCtx ks) res KType ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx ks))) res ->
        FamilyFormation ks mode rules ->
        WfIdxFamilyRules sig ks res rules ->
        WfDecls sig ds ->
        WfDecls sig (MkIdxFamilyDecl ks res mode rules : ds)
    WfDeclsNil :: WfDecls sig []
    WfDeclsCons :: WfKinds sig [] ks -> WfCons sig ks cs -> WfDecls sig ds -> WfDecls sig (MkDecl ks cs : ds)
    WfDeclsCoCons :: WfKinds sig [] ks -> WfCons sig ks cs -> WfDecls sig ds -> WfDecls sig (MkCoDecl ks cs : ds)
    WfDeclsNew :: WfNew sig ks rep -> WfDecls sig ds -> WfDecls sig (MkNewDecl ks rep : ds)

-- | A well-formed signature.
type WfSig :: Sig -> Type
type WfSig sig = WfDecls sig sig

-- | Every branch scopes and kinds its captures and checks both endpoints.
type WfFamilyRules :: Sig -> List Kind -> List FamilyRule -> Type
data WfFamilyRules sig ks rules where
    WfRulesNil :: WfFamilyRules sig ks []
    WfRulesCons ::
        WfKinds sig [] binds ->
        nextVar Zero ps :~: lenCtx (paramCtx binds) ->
        KArgs sig (paramCtx binds) (patternArgs Zero ps) ks [] ->
        HasKind sig (paramCtx binds) rhs KType ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx binds))) rhs ->
        WfFamilyRules sig ks rs ->
        WfFamilyRules sig ks (MkFamilyRule binds ps rhs : rs)

-- | Every branch of an index-valued family checks its RHS at the instantiated index kind.
type WfIdxFamilyRules :: Sig -> List Kind -> Ty -> List FamilyRule -> Type
data WfIdxFamilyRules sig ks res rules where
    WfIdxRulesNil :: WfIdxFamilyRules sig ks res []
    WfIdxRulesCons ::
        WfKinds sig [] binds ->
        nextVar Zero ps :~: lenCtx (paramCtx binds) ->
        KArgs sig (paramCtx binds) (patternArgs Zero ps) ks [] ->
        HasKind sig (paramCtx binds) rhs (KVal (substParams (revTys (patternArgs Zero ps)) res)) ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx binds))) rhs ->
        WfIdxFamilyRules sig ks res rs ->
        WfIdxFamilyRules sig ks res (MkFamilyRule binds ps rhs : rs)

-- | Two kinds have the same outer constructor and stratification tag.
type SameKindTag :: Kind -> Kind -> Type
data SameKindTag k1 k2 where
    SKTypeHead :: SameKindTag (KTy KClassSort h1) (KTy KClassSort h2)
    SKTy :: SameKindTag (KTy (KClassVal h1) a1) (KTy (KClassVal h2) a2)
    SKFun :: SameKindTag (KFun m1 k1a k1b) (KFun m2 k2a k2b)
    SKCoFun :: SameKindTag (KCoFun t1 s1 k1) (KCoFun t2 s2 k2)

-- | Decide whether two kinds share the same outer constructor and stratification tag.
sameKindTagDec :: foreach (k1 :: Kind) (k2 :: Kind) -> Maybe (SameKindTag k1 k2)
sameKindTagDec (KTy KClassSort _) (KTy KClassSort _) = Just SKTypeHead
sameKindTagDec (KTy (KClassVal _) _) (KTy (KClassVal _) _) = Just SKTy
sameKindTagDec (KFun _ _ _) (KFun _ _ _) = Just SKFun
sameKindTagDec (KCoFun _ _ _) (KCoFun _ _ _) = Just SKCoFun
sameKindTagDec _ _ = Nothing

-- | Every kind shares its own outer constructor.
sameKindTagRefl :: foreach (k :: Kind) -> SameKindTag k k
sameKindTagRefl (KTy KClassSort _) = SKTypeHead
sameKindTagRefl (KTy (KClassVal _) _) = SKTy
sameKindTagRefl (KFun _ _ _) = SKFun
sameKindTagRefl (KCoFun _ _ _) = SKCoFun

-- | Shifting preserves 'TypeRetKind'.
typeRetKindShift :: foreach (c :: Nat) (k :: Kind) -> TypeRetKind k -> TypeRetKind (shiftKind c k)
typeRetKindShift _ (KTy KClassSort _) TRKType = TRKType
typeRetKindShift _ (KFun _ _ _) TRKFun = TRKFun
typeRetKindShift _ (KCoFun _ _ _) TRKCoFun = TRKCoFun

-- | Substitution preserves 'TypeRetKind'.
typeRetKindSubst :: foreach (c :: Nat) (s :: Repl) (k :: Kind) -> TypeRetKind k -> TypeRetKind (substKind c s k)
typeRetKindSubst _ _ (KTy KClassSort _) TRKType = TRKType
typeRetKindSubst _ _ (KFun _ _ _) TRKFun = TRKFun
typeRetKindSubst _ _ (KCoFun _ _ _) TRKCoFun = TRKCoFun

-- | Adjusting a function-kind codomain preserves 'TypeRetKind'.
typeRetKindAdjust :: foreach (k1a :: Kind) (kc1 :: KCo) (k2b :: Kind) -> TypeRetKind k2b -> TypeRetKind (adjustFunBody k1a kc1 k2b)
typeRetKindAdjust _ (KCoRefl _) _ trk = trk
typeRetKindAdjust k1a kc1@(KCoSym _) k2b trk = typeRetKindSubst Zero (typeRepl (castKindVar k1a kc1)) (shiftKind (Succ Zero) k2b) (typeRetKindShift (Succ Zero) k2b trk)
typeRetKindAdjust k1a kc1@(KCoTrans _ _) k2b trk = typeRetKindSubst Zero (typeRepl (castKindVar k1a kc1)) (shiftKind (Succ Zero) k2b) (typeRetKindShift (Succ Zero) k2b trk)
typeRetKindAdjust k1a kc1@(KCoTy _) k2b trk = typeRetKindSubst Zero (typeRepl (castKindVar k1a kc1)) (shiftKind (Succ Zero) k2b) (typeRetKindShift (Succ Zero) k2b trk)
typeRetKindAdjust k1a kc1@(KCoFunK _ _ _) k2b trk = typeRetKindSubst Zero (typeRepl (castKindVar k1a kc1)) (shiftKind (Succ Zero) k2b) (typeRetKindShift (Succ Zero) k2b trk)
typeRetKindAdjust k1a kc1@(KCoCoFun _ _ _) k2b trk = typeRetKindSubst Zero (typeRepl (castKindVar k1a kc1)) (shiftKind (Succ Zero) k2b) (typeRetKindShift (Succ Zero) k2b trk)
typeRetKindAdjust k1a kc1@(KCoAllDom _) k2b trk = typeRetKindSubst Zero (typeRepl (castKindVar k1a kc1)) (shiftKind (Succ Zero) k2b) (typeRetKindShift (Succ Zero) k2b trk)
typeRetKindAdjust k1a kc1@(KCoKind _) k2b trk = typeRetKindSubst Zero (typeRepl (castKindVar k1a kc1)) (shiftKind (Succ Zero) k2b) (typeRetKindShift (Succ Zero) k2b trk)

-- | Instantiating a shifted coercion-function codomain preserves 'TypeRetKind'.
typeRetKindInstCo :: foreach (kb :: Kind) (co :: Co) -> TypeRetKind kb -> TypeRetKind (instKindCo (shiftKind (Succ Zero) kb) co)
typeRetKindInstCo kb co trk = typeRetKindSubst Zero (coerRepl co) (shiftKind (Succ Zero) kb) (typeRetKindShift (Succ Zero) kb trk)

-- | Shifting preserves the outer constructor of a kind.
shiftSameKindTag :: foreach (c :: Nat) (k1 :: Kind) (k2 :: Kind) -> SameKindTag k1 k2 -> SameKindTag (shiftKind c k1) (shiftKind c k2)
shiftSameKindTag _ _ _ SKTypeHead = SKTypeHead
shiftSameKindTag _ _ _ SKTy = SKTy
shiftSameKindTag _ _ _ SKFun = SKFun
shiftSameKindTag _ _ _ SKCoFun = SKCoFun

-- | Substitution preserves the outer constructor of a kind.
substSameKindTag :: foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (k2 :: Kind) -> SameKindTag k1 k2 -> SameKindTag (substKind c s k1) (substKind c s k2)
substSameKindTag _ _ _ _ SKTypeHead = SKTypeHead
substSameKindTag _ _ _ _ SKTy = SKTy
substSameKindTag _ _ _ _ SKFun = SKFun
substSameKindTag _ _ _ _ SKCoFun = SKCoFun

-- | The values at function types.
type LamValue :: Expr -> Type
data LamValue e where
    LVLam :: LamValue (ELam tm mp a b)
    LVLamR :: LamValue (ELamR tm vis mp a b)
    LVTLam :: LamValue (ETLam tm k b)
    LVCoLam :: LamValue (ECoLam t1 t2 b)
    LVCoLamR :: LamValue (ECoLamR t1 t2 b)
    LVSizeOrdLam :: LamValue (ESizeOrdLam p b)
    LVSizeSubLam :: LamValue (ESizeSubLam a b e)

-- | A value of 'TDelayed' type, either a bare delay, an atomic 'SubDelay' wrapper, or a delayed 'ECloseCo' wrapper.
type DelayValue :: Sig -> List Entry -> Expr -> Type
data DelayValue sig g e where
    DVDelay :: DelayValue sig g (EDelay s i f body)
    DVCoerceDelay :: Value sig g v -> DelayValue sig g (ECoerceSize v (SubDelay s i j f h le pw))
    DVCloseCoDelay :: Value sig (EType (KVal TSize) : g) v -> DelayValue sig g (ECloseCo (CCTDelay mf fn) v)

-- | Atomic sub-multiplicity coercions whose endpoints are term functions ('TArr' or 'TPi').
type FunSubMult :: SubMultCo -> Type
data FunSubMult sc where
    FSMOne :: FunSubMult (SMCoOne tm mf w ha hb a b)
    FSMArr :: FunSubMult (SMCoArr tm mf mp ha hb sc1 sc2)
    FSMPi :: FunSubMult (SMCoPi tm vis mp a sc)

-- | Every 'FunSubMult' coercion is atomic.
funSubMultAtom :: FunSubMult sc -> isAtomSubMult sc :~: True
funSubMultAtom FSMOne = Refl
funSubMultAtom FSMArr = Refl
funSubMultAtom FSMPi = Refl

-- | The known witness of a concrete package WHNF in context @g@, optionally behind a cast.
type PackedWitness :: Sig -> List Entry -> Expr -> Ty -> Ty -> Type
data PackedWitness sig g p schema w where
    BareWitness :: Value sig g e -> PackedWitness sig g (EPack schema w e) schema w
    CastWitness ::
        Value sig g e ->
        SameKindTag k1 k2 ->
        PackedWitness sig g (ECastR (EPack (TExists f k1 b1) w e) co) (TExists h k2 b2) (PushedWitness f k1 b1 k2 w e co)

-- | Compute both erased arguments of a pushed known package.
pushedParts ::
    foreach (f :: ExistsFlag) (k1 :: Kind) (b1 :: Ty) (k2 :: Kind) (b2 :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    Is2 (PushedWitness f k1 b1 k2 w e co) (PushedPayload f k1 b1 k2 b2 w e co)
pushedParts f k1 b1 k2 b2 w e co =
    let pkg = EPack (TExists f k1 b1) w e
        marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
        w2 = adjustPackWitness k2 w marker
     in Is2 w2 (ECastR e (RCoPackPush (instTy b1 w) (instTy b2 w2) pkg co))

-- | Recover the witness carried by the observed package syntax.
witnessOfPack :: foreach (p :: Expr) (schema :: Ty) -> PackedWitness sig g p schema w -> Is w
witnessOfPack (EPack _ w _) _ (BareWitness _) = Is w
witnessOfPack (ECastR (EPack (TExists f k1 b1) w e) co) (TExists _ k2 b2) (CastWitness _ _) = case pushedParts f k1 b1 k2 b2 w e co of Is2 w2 _ -> Is w2

-- | A representational cast that is itself a value in context @g@ (does not step).
type CastRValue :: Sig -> List Entry -> Expr -> RCo -> Type
data CastRValue sig g v rco where
    CRVLam :: LamValue v -> CastRValue sig g v rco
    CRVMatch :: CastRValue sig g (EMatch m) rco
    CRVMultOne :: CastRValue sig g EMultOne rco
    CRVMultMany :: CastRValue sig g EMultMany rco
    CRVMultMul :: CastRValue sig g (EMultMul p q) rco
    CRVSize0 :: CastRValue sig g ESize0 rco
    CRVSizeUp :: CastRValue sig g (ESizeUp i) rco
    CRVSizeMax :: CastRValue sig g (ESizeMax i j) rco
    CRVSizeFin :: CastRValue sig g (ESizeFin i) rco
    CRVSizeInfty :: CastRValue sig g ESizeInfty rco
    CRVSolo :: CastRValue sig g (ESolo e) rco
    CRVUTuple :: CastRValue sig g (EUTuple rs ts es) rco
    CRVUSum :: CastRValue sig g (EUSum rs ts i e) rco
    CRVLit :: CastRValue sig g (ELit l) rco
    CRVPack :: Value sig g v -> CastRValue sig g (EPack schema w v) rco
    CRVSubMult :: isAtomSubMult sc :~: True -> Value sig g v -> CastRValue sig g (ESubMult v sc) rco
    CRVDelay :: CastRValue sig g (EDelay s i f body) rco
    CRVCoerceSize :: isAtomSizeSub sc :~: True -> Value sig g v -> CastRValue sig g (ECoerceSize v sc) rco
    CRVCloseCo :: IsCloseCoVal tgt -> Value sig (EType (KVal TSize) : g) v -> CastRValue sig g (ECloseCo tgt v) rco
    CRVNew ::
        FieldsReady ELit ord es ->
        Neq d d' ->
        RCoHas sig g rco u1 u2 ->
        tConSpine u2 :~: IsConSpine d' ts' ->
        CastRValue sig g (ECon d j ts ord xs kos es) rco
    CRVCast ::
        FieldsReady ELit ord es ->
        RCoHas sig g rco u1 u2 ->
        tConSpine u2 :~: IsCastSpine ->
        CastRValue sig g (ECon d j ts ord xs kos es) rco

-- | A primitive field steps or removes a well-typed cast on an observed literal.
type PrimFieldReduction :: Sig -> List Entry -> Expr -> Expr -> Type
data PrimFieldReduction sig g e e' where
    FieldReduces :: Step sig g e e' -> PrimFieldReduction sig g e e'
    FieldDropsCast ::
        RCoHas sig g r (TPrim (litType l)) (TPrim (litType l)) ->
        PrimFieldReduction sig g (ECastR (ELit l) r) (ELit l)

-- | Values in context @g@.
type Value :: Sig -> List Entry -> Expr -> Type
data Value sig g e where
    VLam :: Value sig g (ELam tm mp a b)
    VLamR :: Value sig g (ELamR tm vis mp a b)
    VTLam :: Value sig g (ETLam tm k b)
    VCoLam :: Value sig g (ECoLam t1 t2 b)
    VCoLamR :: Value sig g (ECoLamR t1 t2 b)
    VSizeOrdLam :: Value sig g (ESizeOrdLam p b)
    VSizeSubLam :: Value sig g (ESizeSubLam a b e)
    VDelay :: Value sig g (EDelay s i f body)
    VCoerceSize :: isAtomSizeSub sc :~: True -> Value sig g v -> Value sig g (ECoerceSize v sc)
    VCloseCo :: IsCloseCoVal tgt -> Value sig (EType (KVal TSize) : g) v -> Value sig g (ECloseCo tgt v)
    VSolo :: Value sig g (ESolo e)
    VUTuple :: Value sig g (EUTuple rs ts es)
    VUSum :: Value sig g (EUSum rs ts i e)
    VLit :: Value sig g (ELit l)
    VCon :: FieldsReady ELit ord es -> Value sig g (ECon d i ts ord xs kos es)
    VMatch :: Value sig g (EMatch m)
    VMultOne :: Value sig g EMultOne
    VMultMany :: Value sig g EMultMany
    VMultMul :: Value sig g (EMultMul p q)
    VSize0 :: Value sig g ESize0
    VSizeUp :: Value sig g (ESizeUp i)
    VSizeMax :: Value sig g (ESizeMax i j)
    VSizeFin :: Value sig g (ESizeFin i)
    VSizeInfty :: Value sig g ESizeInfty
    VPack :: Value sig g v -> Value sig g (EPack schema w v)
    VSubMult :: isAtomSubMult sc :~: True -> Value sig g v -> Value sig g (ESubMult v sc)
    VCastR :: CastRValue sig g v rco -> Value sig g (ECastR v rco)

{- Note [General cast fusion before push]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Two stacked casts ('ECast' or 'ECastR' around 'ECast' or 'ECastR') fuse into
one cast in O(1) via 'SCastTrans', 'SCastNomR', 'SCastRNom', and 'SCastRTrans'
before congruence ('SCastCong', 'SCastRCong') or constructor push ('SPush',
'SPushRCon') runs. Without fusion, a double cast around a GADT constructor
pushes the inner cast into every field and then pushes the outer cast into the
already-expanded constructor, multiplying term and derivation size exponentially
in the nesting depth.

'SCastCong' and 'SCastRCong' carry the side condition @isCast e :~: False@ so
that 'stepUnique' stays syntactically disjoint from all four fusion rules.
Because 'ECast' adds 2 and 'ECastR' adds 1 to the spine weight in
"DHCore.Dep.EraseThm.Step", every fusion rule erases to zero runtime steps
('SimZeroW').
-}

-- | Report whether the outer expression constructor is a nominal or representational cast.
isCast :: Expr -> Bool
isCast (ECast _ _) = True
isCast (ECastR _ _) = True
isCast _ = False

-- | View an expression as a nominal cast, a representational cast, or neither.
type CastView :: Expr -> Type
data CastView e where
    IsNomCast :: foreach (v :: Expr) (c :: Co) -> CastView (ECast v c)
    IsRepCast :: foreach (v :: Expr) (r :: RCo) -> CastView (ECastR v r)
    NotCast :: isCast e :~: False -> CastView e

-- | Classify the outer constructor of an expression as a cast or non-cast.
castView :: foreach (e :: Expr) -> CastView e
castView (ECast v c) = IsNomCast v c
castView (ECastR v r) = IsRepCast v r
castView (EVar _) = NotCast Refl
castView (EMatch _) = NotCast Refl
castView EMultOne = NotCast Refl
castView EMultMany = NotCast Refl
castView (EMultMul _ _) = NotCast Refl
castView ESize0 = NotCast Refl
castView (ESizeUp _) = NotCast Refl
castView (ESizeMax _ _) = NotCast Refl
castView (ESizeFin _) = NotCast Refl
castView ESizeInfty = NotCast Refl
castView (ELam _ _ _ _) = NotCast Refl
castView (ELamR _ _ _ _ _) = NotCast Refl
castView (EApp _ _) = NotCast Refl
castView (ETLam _ _ _) = NotCast Refl
castView (ETApp _ _) = NotCast Refl
castView (ECoLam _ _ _) = NotCast Refl
castView (ECoLamR _ _ _) = NotCast Refl
castView (EPack _ _ _) = NotCast Refl
castView (EUnpackPack _ _ _ _ _) = NotCast Refl
castView (EUnpackCase _ _ _ _) = NotCast Refl
castView (EUnpackNested _ _ _ _) = NotCast Refl
castView (EUnpack _ _ _ _ _) = NotCast Refl
castView (EPrivateField _ _ _) = NotCast Refl
castView (EObservedCase _ _ _ _ _) = NotCast Refl
castView (EObservedField _ _ _) = NotCast Refl
castView (ECoApp _ _) = NotCast Refl
castView (ECoAppR _ _) = NotCast Refl
castView (ESubMult _ _) = NotCast Refl
castView (ECon _ _ _ _ _ _ _) = NotCast Refl
castView (ECase _ _ _ _) = NotCast Refl
castView (ECaseMatch _ _ _ _) = NotCast Refl
castView (ECaseR _ _ _ _ _ _) = NotCast Refl
castView (EIntAdd _ _ _) = NotCast Refl
castView (EPrimOp1 _ _ _) = NotCast Refl
castView (EPrimOp2 _ _ _ _) = NotCast Refl
castView (EUTuple _ _ _) = NotCast Refl
castView (ECaseUTuple _ _ _) = NotCast Refl
castView (EUSum _ _ _ _) = NotCast Refl
castView (ECaseUSum _ _ _) = NotCast Refl
castView (ESolo _) = NotCast Refl
castView (ECaseSolo _ _) = NotCast Refl
castView (ECaseLit _ _ _ _ _) = NotCast Refl
castView (ELet _ _ _ _) = NotCast Refl
castView (EFix _ _) = NotCast Refl
castView (ELit _) = NotCast Refl
castView (ETy _) = NotCast Refl
castView (EAbsurd _ _) = NotCast Refl
castView (ESizeOrdLam _ _) = NotCast Refl
castView (ESizeSubLam _ _ _) = NotCast Refl
castView (ESizeOrdApp _ _) = NotCast Refl
castView (ESizeSubApp _ _) = NotCast Refl
castView (EDelay _ _ _ _) = NotCast Refl
castView (EForce _ _ _) = NotCast Refl
castView (ECoerceSize _ _) = NotCast Refl
castView (ECloseCo _ _) = NotCast Refl

-- | Decide that an expression does not have a cast as its outer constructor.
isCastNot :: foreach (e :: Expr) -> Maybe (isCast e :~: False)
isCastNot e = case castView e of
    NotCast eq -> Just eq
    IsNomCast _ _ -> Nothing
    IsRepCast _ _ -> Nothing

-- | Shifting an expression preserves its outer cast status.
isCastShift :: foreach (c :: Nat) (e :: Expr) -> isCast (shiftE c e) :~: isCast e
isCastShift _ (EVar _) = Refl
isCastShift _ (EMatch _) = Refl
isCastShift _ EMultOne = Refl
isCastShift _ EMultMany = Refl
isCastShift _ (EMultMul _ _) = Refl
isCastShift _ ESize0 = Refl
isCastShift _ (ESizeUp _) = Refl
isCastShift _ (ESizeMax _ _) = Refl
isCastShift _ (ESizeFin _) = Refl
isCastShift _ ESizeInfty = Refl
isCastShift _ (ELam _ _ _ _) = Refl
isCastShift _ (ELamR _ _ _ _ _) = Refl
isCastShift _ (EApp _ _) = Refl
isCastShift _ (ETLam _ _ _) = Refl
isCastShift _ (ETApp _ _) = Refl
isCastShift _ (ECoLam _ _ _) = Refl
isCastShift _ (ECoLamR _ _ _) = Refl
isCastShift _ (EPack _ _ _) = Refl
isCastShift _ (EUnpackPack _ _ _ _ _) = Refl
isCastShift _ (EUnpackCase _ _ _ _) = Refl
isCastShift _ (EUnpackNested _ _ _ _) = Refl
isCastShift _ (EUnpack _ _ _ _ _) = Refl
isCastShift _ (EPrivateField _ _ _) = Refl
isCastShift _ (EObservedCase _ _ _ _ _) = Refl
isCastShift _ (EObservedField _ _ _) = Refl
isCastShift _ (ECoApp _ _) = Refl
isCastShift _ (ECoAppR _ _) = Refl
isCastShift _ (ECast _ _) = Refl
isCastShift _ (ECastR _ _) = Refl
isCastShift _ (ESubMult _ _) = Refl
isCastShift _ (ECon _ _ _ _ _ _ _) = Refl
isCastShift _ (ECase _ _ _ _) = Refl
isCastShift _ (ECaseMatch _ _ _ _) = Refl
isCastShift _ (ECaseR _ _ _ _ _ _) = Refl
isCastShift _ (EIntAdd _ _ _) = Refl
isCastShift _ (EPrimOp1 _ _ _) = Refl
isCastShift _ (EPrimOp2 _ _ _ _) = Refl
isCastShift _ (EUTuple _ _ _) = Refl
isCastShift _ (ECaseUTuple _ _ _) = Refl
isCastShift _ (EUSum _ _ _ _) = Refl
isCastShift _ (ECaseUSum _ _ _) = Refl
isCastShift _ (ESolo _) = Refl
isCastShift _ (ECaseSolo _ _) = Refl
isCastShift _ (ECaseLit _ _ _ _ _) = Refl
isCastShift _ (ELet _ _ _ _) = Refl
isCastShift _ (EFix _ _) = Refl
isCastShift _ (ELit _) = Refl
isCastShift _ (ETy _) = Refl
isCastShift _ (EAbsurd _ _) = Refl
isCastShift _ (ESizeOrdLam _ _) = Refl
isCastShift _ (ESizeSubLam _ _ _) = Refl
isCastShift _ (ESizeOrdApp _ _) = Refl
isCastShift _ (ESizeSubApp _ _) = Refl
isCastShift _ (EDelay _ _ _ _) = Refl
isCastShift _ (EForce _ _ _) = Refl
isCastShift _ (ECoerceSize _ _) = Refl
isCastShift _ (ECloseCo _ _) = Refl

-- | Substituting into a stepping non-cast expression keeps its outer constructor non-cast.
isCastSubst ::
    foreach (c :: Nat) (r :: Repl) (e :: Expr) ->
    isCast e :~: False ->
    Step sig g e e' ->
    isCast (substE c r e) :~: False
isCastSubst _ _ (EVar _) _ st = case st of {}
isCastSubst _ _ (ECast _ _) eq _ = case eq of {}
isCastSubst _ _ (ECastR _ _) eq _ = case eq of {}
isCastSubst _ _ (EMatch _) _ _ = Refl
isCastSubst _ _ EMultOne _ _ = Refl
isCastSubst _ _ EMultMany _ _ = Refl
isCastSubst _ _ (EMultMul _ _) _ _ = Refl
isCastSubst _ _ ESize0 _ _ = Refl
isCastSubst _ _ (ESizeUp _) _ _ = Refl
isCastSubst _ _ (ESizeMax _ _) _ _ = Refl
isCastSubst _ _ (ESizeFin _) _ _ = Refl
isCastSubst _ _ ESizeInfty _ _ = Refl
isCastSubst _ _ (ELam _ _ _ _) _ _ = Refl
isCastSubst _ _ (ELamR _ _ _ _ _) _ _ = Refl
isCastSubst _ _ (EApp _ _) _ _ = Refl
isCastSubst _ _ (ETLam _ _ _) _ _ = Refl
isCastSubst _ _ (ETApp _ _) _ _ = Refl
isCastSubst _ _ (ECoLam _ _ _) _ _ = Refl
isCastSubst _ _ (ECoLamR _ _ _) _ _ = Refl
isCastSubst _ _ (EPack _ _ _) _ _ = Refl
isCastSubst _ _ (EUnpackPack _ _ _ _ _) _ _ = Refl
isCastSubst _ _ (EUnpackCase _ _ _ _) _ _ = Refl
isCastSubst _ _ (EUnpackNested _ _ _ _) _ _ = Refl
isCastSubst _ _ (EUnpack _ _ _ _ _) _ _ = Refl
isCastSubst _ _ (EPrivateField _ _ _) _ _ = Refl
isCastSubst _ _ (EObservedCase _ _ _ _ _) _ _ = Refl
isCastSubst _ _ (EObservedField _ _ _) _ _ = Refl
isCastSubst _ _ (ECoApp _ _) _ _ = Refl
isCastSubst _ _ (ECoAppR _ _) _ _ = Refl
isCastSubst _ _ (ESubMult _ _) _ _ = Refl
isCastSubst _ _ (ECon _ _ _ _ _ _ _) _ _ = Refl
isCastSubst _ _ (ECase _ _ _ _) _ _ = Refl
isCastSubst _ _ (ECaseMatch _ _ _ _) _ _ = Refl
isCastSubst _ _ (ECaseR _ _ _ _ _ _) _ _ = Refl
isCastSubst _ _ (EIntAdd _ _ _) _ _ = Refl
isCastSubst _ _ (EPrimOp1 _ _ _) _ _ = Refl
isCastSubst _ _ (EPrimOp2 _ _ _ _) _ _ = Refl
isCastSubst _ _ (EUTuple _ _ _) _ _ = Refl
isCastSubst _ _ (ECaseUTuple _ _ _) _ _ = Refl
isCastSubst _ _ (EUSum _ _ _ _) _ _ = Refl
isCastSubst _ _ (ECaseUSum _ _ _) _ _ = Refl
isCastSubst _ _ (ESolo _) _ _ = Refl
isCastSubst _ _ (ECaseSolo _ _) _ _ = Refl
isCastSubst _ _ (ECaseLit _ _ _ _ _) _ _ = Refl
isCastSubst _ _ (ELet _ _ _ _) _ _ = Refl
isCastSubst _ _ (EFix _ _) _ _ = Refl
isCastSubst _ _ (ELit _) _ _ = Refl
isCastSubst _ _ (ETy _) _ _ = Refl
isCastSubst _ _ (EAbsurd _ _) _ _ = Refl
isCastSubst _ _ (ESizeOrdLam _ _) _ _ = Refl
isCastSubst _ _ (ESizeSubLam _ _ _) _ _ = Refl
isCastSubst _ _ (ESizeOrdApp _ _) _ _ = Refl
isCastSubst _ _ (ESizeSubApp _ _) _ _ = Refl
isCastSubst _ _ (EDelay _ _ _ _) _ _ = Refl
isCastSubst _ _ (EForce _ _ _) _ _ = Refl
isCastSubst _ _ (ECoerceSize _ _) _ _ = Refl
isCastSubst _ _ (ECloseCo _ _) _ _ = Refl

{- | One contextual call-by-name step in context @g@ (Pico Figure 5.7).
See Note [Reduction with expressions in types] in "DHCore.Dep.Step".
-}
type Step :: Sig -> List Entry -> Expr -> Expr -> Type
data Step sig g e e' where
    SConField :: FieldStep ELit (PrimFieldReduction sig g) ord es fs -> Step sig g (ECon d i ts ord xs kos es) (ECon d i ts ord xs kos fs)
    SBeta :: Step sig g (EApp (ELam tm mp a b) e) (substE Zero (termRepl e) b)
    SBetaR :: Step sig g (EApp (ELamR tm vis mp a b) e) (substE Zero (termRepl e) b)
    STBeta :: Step sig g (ETApp (ETLam tm k b) t) (substE Zero (typeRepl t) b)
    SCoBeta :: Step sig g (ECoApp (ECoLam t1 t2 b) co) (substE Zero (coerRepl co) b)
    SCoBetaR :: Step sig g (ECoAppR (ECoLamR t1 t2 b) co) (substE Zero (repRepl co) b)
    SAppL :: Step sig g f f' -> Step sig g (EApp f e) (EApp f' e)
    STAppL :: Step sig g e e' -> Step sig g (ETApp e t) (ETApp e' t)
    SCoAppL :: Step sig g f f' -> Step sig g (ECoApp f co) (ECoApp f' co)
    SCoAppLR :: Step sig g f f' -> Step sig g (ECoAppR f co) (ECoAppR f' co)
    SUnpack :: TypeRetKind k -> Step sig g (EUnpack mp (TExists f k b) p r body) (openPackBody (THidden p) (EPrivateField (TExists f k b) p p) body)
    SSuspendScrut :: Step sig g cur cur' -> Step sig g (EPrivateField schema orig cur) (EPrivateField schema orig cur')
    SSuspendPack ::
        TypeRetKind k ->
        Value sig g e ->
        Step
            sig
            g
            (EPrivateField (TExists h k b) orig (EPack schema w e))
            (ECastR e (RCoReplay (instTy b w) (instTy b (THidden orig)) orig (EPack schema w e)))
    SSuspendCast ::
        TypeRetKind k ->
        Value sig g e ->
        SameKindTag k1 k ->
        Step
            sig
            g
            (EPrivateField (TExists h k b) orig (ECastR (EPack (TExists f k1 b1) w e) co))
            (ECastR (PushedPayload f k1 b1 k b w e co) (RCoReplay (instTy b (PushedWitness f k1 b1 k w e co)) (instTy b (THidden orig)) orig (ECastR (EPack (TExists f k1 b1) w e) co)))
    SObservedScrut :: Step sig g p q -> Step sig g (EObservedCase schema orig p r arms) (EObservedCase schema orig q r arms)
    SObservedPack ::
        Value sig g e ->
        Step
            sig
            g
            (EObservedCase schema orig (EPack declared w e) r arms)
            (ECase TMultMany e r (openPackArms w (EObservedField schema orig (EPack declared w e)) arms))
    SObservedCast ::
        Value sig g e ->
        SameKindTag k1 k2 ->
        Step
            sig
            g
            (EObservedCase (TExists h k2 b2) orig (ECastR (EPack (TExists f k1 b1) w e) co) r arms)
            ( ECase
                TMultMany
                (PushedPayload f k1 b1 k2 b2 w e co)
                r
                (openPackArms (PushedWitness f k1 b1 k2 w e co) (EObservedField (TExists h k2 b2) orig (ECastR (EPack (TExists f k1 b1) w e) co)) arms)
            )
    SObservedFieldScrut :: Step sig g cur next -> Step sig g (EObservedField schema cur terminal) (EObservedField schema next terminal)
    SObservedFieldPack :: Value sig g e -> Step sig g (EObservedField schema (EPack declared w e) terminal) e
    SObservedFieldCast ::
        Value sig g e ->
        SameKindTag k1 k2 ->
        Step
            sig
            g
            (EObservedField (TExists h k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) terminal)
            (PushedPayload f k1 b1 k2 b2 w e co)
    SNestedScrut :: Step sig g p q -> Step sig g (EUnpackNested schema p r arms) (EUnpackNested schema q r arms)
    SNestedPack ::
        Value sig g e ->
        Step
            sig
            g
            (EUnpackNested (TExists h k inner) (EPack declared w e) r arms)
            (EUnpackCase (instTy inner w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
    SNestedCast ::
        Value sig g e ->
        SameKindTag k1 k2 ->
        Step
            sig
            g
            (EUnpackNested (TExists h k2 inner) (ECastR (EPack (TExists f k1 b1) w e) co) r arms)
            (EUnpackCase (instTy inner (PushedWitness f k1 b1 k2 w e co)) (PushedPayload f k1 b1 k2 inner w e co) r (substEs (Succ Zero) (shiftRepl Zero (typeRepl (PushedWitness f k1 b1 k2 w e co))) arms))
    SOpenCaseScrut :: Step sig g p p' -> Step sig g (EUnpackCase schema p r arms) (EUnpackCase schema p' r arms)
    SOpenCasePack :: Value sig g e -> Step sig g (EUnpackCase schema (EPack declared w e) r arms) (ECase TMultMany e r (substEs Zero (typeRepl w) arms))
    SOpenCaseCast ::
        Value sig g e ->
        SameKindTag k1 k2 ->
        Step
            sig
            g
            (EUnpackCase (TExists h k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) r arms)
            (ECase TMultMany (PushedPayload f k1 b1 k2 b2 w e co) r (substEs Zero (typeRepl (PushedWitness f k1 b1 k2 w e co)) arms))
    SUnpackPack :: Step sig g (EUnpackPack mp schema w payload body) (openPackBody w payload body)
    SPackCong :: Step sig g e e' -> Step sig g (EPack schema w e) (EPack schema w e')
    SSubMultRefl :: Step sig g (ESubMult e (SMCoRefl t)) e
    SSubMultTrans :: Step sig g (ESubMult e (SMCoTrans c1 c2)) (ESubMult (ESubMult e c1) c2)
    SSubMultCong :: isAtomSubMult sc :~: True -> Step sig g e e' -> Step sig g (ESubMult e sc) (ESubMult e' sc)
    SSubMultAppOne :: Value sig g v -> Step sig g (EApp (ESubMult v (SMCoOne tm mf w ha hb a b)) e) (EApp v e)
    SSubMultAppArr ::
        Value sig g v ->
        Step
            sig
            g
            (EApp (ESubMult v (SMCoArr tm mf mp ha hb sc1 sc2)) e)
            (ESubMult (EApp v (ESubMult e sc1)) sc2)
    SSubMultTApp ::
        Value sig g v ->
        Step
            sig
            g
            (ETApp (ESubMult v (SMCoAll tm mf k sc)) t)
            (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc))
    SSubMultAppPi ::
        Value sig g v ->
        Step
            sig
            g
            (EApp (ESubMult v (SMCoPi tm vis mp a sc)) e)
            (ESubMult (EApp v e) (substSubMultCo Zero (termRepl e) sc))
    SCastCong :: isCast e :~: False -> Step sig g e e' -> Step sig g (ECast e co) (ECast e' co)
    SCastLam :: LamValue v -> Step sig g (ECast v co) (ECastR v (RCoSub co))
    SCastMatch :: Step sig g (ECast (EMatch m) co) (ECastR (EMatch m) (RCoSub co))
    SCastMultOne :: Step sig g (ECast EMultOne co) (ECastR EMultOne (RCoSub co))
    SCastMultMany :: Step sig g (ECast EMultMany co) (ECastR EMultMany (RCoSub co))
    SCastMultMul :: Step sig g (ECast (EMultMul p q) co) (ECastR (EMultMul p q) (RCoSub co))
    SCastSize0 :: Step sig g (ECast ESize0 co) (ECastR ESize0 (RCoSub co))
    SCastSizeUp :: Step sig g (ECast (ESizeUp i) co) (ECastR (ESizeUp i) (RCoSub co))
    SCastSizeMax :: Step sig g (ECast (ESizeMax i j) co) (ECastR (ESizeMax i j) (RCoSub co))
    SCastSizeFin :: Step sig g (ECast (ESizeFin i) co) (ECastR (ESizeFin i) (RCoSub co))
    SCastSizeInfty :: Step sig g (ECast ESizeInfty co) (ECastR ESizeInfty (RCoSub co))
    SCastSolo :: Step sig g (ECast (ESolo e) co) (ECastR (ESolo e) (RCoSub co))
    SCastUTuple :: Step sig g (ECast (EUTuple rs ts es) co) (ECastR (EUTuple rs ts es) (RCoSub co))
    SCastUSum :: Step sig g (ECast (EUSum rs ts i e) co) (ECastR (EUSum rs ts i e) (RCoSub co))
    SCastLit :: Step sig g (ECast (ELit l) co) (ECastR (ELit l) (RCoSub co))
    SCastPack :: Value sig g v -> Step sig g (ECast (EPack schema w v) co) (ECastR (EPack schema w v) (RCoSub co))
    SCastSubMult ::
        isAtomSubMult sc :~: True ->
        Value sig g v ->
        Step sig g (ECast (ESubMult v sc) co) (ECastR (ESubMult v sc) (RCoSub co))
    SCastDelay :: Step sig g (ECast (EDelay s i f body) co) (ECastR (EDelay s i f body) (RCoSub co))
    SCastCoerceSize ::
        isAtomSizeSub sc :~: True ->
        Value sig g v ->
        Step sig g (ECast (ECoerceSize v sc) co) (ECastR (ECoerceSize v sc) (RCoSub co))
    SCastCloseCo ::
        IsCloseCoVal tgt ->
        Value sig (EType (KVal TSize) : g) v ->
        Step sig g (ECast (ECloseCo tgt v) co) (ECastR (ECloseCo tgt v) (RCoSub co))
    SCastCon ::
        FieldsReady ELit ord es ->
        CoHas sig g co u1 u2 ->
        tConSpine u2 :~: IsCastSpine ->
        Step sig g (ECast (ECon d j ts ord xs kos es) co) (ECastR (ECon d j ts ord xs kos es) (RCoSub co))
    SCastTrans :: Step sig g (ECast (ECast e c1) c2) (ECast e (CoTrans c1 c2))
    SCastNomR :: Step sig g (ECast (ECastR e rco) co) (ECastR e (RCoTrans rco (RCoSub co)))
    SPush ::
        LookupAlg sig d ks cs ->
        Lookup cs j (MkCon slots) ->
        FieldsReady ELit (slotOrder slots) es ->
        CoHas sig g co u1 u2 ->
        tConSpine u2 :~: IsConSpine d ts' ->
        Step
            sig
            g
            (ECast (ECon d j ts (slotOrder slots) xs kos es) co)
            ( ECon
                d
                j
                ts'
                (slotOrder slots)
                (kpushXs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                (kpushKos slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                (kpushEs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
            )
    SCastRCong :: isCast e :~: False -> Step sig g e e' -> Step sig g (ECastR e rco) (ECastR e' rco)
    SCastRNom :: Step sig g (ECastR (ECast e c1) r2) (ECastR e (RCoTrans (RCoSub c1) r2))
    SCastRTrans :: Step sig g (ECastR (ECastR e r1) r2) (ECastR e (RCoTrans r1 r2))
    SPushRCon ::
        FieldsReady ELit ord es ->
        RCoHas sig g rco u1 u2 ->
        tConSpine u2 :~: IsConSpine d ts' ->
        Step
            sig
            g
            (ECastR (ECon d j ts ord xs kos es) rco)
            ( ECon
                d
                j
                ts'
                ord
                (pushXsOrdR ord j rco xs Zero xs kos es)
                (pushKosOrdR ord j rco xs Zero kos es kos es)
                (pushEsOrdR ord j rco xs Zero kos es kos es)
            )
    SPushRApp ::
        Step
            sig
            g
            (EApp (ECastR (ELam tm mp a b) rco) e)
            (ECastR (EApp (ELam tm mp a b) (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e))
    SPushRAppR ::
        Step
            sig
            g
            (EApp (ECastR (ELamR tm vis mp a b) rco) e)
            (ECastR (EApp (ELamR tm vis mp a b) (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e))
    SPushRAppSM ::
        FunSubMult sc ->
        Value sig g v ->
        Step
            sig
            g
            (EApp (ECastR (ESubMult v sc) rco) e)
            (ECastR (EApp (ESubMult v sc) (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e))
    SPushRAppCS ::
        Value sig g v ->
        Step
            sig
            g
            (EApp (ECastR (ECoerceSize v (SubFun tm mf mp s1 s2)) rco) e)
            (ECastR (EApp (ECoerceSize v (SubFun tm mf mp s1 s2)) (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e))
    SPushRAppCloseCo ::
        Value sig (EType (KVal TSize) : g) v ->
        Step
            sig
            g
            (EApp (ECastR (ECloseCo (CCTArr tm mf mp a tgt) v) rco) e)
            (ECastR (EApp (ECloseCo (CCTArr tm mf mp a tgt) v) (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e))
    SPushRTAppK ::
        RCoHas sig g rco (TAll tm1 mf1 (KTy (KClassVal h1) a1) b1) (TAll tm2 mf2 (KTy (KClassVal h2) a2) b2) ->
        Step
            sig
            g
            (ETApp (ECastR (ETLam tm (KTy (KClassVal h1) a1) b) rco) t)
            (ECastR (ETApp (ETLam tm (KTy (KClassVal h1) a1) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t))
    SPushRTAppArr ::
        SameHigherKind k1 k2 ->
        RCoHas sig g rco (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2) ->
        Step
            sig
            g
            (ETApp (ECastR (ETLam tm k1 b) rco) t)
            (ECastR (ETApp (ETLam tm k1 b) (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
    SPushRTAppKSM ::
        Value sig g v ->
        RCoHas sig g rco (TAll tm1 mf1 (KTy (KClassVal h1) a1) b1) (TAll tm2 mf2 (KTy (KClassVal h2) a2) b2) ->
        Step
            sig
            g
            (ETApp (ECastR (ESubMult v (SMCoAll tm mf (KTy (KClassVal h1) a1) sc)) rco) t)
            (ECastR (ETApp (ESubMult v (SMCoAll tm mf (KTy (KClassVal h1) a1) sc)) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t))
    SPushRTAppArrSM ::
        Value sig g v ->
        SameHigherKind k1 k2 ->
        RCoHas sig g rco (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2) ->
        Step
            sig
            g
            (ETApp (ECastR (ESubMult v (SMCoAll tm mf k1 sc)) rco) t)
            (ECastR (ETApp (ESubMult v (SMCoAll tm mf k1 sc)) (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
    SPushRCoApp ::
        Step
            sig
            g
            (ECoApp (ECastR (ECoLam t1 t2 b) rco) co)
            (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
    SPushRCoAppR ::
        Step
            sig
            g
            (ECoAppR (ECastR (ECoLamR t1 t2 b) rco) co)
            (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
    SCase :: FieldsReady ELit ord es -> Lookup alts i alt -> Step sig g (ECase q (ECon d i ts ord xs kos es) r alts) (applyOrd ord alt xs kos es)
    SCaseMatchScrut :: Step sig g e e' -> Step sig g (ECaseMatch e r m u) (ECaseMatch e' r m u)
    SCaseMatchM :: Step sig g (ECaseMatch (EMatch Matchable) r m u) m
    SCaseMatchU :: Step sig g (ECaseMatch (EMatch Unmatchable) r m u) u
    SCaseMatchCastM :: Step sig g (ECaseMatch (ECastR (EMatch Matchable) rco) r m u) m
    SCaseMatchCastU :: Step sig g (ECaseMatch (ECastR (EMatch Unmatchable) rco) r m u) u
    SCaseSoloScrut :: Step sig g e e' -> Step sig g (ECaseSolo e arm) (ECaseSolo e' arm)
    SCaseSolo :: Step sig g (ECaseSolo (ESolo e) arm) (EApp arm e)
    SCaseSoloCast ::
        RCoHas sig g rco (TSolo a) (TSolo b) ->
        Step sig g (ECaseSolo (ECastR (ESolo e) rco) arm) (EApp arm (ECastR e (RCoSoloField rco)))
    SIntAddLeft :: PrimFieldReduction sig g a a' -> Step sig g (EIntAdd w a b) (EIntAdd w a' b)
    SIntAddRight :: PrimFieldReduction sig g b b' -> Step sig g (EIntAdd w (ELit (LInt n)) b) (EIntAdd w (ELit (LInt n)) b')
    SIntAddValues :: Step sig g (EIntAdd w (ELit (LInt a)) (ELit (LInt b))) (ELit (LInt (addMachineInt w a b)))
    SPrimOp1Arg :: PrimFieldReduction sig g a a' -> Step sig g (EPrimOp1 w op a) (EPrimOp1 w op a')
    SPrimOp1Val :: evalPrimOp1Lit w op l :~: Just res -> Step sig g (EPrimOp1 w op (ELit l)) (ELit res)
    SPrimOp2Left :: PrimFieldReduction sig g a a' -> Step sig g (EPrimOp2 w op a b) (EPrimOp2 w op a' b)
    SPrimOp2Right :: PrimFieldReduction sig g b b' -> Step sig g (EPrimOp2 w op (ELit l) b) (EPrimOp2 w op (ELit l) b')
    SPrimOp2Val :: evalPrimOp2Lit w op l1 l2 :~: Just res -> Step sig g (EPrimOp2 w op (ELit l1) (ELit l2)) (ELit res)
    SCaseUTupleScrut :: Step sig g e e' -> Step sig g (ECaseUTuple e r arm) (ECaseUTuple e' r arm)
    SCaseUTuple :: Step sig g (ECaseUTuple (EUTuple rs ts es) r arm) (applyArgs arm es)
    SCaseUTupleCast ::
        RCoHas sig g rco (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) ->
        SameLenTys ts1 ts2 ->
        Step sig g (ECaseUTuple (ECastR (EUTuple rs1 ts1 es) rco) r arm) (applyArgs arm (castUTupleElems Zero rco es))
    SCaseUSumScrut :: Step sig g e e' -> Step sig g (ECaseUSum e r arms) (ECaseUSum e' r arms)
    SCaseUSum :: Lookup arms i arm -> Step sig g (ECaseUSum (EUSum rs ts i e) r arms) (EApp arm e)
    SCaseUSumCast ::
        RCoHas sig g rco (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) ->
        Lookup arms i arm ->
        Step sig g (ECaseUSum (ECastR (EUSum rs1 ts1 i e) rco) r arms) (EApp arm (ECastR e (RCoUSumElem i rco)))
    SCaseLitScrut :: Step sig g e e' -> Step sig g (ECaseLit e r ks arms def) (ECaseLit e' r ks arms def)
    SLitCase :: Step sig g (ECaseLit (ELit l) r ks arms def) (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def))
    SLitCaseCast ::
        RCoHas sig g rco (TPrim (litType l)) (TPrim (litType l)) ->
        Step sig g (ECaseLit (ECastR (ELit l) rco) r ks arms def) (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def))
    SCaseScrut :: Step sig g e e' -> Step sig g (ECase q e r alts) (ECase q e' r alts)
    SCaseR :: FieldsReady ELit ord es -> Lookup alts j alt -> Step sig g (ECaseR q i (ECon d j ts ord xs kos es) co r alts) (ECoApp (applyOrd ord alt xs kos es) co)
    SCaseRScrut :: Step sig g e e' -> Step sig g (ECaseR q i e co r alts) (ECaseR q i e' (CoTrans co (CoStep e e')) r alts)
    SLet :: Step sig g (ELet mp a e b) (substE Zero (termRepl e) b)
    SFix :: Step sig g (EFix a e) (substE Zero (termRepl (EFix a e)) e)
    SSizeOrdBeta :: Step sig g (ESizeOrdApp (ESizeOrdLam p b) ev) (substE Zero (sizeOrdRepl ev) b)
    SSizeSubBeta :: Step sig g (ESizeSubApp (ESizeSubLam a b e) sc) (substE Zero (sizeSubRepl sc) e)
    SSizeOrdAppL :: Step sig g f f' -> Step sig g (ESizeOrdApp f ev) (ESizeOrdApp f' ev)
    SSizeSubAppL :: Step sig g f f' -> Step sig g (ESizeSubApp f sc) (ESizeSubApp f' sc)
    SForceCong :: Step sig g d d' -> Step sig g (EForce j ev d) (EForce j ev d')
    SForceBeta :: Step sig g (EForce j ev (EDelay s i f body)) (ESizeOrdApp (ETApp body j) ev)
    SForceSubDelay ::
        Value sig g v ->
        Step
            sig
            g
            (EForce j ev (ECoerceSize v (SubDelay s i k f h le pw)))
            (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev))
    SCoerceSizeRefl :: Step sig g (ECoerceSize e (SubRefl a)) e
    SCoerceSizeTrans :: Step sig g (ECoerceSize e (SubTrans s1 s2)) (ECoerceSize (ECoerceSize e s1) s2)
    SCoerceSizeCast ::
        Step
            sig
            g
            (ECoerceSize e (SubCast sc co))
            (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc) (CoSizeSubR co))
    SCoerceSizeCong :: needsEvalSizeSub sc :~: True -> Step sig g e e' -> Step sig g (ECoerceSize e sc) (ECoerceSize e' sc)
    SCoerceSizeConCov ::
        FieldsReady ELit (slotOrder slots) es ->
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs c (MkCon slots) ->
        Step
            sig
            g
            (ECoerceSize (ECon d c (appendTys pre (i : post)) (slotOrder slots) xs kos es) (SubCov s d pre post i j ev))
            ( ECon
                d
                c
                (appendTys pre (j : post))
                (slotOrder slots)
                xs
                (pushSizeSubKos VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                (pushSizeSubEs sig VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
            )
    SCoerceSizeConContra ::
        FieldsReady ELit (slotOrder slots) es ->
        Lookup sig d (MkCoDecl ks cs) ->
        Lookup cs c (MkCon slots) ->
        Step
            sig
            g
            (ECoerceSize (ECon d c (appendTys pre (i : post)) (slotOrder slots) xs kos es) (SubContra s d pre post i j ev))
            ( ECon
                d
                c
                (appendTys pre (j : post))
                (slotOrder slots)
                xs
                (pushSizeSubKos VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                (pushSizeSubEs sig VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
            )
    SCoerceSizeAppFun ::
        Value sig g v ->
        Step
            sig
            g
            (EApp (ECoerceSize v (SubFun tm mf mp s1 s2)) e)
            (ECoerceSize (EApp v (ECoerceSize e s1)) s2)
    SCloseCoCong ::
        Step sig (EType (KVal TSize) : g) body body' ->
        Step sig g (ECloseCo tgt body) (ECloseCo tgt body')
    SCloseCoCon ::
        FieldsReady ELit ord es ->
        Lookup plans c plan ->
        planMatchesArgs plan ord xs kos es :~: True ->
        Step
            sig
            g
            (ECloseCo (CCTCon d pre post plans) (ECon d c args ord xs kos es))
            (ECon d c (appendTys pre (TSizeInfty : post)) ord (pushCloseCoXs plan ord xs) (pushCloseCoKos plan ord kos) (pushCloseCoEs plan ord es))
    SForceCloseCo ::
        Value sig (EType (KVal TSize) : g) v ->
        Step
            sig
            g
            (EForce j ev (ECloseCo (CCTDelay mf fn) v))
            (EForce j (SOrdFinLt (SOrdUpLt j)) (substE Zero (typeRepl (TSizeUp j)) v))
    SAppCloseCo ::
        Value sig (EType (KVal TSize) : g) v ->
        Step
            sig
            g
            (EApp (ECloseCo (CCTArr tm mf mp a tgt) v) e)
            (ECloseCo tgt (EApp v (shiftE Zero e)))
    SPushRSizeOrdAppLt ::
        RCoHas sig g rco (TSizeArr (TSizeLt s i1 j1) r1) (TSizeArr (TSizeLt s i2 j2) r2) ->
        Step
            sig
            g
            (ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLt s i1 j1) b) rco) ev)
            (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLt s i1 j1) b) (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
    SPushRSizeOrdAppLe ::
        RCoHas sig g rco (TSizeArr (TSizeLe s i1 j1) r1) (TSizeArr (TSizeLe s i2 j2) r2) ->
        Step
            sig
            g
            (ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLe s i1 j1) b) rco) ev)
            (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLe s i1 j1) b) (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
    SPushRSizeSubApp ::
        RCoHas sig g rco (TSizeArr (TSizeSub a1 b1) r1) (TSizeArr (TSizeSub a2 b2) r2) ->
        Step
            sig
            g
            (ESizeSubApp (ECastR (ESizeSubLam a1 b1 e) rco) sc)
            (ECastR (ESizeSubApp (ESizeSubLam a1 b1 e) (SubCast sc (CoSym (CoSizeArrDom rco)))) (RCoSizeArrCod rco))
    SPushRForce ::
        DelayValue sig g v ->
        RCoHas sig g rco (TDelayed s mf1 i1 f1) (TDelayed s mf2 i2 f2) ->
        Step
            sig
            g
            (EForce j ev (ECastR v rco))
            (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))

-- | The reflexive and transitive closure of 'Step' in context @g@.
type StepsTo sig g = Star (Step sig g)

-- | A multi-step trace in which no intermediate expression has an outer cast.
type NonCastSteps :: Sig -> List Entry -> Expr -> Expr -> Type
data NonCastSteps sig g a b where
    NCSRefl :: NonCastSteps sig g a a
    NCSStep :: isCast a :~: False -> Step sig g a mid -> NonCastSteps sig g mid b -> NonCastSteps sig g a b
