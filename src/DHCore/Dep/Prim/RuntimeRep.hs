{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure runtime representation algebra for unboxed tuples, unboxed sums,
and representation-polymorphic kinds (@TYPE r@ and @CONSTRAINT r@).

This module defines the closed representation values ('RuntimeRepVal'),
open representation terms ('RuntimeRepTerm'), STG strictness and zero-bit
slot classification, exact compatibility with 'ExtUnliftedRep' and
'ExtPrimTy', and machine-checked soundness proofs. All definitions are
structurally total.

See Note [RuntimeRep representation model] and
Note [Unboxed field strictness and zero-bit slots].
-}
module DHCore.Dep.Prim.RuntimeRep (
    SortTyCon (..),
    eqSortTyCon,
    sameSortTyCon (..),
    LevityVal (..),
    eqLevityVal,
    sameLevityVal (..),
    ScalarRep (..),
    eqScalarRep,
    sameScalarRep (..),
    RuntimeRepVal (..),
    eqRuntimeRepVal,
    eqRuntimeRepVals,
    sameRuntimeRepVal (..),
    sameRuntimeRepVals (..),
    rrLiftedRep,
    rrUnliftedRep,
    rrZeroBitRep,
    rrLiftedSoloRep,
    rrIntRep,
    rrWordRep,
    rrInt8Rep,
    rrInt16Rep,
    rrInt32Rep,
    rrInt64Rep,
    rrWord8Rep,
    rrWord16Rep,
    rrWord32Rep,
    rrWord64Rep,
    rrAddrRep,
    rrFloatRep,
    rrDoubleRep,
    LevityTerm (..),
    RuntimeRepTerm (..),
    concreteLevity (..),
    concreteRep,
    concreteReps,
    isConcreteRep,
    embedLevity (..),
    embedRep,
    embedReps,
    concreteRepNat (..),
    concreteRepsNat (..),
    isConcreteRepNat (..),
    embedRepNat (..),
    embedRepsNat (..),
    isLiftedRep (..),
    isLiftedSoloRep (..),
    isZeroBitRep (..),
    allZeroBitReps (..),
    fieldIsStrict (..),
    binderAdmissibleForDepFun (..),
    binderAdmissibleForLazyLet (..),
    extUnliftedToRep (..),
    repToExtUnlifted (..),
    extPrimToRep (..),
    repSlots (..),
    repSlotsList (..),
    isEmptyRepList (..),
    sameSortTyConRefl,
    sameLevityValRefl,
    sameScalarRepRefl,
    sameRuntimeRepValRefl,
    sameRuntimeRepValsRefl,
    concreteLevityEmbed,
    concreteRepNatEmbed,
    concreteRepsNatEmbed,
    isConcreteNatEmbed,
    extUnliftedRepRoundtrip,
    extPrimRepIsStrict,
    liftedSoloIsStrict,
    liftedFieldIsLazy,
    fieldStrictComplement,
    depFunBinderIsLazy,
    zeroBitIffNoSlots,
    allZeroBitIffNoSlotsList,
) where

import DHCore.Dep.Prim.Ops (ExtPrimTy (..), ExtUnliftedRep (..), extPrimRep)
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [RuntimeRep representation model]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module models the closed representation algebra used by GHC's
@TYPE r@ and @CONSTRAINT r@ kinds:

  * 'SortTyCon' distinguishes @TYPE@ ('SortType') from @CONSTRAINT@
    ('SortConstraint'), preparing the unified @KRep SortTyCon Ty@ kind form.
  * 'LevityVal' distinguishes 'LevLifted' (@'Lifted@) from 'LevUnlifted'
    (@'Unlifted@).
  * 'RuntimeRepVal' models concrete representations: boxed pointers
    ('RRBoxed'), the 13 scalar machine representations ('RRScalar'),
    unboxed tuples ('RRTuple', with @ZeroBitRep = RRTuple []@ and
    @LiftedSoloRep = RRTuple [RRBoxed LevLifted]@), and unboxed sums
    ('RRSum').
  * 'LevityTerm' and 'RuntimeRepTerm' extend closed values with open
    variables so representation-polymorphic signatures (@forall r. TYPE r@
    and @forall l. TYPE (BoxedRep l)@) share the same AST while concrete
    binders and scrutinees check 'concreteRep'.

SIMD vector representations (@VecRep@) remain outside this algebra and fail
closed in the importer.
-}

{- Note [Unboxed field strictness and zero-bit slots]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In GHC STG and Dependent Core:

  * Only @RRBoxed LevLifted@ (@LiftedRep@) denotes a lazy, thunkable value.
    Every other 'RuntimeRepVal' — unlifted boxed pointers, scalar machine
    values, unboxed tuples (including @Solo# = RRTuple [RRBoxed LevLifted]@),
    and unboxed sums — is unlifted and evaluated strictly (call-by-value).
  * Therefore 'fieldIsStrict' holds iff @not (isLiftedRep r)@.
  * A 'DepFunTy' domain or lazy @let@ / @fix@ binder requires 'isLiftedRep'.
  * Zero-bit representations are exactly 'RRTuple' trees whose leaves are all
    zero-bit (in particular @ZeroBitRep = RRTuple []@, such as @(# #)@ and
    @State# s@). An unboxed sum carries a runtime tag and is never zero-bit.
  * 'repSlots' flattens nested 'RRTuple' layers and drops zero-bit leaves,
    giving the exact sequence of non-zero-bit STG value slots; 'zeroBitIffNoSlots'
    proves @isZeroBitRep r ~ isEmptyRepList (repSlots r)@.
-}

-- | Top-level kind head distinguishing @TYPE@ from @CONSTRAINT@.
data SortTyCon = SortType | SortConstraint
    deriving (Eq, Show)

-- | Decide equality of sort type constructors.
eqSortTyCon :: foreach (a :: SortTyCon) (b :: SortTyCon) -> Maybe (a :~: b)
eqSortTyCon SortType SortType = Just Refl
eqSortTyCon SortConstraint SortConstraint = Just Refl
eqSortTyCon _ _ = Nothing

-- | Boolean equality on sort type constructors.
sameSortTyCon :: SortTyCon -> SortTyCon -> Bool
sameSortTyCon SortType SortType = True
sameSortTyCon SortConstraint SortConstraint = True
sameSortTyCon _ _ = False

-- | Reflexivity of 'sameSortTyCon'.
sameSortTyConRefl :: foreach (s :: SortTyCon) -> sameSortTyCon s s :~: True
sameSortTyConRefl SortType = Refl
sameSortTyConRefl SortConstraint = Refl

-- | Concrete levity of a boxed pointer representation.
data LevityVal = LevLifted | LevUnlifted
    deriving (Eq, Show)

-- | Decide equality of levity values.
eqLevityVal :: foreach (a :: LevityVal) (b :: LevityVal) -> Maybe (a :~: b)
eqLevityVal LevLifted LevLifted = Just Refl
eqLevityVal LevUnlifted LevUnlifted = Just Refl
eqLevityVal _ _ = Nothing

-- | Boolean equality on levity values.
sameLevityVal :: LevityVal -> LevityVal -> Bool
sameLevityVal LevLifted LevLifted = True
sameLevityVal LevUnlifted LevUnlifted = True
sameLevityVal _ _ = False

-- | Reflexivity of 'sameLevityVal'.
sameLevityValRefl :: foreach (l :: LevityVal) -> sameLevityVal l l :~: True
sameLevityValRefl LevLifted = Refl
sameLevityValRefl LevUnlifted = Refl

-- | Concrete scalar machine representations matching GHC's simple @RuntimeRep@ constructors.
data ScalarRep
    = SIntRep
    | SWordRep
    | SInt8Rep
    | SInt16Rep
    | SInt32Rep
    | SInt64Rep
    | SWord8Rep
    | SWord16Rep
    | SWord32Rep
    | SWord64Rep
    | SAddrRep
    | SFloatRep
    | SDoubleRep
    deriving (Eq, Show)

-- | Decide equality of scalar machine representations.
eqScalarRep :: foreach (a :: ScalarRep) (b :: ScalarRep) -> Maybe (a :~: b)
eqScalarRep SIntRep SIntRep = Just Refl
eqScalarRep SWordRep SWordRep = Just Refl
eqScalarRep SInt8Rep SInt8Rep = Just Refl
eqScalarRep SInt16Rep SInt16Rep = Just Refl
eqScalarRep SInt32Rep SInt32Rep = Just Refl
eqScalarRep SInt64Rep SInt64Rep = Just Refl
eqScalarRep SWord8Rep SWord8Rep = Just Refl
eqScalarRep SWord16Rep SWord16Rep = Just Refl
eqScalarRep SWord32Rep SWord32Rep = Just Refl
eqScalarRep SWord64Rep SWord64Rep = Just Refl
eqScalarRep SAddrRep SAddrRep = Just Refl
eqScalarRep SFloatRep SFloatRep = Just Refl
eqScalarRep SDoubleRep SDoubleRep = Just Refl
eqScalarRep _ _ = Nothing

-- | Boolean equality on scalar machine representations.
sameScalarRep :: ScalarRep -> ScalarRep -> Bool
sameScalarRep SIntRep SIntRep = True
sameScalarRep SWordRep SWordRep = True
sameScalarRep SInt8Rep SInt8Rep = True
sameScalarRep SInt16Rep SInt16Rep = True
sameScalarRep SInt32Rep SInt32Rep = True
sameScalarRep SInt64Rep SInt64Rep = True
sameScalarRep SWord8Rep SWord8Rep = True
sameScalarRep SWord16Rep SWord16Rep = True
sameScalarRep SWord32Rep SWord32Rep = True
sameScalarRep SWord64Rep SWord64Rep = True
sameScalarRep SAddrRep SAddrRep = True
sameScalarRep SFloatRep SFloatRep = True
sameScalarRep SDoubleRep SDoubleRep = True
sameScalarRep _ _ = False

-- | Reflexivity of 'sameScalarRep'.
sameScalarRepRefl :: foreach (s :: ScalarRep) -> sameScalarRep s s :~: True
sameScalarRepRefl SIntRep = Refl
sameScalarRepRefl SWordRep = Refl
sameScalarRepRefl SInt8Rep = Refl
sameScalarRepRefl SInt16Rep = Refl
sameScalarRepRefl SInt32Rep = Refl
sameScalarRepRefl SInt64Rep = Refl
sameScalarRepRefl SWord8Rep = Refl
sameScalarRepRefl SWord16Rep = Refl
sameScalarRepRefl SWord32Rep = Refl
sameScalarRepRefl SWord64Rep = Refl
sameScalarRepRefl SAddrRep = Refl
sameScalarRepRefl SFloatRep = Refl
sameScalarRepRefl SDoubleRep = Refl

-- | Concrete GHC @RuntimeRep@ value.
data RuntimeRepVal
    = RRBoxed LevityVal
    | RRScalar ScalarRep
    | RRTuple (List RuntimeRepVal)
    | RRSum (List RuntimeRepVal)
    deriving (Eq, Show)

-- | Decide equality of concrete runtime representations.
eqRuntimeRepVal :: foreach (a :: RuntimeRepVal) (b :: RuntimeRepVal) -> Maybe (a :~: b)
eqRuntimeRepVal (RRBoxed l1) (RRBoxed l2) = case eqLevityVal l1 l2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRuntimeRepVal (RRScalar s1) (RRScalar s2) = case eqScalarRep s1 s2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRuntimeRepVal (RRTuple xs) (RRTuple ys) = case eqRuntimeRepVals xs ys of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRuntimeRepVal (RRSum xs) (RRSum ys) = case eqRuntimeRepVals xs ys of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRuntimeRepVal _ _ = Nothing

-- | Decide equality of lists of concrete runtime representations.
eqRuntimeRepVals :: foreach (xs :: List RuntimeRepVal) (ys :: List RuntimeRepVal) -> Maybe (xs :~: ys)
eqRuntimeRepVals [] [] = Just Refl
eqRuntimeRepVals (x : xs) (y : ys) = case eqRuntimeRepVal x y of
    Just Refl -> case eqRuntimeRepVals xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRuntimeRepVals _ _ = Nothing

-- | Boolean equality on concrete runtime representations.
sameRuntimeRepVal :: RuntimeRepVal -> RuntimeRepVal -> Bool
sameRuntimeRepVal (RRBoxed l1) (RRBoxed l2) = sameLevityVal l1 l2
sameRuntimeRepVal (RRScalar s1) (RRScalar s2) = sameScalarRep s1 s2
sameRuntimeRepVal (RRTuple xs) (RRTuple ys) = sameRuntimeRepVals xs ys
sameRuntimeRepVal (RRSum xs) (RRSum ys) = sameRuntimeRepVals xs ys
sameRuntimeRepVal _ _ = False

-- | Boolean equality on lists of concrete runtime representations.
sameRuntimeRepVals :: List RuntimeRepVal -> List RuntimeRepVal -> Bool
sameRuntimeRepVals [] [] = True
sameRuntimeRepVals (x : xs) (y : ys) = andBool (sameRuntimeRepVal x y) (sameRuntimeRepVals xs ys)
sameRuntimeRepVals _ _ = False

-- | Reflexivity of 'sameRuntimeRepVal'.
sameRuntimeRepValRefl :: foreach (r :: RuntimeRepVal) -> sameRuntimeRepVal r r :~: True
sameRuntimeRepValRefl (RRBoxed l) = sameLevityValRefl l
sameRuntimeRepValRefl (RRScalar s) = sameScalarRepRefl s
sameRuntimeRepValRefl (RRTuple xs) = sameRuntimeRepValsRefl xs
sameRuntimeRepValRefl (RRSum xs) = sameRuntimeRepValsRefl xs

-- | Reflexivity of 'sameRuntimeRepVals'.
sameRuntimeRepValsRefl :: foreach (xs :: List RuntimeRepVal) -> sameRuntimeRepVals xs xs :~: True
sameRuntimeRepValsRefl [] = Refl
sameRuntimeRepValsRefl (x : xs) = case sameRuntimeRepValRefl x of
    Refl -> sameRuntimeRepValsRefl xs

-- | Standard @LiftedRep = 'BoxedRep 'Lifted@.
rrLiftedRep :: RuntimeRepVal
rrLiftedRep = RRBoxed LevLifted

-- | Standard @UnliftedRep = 'BoxedRep 'Unlifted@.
rrUnliftedRep :: RuntimeRepVal
rrUnliftedRep = RRBoxed LevUnlifted

-- | Standard @ZeroBitRep = 'TupleRep '[]@.
rrZeroBitRep :: RuntimeRepVal
rrZeroBitRep = RRTuple []

-- | Standard unboxed 1-tuple of a lifted value (@'TupleRep '['LiftedRep]@).
rrLiftedSoloRep :: RuntimeRepVal
rrLiftedSoloRep = RRTuple [rrLiftedRep]

-- | Scalar @IntRep@.
rrIntRep :: RuntimeRepVal
rrIntRep = RRScalar SIntRep

-- | Scalar @WordRep@.
rrWordRep :: RuntimeRepVal
rrWordRep = RRScalar SWordRep

-- | Scalar @Int8Rep@.
rrInt8Rep :: RuntimeRepVal
rrInt8Rep = RRScalar SInt8Rep

-- | Scalar @Int16Rep@.
rrInt16Rep :: RuntimeRepVal
rrInt16Rep = RRScalar SInt16Rep

-- | Scalar @Int32Rep@.
rrInt32Rep :: RuntimeRepVal
rrInt32Rep = RRScalar SInt32Rep

-- | Scalar @Int64Rep@.
rrInt64Rep :: RuntimeRepVal
rrInt64Rep = RRScalar SInt64Rep

-- | Scalar @Word8Rep@.
rrWord8Rep :: RuntimeRepVal
rrWord8Rep = RRScalar SWord8Rep

-- | Scalar @Word16Rep@.
rrWord16Rep :: RuntimeRepVal
rrWord16Rep = RRScalar SWord16Rep

-- | Scalar @Word32Rep@.
rrWord32Rep :: RuntimeRepVal
rrWord32Rep = RRScalar SWord32Rep

-- | Scalar @Word64Rep@.
rrWord64Rep :: RuntimeRepVal
rrWord64Rep = RRScalar SWord64Rep

-- | Scalar @AddrRep@.
rrAddrRep :: RuntimeRepVal
rrAddrRep = RRScalar SAddrRep

-- | Scalar @FloatRep@.
rrFloatRep :: RuntimeRepVal
rrFloatRep = RRScalar SFloatRep

-- | Scalar @DoubleRep@.
rrDoubleRep :: RuntimeRepVal
rrDoubleRep = RRScalar SDoubleRep

-- ---------------------------------------------------------------------------
-- Open representation terms (supporting representation and levity polymorphism)
-- ---------------------------------------------------------------------------

-- | Open levity term parameterized by a levity variable type @v@.
data LevityTerm v
    = LTCon LevityVal
    | LTVar v
    deriving (Eq, Show)

-- | Open runtime representation term parameterized by a variable type @v@.
data RuntimeRepTerm v
    = RTBoxed (LevityTerm v)
    | RTScalar ScalarRep
    | RTTuple (List (RuntimeRepTerm v))
    | RTSum (List (RuntimeRepTerm v))
    | RTVar v
    deriving (Eq, Show)

-- | Extract a concrete 'LevityVal' if the levity term contains no variables.
concreteLevity :: forall v. LevityTerm v -> Maybe LevityVal
concreteLevity (LTCon l) = Just l
concreteLevity (LTVar _) = Nothing

-- | Wrap a concrete levity inside 'RRBoxed'.
wrapBoxed :: Maybe LevityVal -> Maybe RuntimeRepVal
wrapBoxed (Just l) = Just (RRBoxed l)
wrapBoxed Nothing = Nothing

-- | Wrap a concrete element list inside 'RRTuple'.
wrapTuple :: Maybe (List RuntimeRepVal) -> Maybe RuntimeRepVal
wrapTuple (Just rvs) = Just (RRTuple rvs)
wrapTuple Nothing = Nothing

-- | Wrap a concrete arm list inside 'RRSum'.
wrapSum :: Maybe (List RuntimeRepVal) -> Maybe RuntimeRepVal
wrapSum (Just rvs) = Just (RRSum rvs)
wrapSum Nothing = Nothing

-- | Combine a concrete head representation and concrete tail list.
consMaybeRep :: Maybe RuntimeRepVal -> Maybe (List RuntimeRepVal) -> Maybe (List RuntimeRepVal)
consMaybeRep (Just rv) (Just rvs) = Just (rv : rvs)
consMaybeRep _ _ = Nothing

-- | Whether a 'Maybe RuntimeRepVal' holds a concrete value.
isJustRep :: Maybe RuntimeRepVal -> Bool
isJustRep (Just _) = True
isJustRep Nothing = False

-- | Extract a concrete 'RuntimeRepVal' if the representation term contains no variables.
concreteRep :: forall v. RuntimeRepTerm v -> Maybe RuntimeRepVal
concreteRep (RTBoxed lt) = wrapBoxed (concreteLevity @v lt)
concreteRep (RTScalar s) = Just (RRScalar s)
concreteRep (RTTuple rs) = wrapTuple (concreteReps @v rs)
concreteRep (RTSum rs) = wrapSum (concreteReps @v rs)
concreteRep (RTVar _) = Nothing

-- | Extract a concrete list of runtime representations.
concreteReps :: forall v. List (RuntimeRepTerm v) -> Maybe (List RuntimeRepVal)
concreteReps [] = Just []
concreteReps (r : rs) = consMaybeRep (concreteRep @v r) (concreteReps @v rs)

-- | Whether an open representation term is concrete (has no representation or levity variables).
isConcreteRep :: forall v. RuntimeRepTerm v -> Bool
isConcreteRep r = isJustRep (concreteRep @v r)

-- | Embed a closed 'LevityVal' into an open 'LevityTerm'.
embedLevity :: forall v. LevityVal -> LevityTerm v
embedLevity l = LTCon l

-- | Embed a closed 'RuntimeRepVal' into an open 'RuntimeRepTerm'.
embedRep :: forall v. RuntimeRepVal -> RuntimeRepTerm v
embedRep (RRBoxed l) = RTBoxed (LTCon l)
embedRep (RRScalar s) = RTScalar s
embedRep (RRTuple rs) = RTTuple (embedReps @v rs)
embedRep (RRSum rs) = RTSum (embedReps @v rs)

-- | Embed a list of closed runtime representations into open terms.
embedReps :: forall v. List RuntimeRepVal -> List (RuntimeRepTerm v)
embedReps [] = []
embedReps (r : rs) = embedRep @v r : embedReps @v rs

-- | Extracting a concrete levity from an embedded value recovers it exactly.
concreteLevityEmbed :: forall v. foreach (l :: LevityVal) -> concreteLevity @v (embedLevity @v l) :~: Just l
concreteLevityEmbed LevLifted = Refl
concreteLevityEmbed LevUnlifted = Refl

-- | Extract a concrete 'RuntimeRepVal' from a kernel de Bruijn representation term.
concreteRepNat :: RuntimeRepTerm Nat -> Maybe RuntimeRepVal
concreteRepNat (RTBoxed lt) = wrapBoxed (concreteLevity @Nat lt)
concreteRepNat (RTScalar s) = Just (RRScalar s)
concreteRepNat (RTTuple rs) = wrapTuple (concreteRepsNat rs)
concreteRepNat (RTSum rs) = wrapSum (concreteRepsNat rs)
concreteRepNat (RTVar _) = Nothing

-- | Extract a concrete list from kernel de Bruijn representation terms.
concreteRepsNat :: List (RuntimeRepTerm Nat) -> Maybe (List RuntimeRepVal)
concreteRepsNat [] = Just []
concreteRepsNat (r : rs) = consMaybeRep (concreteRepNat r) (concreteRepsNat rs)

-- | Whether a kernel de Bruijn representation term is concrete.
isConcreteRepNat :: RuntimeRepTerm Nat -> Bool
isConcreteRepNat r = isJustRep (concreteRepNat r)

-- | Embed a closed 'RuntimeRepVal' into a kernel de Bruijn representation term.
embedRepNat :: RuntimeRepVal -> RuntimeRepTerm Nat
embedRepNat (RRBoxed l) = RTBoxed (LTCon l)
embedRepNat (RRScalar s) = RTScalar s
embedRepNat (RRTuple rs) = RTTuple (embedRepsNat rs)
embedRepNat (RRSum rs) = RTSum (embedRepsNat rs)

-- | Embed a list of closed runtime representations into kernel de Bruijn terms.
embedRepsNat :: List RuntimeRepVal -> List (RuntimeRepTerm Nat)
embedRepsNat [] = []
embedRepsNat (r : rs) = embedRepNat r : embedRepsNat rs

-- | Extracting a concrete representation from an embedded kernel term recovers it exactly.
concreteRepNatEmbed :: foreach (r :: RuntimeRepVal) -> concreteRepNat (embedRepNat r) :~: Just r
concreteRepNatEmbed (RRBoxed LevLifted) = Refl
concreteRepNatEmbed (RRBoxed LevUnlifted) = Refl
concreteRepNatEmbed (RRScalar _) = Refl
concreteRepNatEmbed (RRTuple rs) = case concreteRepsNatEmbed rs of
    Refl -> Refl
concreteRepNatEmbed (RRSum rs) = case concreteRepsNatEmbed rs of
    Refl -> Refl

-- | Extracting a concrete list from embedded kernel terms recovers it exactly.
concreteRepsNatEmbed :: foreach (rs :: List RuntimeRepVal) -> concreteRepsNat (embedRepsNat rs) :~: Just rs
concreteRepsNatEmbed [] = Refl
concreteRepsNatEmbed (r : rs) = case concreteRepNatEmbed r of
    Refl -> case concreteRepsNatEmbed rs of
        Refl -> Refl

-- | Every embedded closed 'RuntimeRepVal' satisfies 'isConcreteRepNat'.
isConcreteNatEmbed :: foreach (r :: RuntimeRepVal) -> isConcreteRepNat (embedRepNat r) :~: True
isConcreteNatEmbed r = case concreteRepNatEmbed r of
    Refl -> Refl

-- ---------------------------------------------------------------------------
-- Levity, strictness, zero-bit slots, and ExtUnliftedRep compatibility
-- ---------------------------------------------------------------------------

-- | Whether a concrete representation is the lifted boxed representation (@LiftedRep@).
isLiftedRep :: RuntimeRepVal -> Bool
isLiftedRep (RRBoxed LevLifted) = True
isLiftedRep _ = False

-- | Whether a concrete representation is the unboxed 1-tuple of a lifted value (@Solo#@).
isLiftedSoloRep :: RuntimeRepVal -> Bool
isLiftedSoloRep (RRTuple [RRBoxed LevLifted]) = True
isLiftedSoloRep _ = False

-- | Whether a concrete representation occupies zero runtime STG slots.
isZeroBitRep :: RuntimeRepVal -> Bool
isZeroBitRep (RRTuple rs) = allZeroBitReps rs
isZeroBitRep _ = False

-- | Strict Boolean conjunction used in zero-bit and slot-emptiness proofs.
andBool :: Bool -> Bool -> Bool
andBool True b = b
andBool False _ = False

-- | Whether every element of a representation list is zero-bit.
allZeroBitReps :: List RuntimeRepVal -> Bool
allZeroBitReps [] = True
allZeroBitReps (r : rs) = andBool (isZeroBitRep r) (allZeroBitReps rs)

-- | Whether a value with this representation evaluates strictly (call-by-value).
fieldIsStrict :: RuntimeRepVal -> Bool
fieldIsStrict (RRBoxed LevLifted) = False
fieldIsStrict _ = True

-- | Whether a binder with this representation is admissible as a @DepFunTy@ domain.
binderAdmissibleForDepFun :: RuntimeRepVal -> Bool
binderAdmissibleForDepFun r = isLiftedRep r

-- | Whether a binder with this representation is admissible for a lazy @let@ or @fix@.
binderAdmissibleForLazyLet :: RuntimeRepVal -> Bool
binderAdmissibleForLazyLet r = isLiftedRep r

-- | Map an 'ExtUnliftedRep' from "DHCore.Dep.Prim.Ops" to its exact 'RuntimeRepVal'.
extUnliftedToRep :: ExtUnliftedRep -> RuntimeRepVal
extUnliftedToRep EIntRep = RRScalar SIntRep
extUnliftedToRep EWordRep = RRScalar SWordRep
extUnliftedToRep EFloatRep = RRScalar SFloatRep
extUnliftedToRep EDoubleRep = RRScalar SDoubleRep
extUnliftedToRep EBoxedUnliftedRep = RRBoxed LevUnlifted
extUnliftedToRep EZeroBitRep = RRTuple []
extUnliftedToRep ELiftedSoloRep = RRTuple [RRBoxed LevLifted]
extUnliftedToRep EAddrRep = RRScalar SAddrRep
extUnliftedToRep EInt8Rep = RRScalar SInt8Rep
extUnliftedToRep EInt16Rep = RRScalar SInt16Rep
extUnliftedToRep EInt32Rep = RRScalar SInt32Rep
extUnliftedToRep EInt64Rep = RRScalar SInt64Rep
extUnliftedToRep EWord8Rep = RRScalar SWord8Rep
extUnliftedToRep EWord16Rep = RRScalar SWord16Rep
extUnliftedToRep EWord32Rep = RRScalar SWord32Rep
extUnliftedToRep EWord64Rep = RRScalar SWord64Rep

-- | Recover an 'ExtUnliftedRep' from a 'RuntimeRepVal' when it denotes one of the 16 unlifted primitive reps.
repToExtUnlifted :: RuntimeRepVal -> Maybe ExtUnliftedRep
repToExtUnlifted (RRBoxed LevUnlifted) = Just EBoxedUnliftedRep
repToExtUnlifted (RRScalar SIntRep) = Just EIntRep
repToExtUnlifted (RRScalar SWordRep) = Just EWordRep
repToExtUnlifted (RRScalar SFloatRep) = Just EFloatRep
repToExtUnlifted (RRScalar SDoubleRep) = Just EDoubleRep
repToExtUnlifted (RRScalar SAddrRep) = Just EAddrRep
repToExtUnlifted (RRScalar SInt8Rep) = Just EInt8Rep
repToExtUnlifted (RRScalar SInt16Rep) = Just EInt16Rep
repToExtUnlifted (RRScalar SInt32Rep) = Just EInt32Rep
repToExtUnlifted (RRScalar SInt64Rep) = Just EInt64Rep
repToExtUnlifted (RRScalar SWord8Rep) = Just EWord8Rep
repToExtUnlifted (RRScalar SWord16Rep) = Just EWord16Rep
repToExtUnlifted (RRScalar SWord32Rep) = Just EWord32Rep
repToExtUnlifted (RRScalar SWord64Rep) = Just EWord64Rep
repToExtUnlifted (RRTuple []) = Just EZeroBitRep
repToExtUnlifted (RRTuple [RRBoxed LevLifted]) = Just ELiftedSoloRep
repToExtUnlifted _ = Nothing

-- | Exact 'RuntimeRepVal' of an extended primitive type.
extPrimToRep :: ExtPrimTy -> RuntimeRepVal
extPrimToRep p = extUnliftedToRep (extPrimRep p)

-- | Append two representation lists.
appendReps :: List RuntimeRepVal -> List RuntimeRepVal -> List RuntimeRepVal
appendReps [] ys = ys
appendReps (x : xs) ys = x : appendReps xs ys

-- | Flatten nested 'RRTuple' layers and drop zero-bit leaves to obtain exact STG value slots.
repSlots :: RuntimeRepVal -> List RuntimeRepVal
repSlots (RRTuple rs) = repSlotsList rs
repSlots r = [r]

-- | Flatten a list of representations into non-zero-bit STG value slots.
repSlotsList :: List RuntimeRepVal -> List RuntimeRepVal
repSlotsList [] = []
repSlotsList (r : rs) = appendReps (repSlots r) (repSlotsList rs)

-- | Whether a representation list is empty.
isEmptyRepList :: List RuntimeRepVal -> Bool
isEmptyRepList [] = True
isEmptyRepList (_ : _) = False

-- ---------------------------------------------------------------------------
-- Machine-checked soundness and compatibility proofs
-- ---------------------------------------------------------------------------

-- | Mapping 'ExtUnliftedRep' into 'RuntimeRepVal' and back is an exact left inverse.
extUnliftedRepRoundtrip :: foreach (u :: ExtUnliftedRep) -> repToExtUnlifted (extUnliftedToRep u) :~: Just u
extUnliftedRepRoundtrip EIntRep = Refl
extUnliftedRepRoundtrip EWordRep = Refl
extUnliftedRepRoundtrip EFloatRep = Refl
extUnliftedRepRoundtrip EDoubleRep = Refl
extUnliftedRepRoundtrip EBoxedUnliftedRep = Refl
extUnliftedRepRoundtrip EZeroBitRep = Refl
extUnliftedRepRoundtrip ELiftedSoloRep = Refl
extUnliftedRepRoundtrip EAddrRep = Refl
extUnliftedRepRoundtrip EInt8Rep = Refl
extUnliftedRepRoundtrip EInt16Rep = Refl
extUnliftedRepRoundtrip EInt32Rep = Refl
extUnliftedRepRoundtrip EInt64Rep = Refl
extUnliftedRepRoundtrip EWord8Rep = Refl
extUnliftedRepRoundtrip EWord16Rep = Refl
extUnliftedRepRoundtrip EWord32Rep = Refl
extUnliftedRepRoundtrip EWord64Rep = Refl

-- | Every extended primitive type has a strictly evaluated (unlifted) representation.
extPrimRepIsStrict :: foreach (p :: ExtPrimTy) -> fieldIsStrict (extPrimToRep p) :~: True
extPrimRepIsStrict EPInt = Refl
extPrimRepIsStrict EPChar = Refl
extPrimRepIsStrict EPWord = Refl
extPrimRepIsStrict EPFloat = Refl
extPrimRepIsStrict EPDouble = Refl
extPrimRepIsStrict EPByteArray = Refl
extPrimRepIsStrict EPUnit = Refl
extPrimRepIsStrict EPAddr = Refl
extPrimRepIsStrict EPInt8 = Refl
extPrimRepIsStrict EPInt16 = Refl
extPrimRepIsStrict EPInt32 = Refl
extPrimRepIsStrict EPInt64 = Refl
extPrimRepIsStrict EPWord8 = Refl
extPrimRepIsStrict EPWord16 = Refl
extPrimRepIsStrict EPWord32 = Refl
extPrimRepIsStrict EPWord64 = Refl

-- | Unboxed @Solo#@ itself is strict (unlifted), while its inner lifted field is lazy.
liftedSoloIsStrict :: fieldIsStrict (RRTuple [RRBoxed LevLifted]) :~: True
liftedSoloIsStrict = Refl

-- | A lifted field inside an unboxed tuple or sum evaluates lazily.
liftedFieldIsLazy :: fieldIsStrict (RRBoxed LevLifted) :~: False
liftedFieldIsLazy = Refl

-- | Field strictness is the exact Boolean complement of 'isLiftedRep'.
fieldStrictComplement :: foreach (r :: RuntimeRepVal) -> fieldIsStrict r :~: not (isLiftedRep r)
fieldStrictComplement (RRBoxed LevLifted) = Refl
fieldStrictComplement (RRBoxed LevUnlifted) = Refl
fieldStrictComplement (RRScalar _) = Refl
fieldStrictComplement (RRTuple _) = Refl
fieldStrictComplement (RRSum _) = Refl

-- | Every representation admissible as a @DepFunTy@ domain is lazy (not strict).
depFunBinderIsLazy :: foreach (r :: RuntimeRepVal) -> binderAdmissibleForDepFun r :~: True -> fieldIsStrict r :~: False
depFunBinderIsLazy (RRBoxed LevLifted) Refl = Refl
depFunBinderIsLazy (RRBoxed LevUnlifted) eq = case eq of {}
depFunBinderIsLazy (RRScalar _) eq = case eq of {}
depFunBinderIsLazy (RRTuple _) eq = case eq of {}
depFunBinderIsLazy (RRSum _) eq = case eq of {}

-- | Appending two lists is empty iff both lists are empty.
isEmptyAppend ::
    foreach (xs :: List RuntimeRepVal) (ys :: List RuntimeRepVal) ->
    isEmptyRepList (appendReps xs ys) :~: andBool (isEmptyRepList xs) (isEmptyRepList ys)
isEmptyAppend [] _ = Refl
isEmptyAppend (_ : _) _ = Refl

-- | A representation is zero-bit iff its flattened STG slot list is empty.
zeroBitIffNoSlots :: foreach (r :: RuntimeRepVal) -> isZeroBitRep r :~: isEmptyRepList (repSlots r)
zeroBitIffNoSlots (RRBoxed _) = Refl
zeroBitIffNoSlots (RRScalar _) = Refl
zeroBitIffNoSlots (RRTuple rs) = allZeroBitIffNoSlotsList rs
zeroBitIffNoSlots (RRSum _) = Refl

-- | A list of representations is all zero-bit iff its flattened STG slot list is empty.
allZeroBitIffNoSlotsList ::
    foreach (rs :: List RuntimeRepVal) ->
    allZeroBitReps rs :~: isEmptyRepList (repSlotsList rs)
allZeroBitIffNoSlotsList [] = Refl
allZeroBitIffNoSlotsList (r : rs) =
    case zeroBitIffNoSlots r of
        Refl -> case allZeroBitIffNoSlotsList rs of
            Refl -> case isEmptyAppend (repSlots r) (repSlotsList rs) of
                Refl -> Refl
