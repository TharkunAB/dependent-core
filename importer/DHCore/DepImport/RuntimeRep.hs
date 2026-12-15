{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Fail-closed recognition of GHC @RuntimeRep@, @Levity@, @TYPE r@,
@CONSTRAINT r@, and unboxed tuple/sum types and constructors.

This module translates GHC Core representation kinds and unboxed aggregate
types into the pure representation algebra in "DHCore.Dep.Prim.RuntimeRep",
and enforces the @ConcreteRep@ and @LiftedRep@ invariants from Dependent Core
(§§3.1, 3.3, 6.2, 6.4).

This module imports the GHC API and belongs strictly under @importer/@ so
that the standalone checker executable never links @libHSghc@.
-}
module DHCore.DepImport.RuntimeRep (
    RecognizedKind (..),
    UnboxedTyInfo (..),
    UnboxedConInfo (..),
    recognizeLevity,
    recognizeRuntimeRep,
    splitTypeOrConstraintKind,
    recognizeKindRep,
    recognizeUnboxedTy,
    recognizeUnboxedDataCon,
    checkConcreteRep,
    checkConcreteTypeRep,
    checkLiftedBinderRep,
) where

import DHCore.Dep.Prim.RuntimeRep (
    LevityTerm (..),
    LevityVal (..),
    RuntimeRepTerm (..),
    RuntimeRepVal (..),
    ScalarRep (..),
    SortTyCon (..),
    concreteRep,
    isLiftedRep,
 )
import GHC.Builtin.WiredIn.Prim (
    cONSTRAINTTyCon,
    statePrimTyCon,
    tYPETyCon,
 )
import GHC.Builtin.WiredIn.Types (
    addrRepDataConTy,
    boxedRepDataConTyCon,
    doubleRepDataConTy,
    floatRepDataConTy,
    int16RepDataConTy,
    int32RepDataConTy,
    int64RepDataConTy,
    int8RepDataConTy,
    intRepDataConTy,
    levityTy,
    levityTyCon,
    liftedDataConTyCon,
    promotedConsDataCon,
    promotedNilDataCon,
    runtimeRepTy,
    runtimeRepTyCon,
    sumRepDataConTyCon,
    tupleRepDataConTyCon,
    unliftedDataConTyCon,
    vecRepDataConTyCon,
    word16RepDataConTy,
    word32RepDataConTy,
    word64RepDataConTy,
    word8RepDataConTy,
    wordRepDataConTy,
 )
import GHC.Core.DataCon (
    DataCon,
    dataConSourceArity,
    dataConTagZ,
    dataConTyCon,
    isUnboxedSumDataCon,
    isUnboxedTupleDataCon,
 )
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep qualified as R
import GHC.Core.TyCon (isUnboxedSumTyCon, isUnboxedTupleTyCon, tyConArity)
import GHC.Core.Type (coreView, typeKind)
import GHC.Types.Var (TyVar, tyVarKind)
import GHC.Utils.Outputable (Outputable, ppr, showSDocUnsafe)

{- Note [Fail-closed RuntimeRep and unboxed aggregate recognition]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC expands @Type = TYPE LiftedRep@, @Constraint = CONSTRAINT LiftedRep@,
@LiftedRep = 'BoxedRep 'Lifted@, @UnliftedRep = 'BoxedRep 'Unlifted@, and
@ZeroBitRep = 'TupleRep '[]@ through 'coreView'.

Every recognizer in this module peels synonyms via 'coreView' and fails closed
on:
  * SIMD vector representations (@VecRep@);
  * type-family or unknown expressions of kind @RuntimeRep@ or @Levity@;
  * open representation or levity variables where a concrete representation
    is required ('checkConcreteRep', 'checkConcreteTypeRep');
  * any non-lifted representation where Dependent Core requires @LiftedRep@
    ('checkLiftedBinderRep', covering @DepFunTy@ domains and lazy @let@/@fix@
    binders).
-}

-- | Classification of a recognized GHC Core kind in the representation hierarchy.
data RecognizedKind
    = RKRep SortTyCon (RuntimeRepTerm TyVar)
    | RKRuntimeRep
    | RKLevity
    deriving (Eq)

-- | Recognized unboxed aggregate or zero-bit state primitive type application.
data UnboxedTyInfo
    = UTTuple Int [RuntimeRepTerm TyVar] [R.Type]
    | UTSum Int [RuntimeRepTerm TyVar] [R.Type]
    | UTState R.Type

-- | Recognized unboxed tuple or sum data constructor (arity and zero-based sum tag).
data UnboxedConInfo
    = UCTupleCon Int
    | UCSumCon Int Int
    deriving (Eq, Show)

pp :: (Outputable a) => a -> String
pp = showSDocUnsafe . ppr

-- | Unwrap all outer type synonyms via 'coreView'.
unwrapSyn :: R.Type -> R.Type
unwrapSyn ty = maybe ty unwrapSyn (coreView ty)

-- | Recognize a GHC Core type of kind @Levity@ (concrete or open variable).
recognizeLevity :: R.Type -> Either String (LevityTerm TyVar)
recognizeLevity ty0 = case unwrapSyn ty0 of
    R.TyConApp tc []
        | tc == liftedDataConTyCon -> Right (LTCon LevLifted)
        | tc == unliftedDataConTyCon -> Right (LTCon LevUnlifted)
    R.TyVarTy v
        | tyVarKind v `eqType` levityTy -> Right (LTVar v)
        | otherwise -> Left ("levity variable has unexpected kind: " ++ pp v)
    other -> Left ("unsupported Levity type: " ++ pp other)

-- | Recognize a GHC Core promoted list of @RuntimeRep@ arguments.
recognizeRepList :: R.Type -> Either String [RuntimeRepTerm TyVar]
recognizeRepList ty0 = case unwrapSyn ty0 of
    R.TyConApp tc [k]
        | tc == promotedNilDataCon && k `eqType` runtimeRepTy -> Right []
    R.TyConApp tc [k, hd, tl]
        | tc == promotedConsDataCon && k `eqType` runtimeRepTy -> do
            r <- recognizeRuntimeRep hd
            rs <- recognizeRepList tl
            Right (r : rs)
    other -> Left ("unsupported RuntimeRep list: " ++ pp other)

-- | Recognize one of the 13 wired-in scalar @RuntimeRep@ constructors.
recognizeScalarRepTy :: R.Type -> Maybe ScalarRep
recognizeScalarRepTy ty
    | ty `eqType` intRepDataConTy = Just SIntRep
    | ty `eqType` wordRepDataConTy = Just SWordRep
    | ty `eqType` int8RepDataConTy = Just SInt8Rep
    | ty `eqType` int16RepDataConTy = Just SInt16Rep
    | ty `eqType` int32RepDataConTy = Just SInt32Rep
    | ty `eqType` int64RepDataConTy = Just SInt64Rep
    | ty `eqType` word8RepDataConTy = Just SWord8Rep
    | ty `eqType` word16RepDataConTy = Just SWord16Rep
    | ty `eqType` word32RepDataConTy = Just SWord32Rep
    | ty `eqType` word64RepDataConTy = Just SWord64Rep
    | ty `eqType` addrRepDataConTy = Just SAddrRep
    | ty `eqType` floatRepDataConTy = Just SFloatRep
    | ty `eqType` doubleRepDataConTy = Just SDoubleRep
    | otherwise = Nothing

-- | Recognize a GHC Core type of kind @RuntimeRep@ (concrete or open variable).
recognizeRuntimeRep :: R.Type -> Either String (RuntimeRepTerm TyVar)
recognizeRuntimeRep ty0 =
    let ty = unwrapSyn ty0
     in case recognizeScalarRepTy ty of
            Just s -> Right (RTScalar s)
            Nothing -> case ty of
                R.TyVarTy v
                    | tyVarKind v `eqType` runtimeRepTy -> Right (RTVar v)
                    | otherwise -> Left ("RuntimeRep variable has unexpected kind: " ++ pp v)
                R.TyConApp tc [l]
                    | tc == boxedRepDataConTyCon -> RTBoxed <$> recognizeLevity l
                R.TyConApp tc [rs]
                    | tc == tupleRepDataConTyCon -> RTTuple <$> recognizeRepList rs
                    | tc == sumRepDataConTyCon -> RTSum <$> recognizeRepList rs
                R.TyConApp tc _
                    | tc == vecRepDataConTyCon -> Left ("unsupported SIMD vector RuntimeRep (VecRep): " ++ pp ty)
                _ -> Left ("unsupported RuntimeRep: " ++ pp ty)

-- | Split a @TYPE r@ or @CONSTRAINT r@ kind into its sort head and representation term.
splitTypeOrConstraintKind :: R.Kind -> Either String (SortTyCon, RuntimeRepTerm TyVar)
splitTypeOrConstraintKind k0 = case unwrapSyn k0 of
    R.TyConApp tc [rep]
        | tc == tYPETyCon -> (SortType,) <$> recognizeRuntimeRep rep
        | tc == cONSTRAINTTyCon -> (SortConstraint,) <$> recognizeRuntimeRep rep
    other -> Left ("not a TYPE or CONSTRAINT kind: " ++ pp other)

-- | Recognize a GHC Core kind as @TYPE r@, @CONSTRAINT r@, @RuntimeRep@, or @Levity@.
recognizeKindRep :: R.Kind -> Either String RecognizedKind
recognizeKindRep k0 = case unwrapSyn k0 of
    R.TyConApp tc []
        | tc == runtimeRepTyCon -> Right RKRuntimeRep
        | tc == levityTyCon -> Right RKLevity
    other -> uncurry RKRep <$> splitTypeOrConstraintKind other

-- | Validate that each element type @ty_i@ has kind @TYPE r_i@ matching its declared rep.
checkElementKinds :: String -> [RuntimeRepTerm TyVar] -> [R.Type] -> Either String ()
checkElementKinds label reps tys
    | length reps /= length tys = Left (label ++ ": representation/type arity mismatch")
    | otherwise = mapM_ checkOne (zip reps tys)
  where
    checkOne (expectedRep, elemTy) = do
        (sort, actualRep) <- splitTypeOrConstraintKind (typeKind elemTy)
        case sort of
            SortType
                | actualRep == expectedRep -> Right ()
                | otherwise -> Left (label ++ ": element representation disagrees with declared RuntimeRep: " ++ pp elemTy)
            SortConstraint -> Left (label ++ ": CONSTRAINT element in unboxed aggregate: " ++ pp elemTy)

-- | Recognize a saturated unboxed tuple, unboxed sum, or @State# s@ type application.
recognizeUnboxedTy :: R.Type -> Either String (Maybe UnboxedTyInfo)
recognizeUnboxedTy ty0 = case unwrapSyn ty0 of
    R.TyConApp tc [s]
        | tc == statePrimTyCon -> Right (Just (UTState s))
    R.TyConApp tc args
        | isUnboxedTupleTyCon tc -> do
            let expectedArity = tyConArity tc `div` 2
            if length args /= 2 * expectedArity
                then Left ("unsaturated unboxed tuple type: " ++ pp ty0)
                else do
                    let (repArgs, valTys) = splitAt expectedArity args
                    reps <- mapM recognizeRuntimeRep repArgs
                    checkElementKinds "unboxed tuple" reps valTys
                    Right (Just (UTTuple expectedArity reps valTys))
        | isUnboxedSumTyCon tc -> do
            let expectedArity = tyConArity tc `div` 2
            if expectedArity < 2 || length args /= 2 * expectedArity
                then Left ("malformed or unsaturated unboxed sum type: " ++ pp ty0)
                else do
                    let (repArgs, valTys) = splitAt expectedArity args
                    reps <- mapM recognizeRuntimeRep repArgs
                    checkElementKinds "unboxed sum" reps valTys
                    Right (Just (UTSum expectedArity reps valTys))
    _ -> Right Nothing

-- | Recognize an unboxed tuple or unboxed sum 'DataCon'.
recognizeUnboxedDataCon :: DataCon -> Maybe UnboxedConInfo
recognizeUnboxedDataCon dc
    | isUnboxedTupleDataCon dc = Just (UCTupleCon (dataConSourceArity dc))
    | isUnboxedSumDataCon dc = Just (UCSumCon (tyConArity (dataConTyCon dc) `div` 2) (dataConTagZ dc))
    | otherwise = Nothing

{- | Enforce GHC's @ConcreteRep@ invariant on a binder or scrutinee type:
its kind must be @TYPE r@ or @CONSTRAINT r@ with a closed 'RuntimeRepVal'.
-}
checkConcreteRep :: R.Type -> Either String (SortTyCon, RuntimeRepVal)
checkConcreteRep ty = do
    (sort, repTerm) <- splitTypeOrConstraintKind (typeKind ty)
    case concreteRep repTerm of
        Just rv -> Right (sort, rv)
        Nothing -> Left ("non-concrete RuntimeRep on binder or scrutinee type: " ++ pp ty)

-- | Enforce @ConcreteRep@ and require a @TYPE r@ (not @CONSTRAINT r@) kind.
checkConcreteTypeRep :: R.Type -> Either String RuntimeRepVal
checkConcreteTypeRep ty = do
    (sort, rv) <- checkConcreteRep ty
    case sort of
        SortType -> Right rv
        SortConstraint -> Left ("CONSTRAINT kind where concrete TYPE rep is required: " ++ pp ty)

{- | Enforce Dependent Core's @LiftedRep@ invariant (§§3.3, 6.4) for @DepFunTy@
domains and lazy @let@/@fix@ binders.
-}
checkLiftedBinderRep :: R.Type -> Either String ()
checkLiftedBinderRep ty = do
    rv <- checkConcreteTypeRep ty
    if isLiftedRep rv
        then Right ()
        else Left ("unlifted representation where LiftedRep is required: " ++ pp ty)
