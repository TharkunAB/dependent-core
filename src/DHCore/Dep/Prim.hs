{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Primitive literal types, runtime representations, and case keys.
module DHCore.Dep.Prim (
    PrimTy (..),
    UnliftedRep (..),
    primRep (..),
    PrimLit (..),
    Binary (..),
    Signed (..),
    CodePoint,
    codePointBits (..),
    litType (..),
    eqPrimTy (..),
    eqUnliftedRep (..),
    eqPrimLit (..),
    litLT (..),
    litLTIrrefl (..),
) where

import DHCore.Dep.Prim.Internal (Binary (..), Bits32 (..), Bits64 (..), CodePoint (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The unboxed primitive types that have literal syntax in this fragment.
data PrimTy
    = PInt
    | PChar
    | PWord
    | PFloat
    | PDouble
    | PByteArray
    | PUnit
    | PAddr
    | PInt8
    | PInt16
    | PInt32
    | PInt64
    | PWord8
    | PWord16
    | PWord32
    | PWord64
    deriving (Eq, Show)

-- | Fixed runtime representations of unboxed values and zero-bit evidence.
data UnliftedRep
    = IntRep
    | WordRep
    | FloatRep
    | DoubleRep
    | BoxedUnliftedRep
    | ZeroBitRep
    | LiftedSoloRep
    | AddrRep
    | Int8Rep
    | Int16Rep
    | Int32Rep
    | Int64Rep
    | Word8Rep
    | Word16Rep
    | Word32Rep
    | Word64Rep
    deriving (Eq, Show)

-- | The runtime representation of each primitive type.
primRep :: PrimTy -> UnliftedRep
primRep PInt = IntRep
primRep PChar = WordRep
primRep PWord = WordRep
primRep PFloat = FloatRep
primRep PDouble = DoubleRep
primRep PByteArray = BoxedUnliftedRep
primRep PUnit = ZeroBitRep
primRep PAddr = AddrRep
primRep PInt8 = Int8Rep
primRep PInt16 = Int16Rep
primRep PInt32 = Int32Rep
primRep PInt64 = Int64Rep
primRep PWord8 = Word8Rep
primRep PWord16 = Word16Rep
primRep PWord32 = Word32Rep
primRep PWord64 = Word64Rep

{- Note [Canonical binary literals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Use bijective base two. BZero represents zero. B1 n represents 2n+1.
B2 n represents 2n+2. Each positive integer determines its outer digit
and a smaller quotient. This gives one representation per magnitude.
Negative n represents -(n+1), so zero has one sign.

The conversion from Char is the only public way to construct a CodePoint.
It preserves the full Haskell Char range, including surrogate code points.
The importer checks Int# and Word# against the target width.
A BigNat# literal retains its entire unsigned magnitude. Its Core
type is ByteArray# at the boxed-unlifted pointer representation.
Only a default alternative can scrutinize a value of this type.
-}

-- | A signed integer. See Note [Canonical binary literals].
data Signed = Nonnegative Binary | Negative Binary
    deriving (Eq, Show)

-- | The binary digits of a code point.
codePointBits :: CodePoint -> Binary
codePointBits (CodePoint n) = n

-- | A primitive literal in its native representation.
data PrimLit
    = LInt Signed
    | LChar CodePoint
    | LWord Binary
    | LFloat Bits32
    | LDouble Bits64
    | LBigNat Binary
    | LUnit
    | LAddr Binary
    | LInt8 Signed
    | LInt16 Signed
    | LInt32 Signed
    | LInt64 Signed
    | LWord8 Binary
    | LWord16 Binary
    | LWord32 Binary
    | LWord64 Binary
    deriving (Eq, Show)

-- | The exact primitive type of a literal.
litType :: PrimLit -> PrimTy
litType (LInt _) = PInt
litType (LChar _) = PChar
litType (LWord _) = PWord
litType (LFloat _) = PFloat
litType (LDouble _) = PDouble
litType (LBigNat _) = PByteArray
litType LUnit = PUnit
litType (LAddr _) = PAddr
litType (LInt8 _) = PInt8
litType (LInt16 _) = PInt16
litType (LInt32 _) = PInt32
litType (LInt64 _) = PInt64
litType (LWord8 _) = PWord8
litType (LWord16 _) = PWord16
litType (LWord32 _) = PWord32
litType (LWord64 _) = PWord64

-- | Decide equality of primitive types.
eqPrimTy :: foreach (a :: PrimTy) (b :: PrimTy) -> Maybe (a :~: b)
eqPrimTy PInt PInt = Just Refl
eqPrimTy PChar PChar = Just Refl
eqPrimTy PWord PWord = Just Refl
eqPrimTy PFloat PFloat = Just Refl
eqPrimTy PDouble PDouble = Just Refl
eqPrimTy PByteArray PByteArray = Just Refl
eqPrimTy PUnit PUnit = Just Refl
eqPrimTy PAddr PAddr = Just Refl
eqPrimTy PInt8 PInt8 = Just Refl
eqPrimTy PInt16 PInt16 = Just Refl
eqPrimTy PInt32 PInt32 = Just Refl
eqPrimTy PInt64 PInt64 = Just Refl
eqPrimTy PWord8 PWord8 = Just Refl
eqPrimTy PWord16 PWord16 = Just Refl
eqPrimTy PWord32 PWord32 = Just Refl
eqPrimTy PWord64 PWord64 = Just Refl
eqPrimTy _ _ = Nothing

-- | Decide equality of unlifted representations.
eqUnliftedRep :: foreach (a :: UnliftedRep) (b :: UnliftedRep) -> Maybe (a :~: b)
eqUnliftedRep IntRep IntRep = Just Refl
eqUnliftedRep WordRep WordRep = Just Refl
eqUnliftedRep FloatRep FloatRep = Just Refl
eqUnliftedRep DoubleRep DoubleRep = Just Refl
eqUnliftedRep BoxedUnliftedRep BoxedUnliftedRep = Just Refl
eqUnliftedRep ZeroBitRep ZeroBitRep = Just Refl
eqUnliftedRep LiftedSoloRep LiftedSoloRep = Just Refl
eqUnliftedRep AddrRep AddrRep = Just Refl
eqUnliftedRep Int8Rep Int8Rep = Just Refl
eqUnliftedRep Int16Rep Int16Rep = Just Refl
eqUnliftedRep Int32Rep Int32Rep = Just Refl
eqUnliftedRep Int64Rep Int64Rep = Just Refl
eqUnliftedRep Word8Rep Word8Rep = Just Refl
eqUnliftedRep Word16Rep Word16Rep = Just Refl
eqUnliftedRep Word32Rep Word32Rep = Just Refl
eqUnliftedRep Word64Rep Word64Rep = Just Refl
eqUnliftedRep _ _ = Nothing

-- | Decide equality of binary magnitudes.
eqBinary :: foreach (a :: Binary) (b :: Binary) -> Maybe (a :~: b)
eqBinary BZero BZero = Just Refl
eqBinary (B1 a) (B1 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBinary (B2 a) (B2 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBinary _ _ = Nothing

-- | Decide equality of signed integers.
eqSigned :: foreach (a :: Signed) (b :: Signed) -> Maybe (a :~: b)
eqSigned (Nonnegative a) (Nonnegative b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqSigned (Negative a) (Negative b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqSigned _ _ = Nothing

-- | Decide equality of literals, including their primitive types.
eqPrimLit :: foreach (a :: PrimLit) (b :: PrimLit) -> Maybe (a :~: b)
eqPrimLit (LInt a) (LInt b) = case eqSigned a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LChar (CodePoint a)) (LChar (CodePoint b)) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LWord a) (LWord b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LFloat (Bits32 a)) (LFloat (Bits32 b)) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LDouble (Bits64 a)) (LDouble (Bits64 b)) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LBigNat a) (LBigNat b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit LUnit LUnit = Just Refl
eqPrimLit (LAddr a) (LAddr b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LInt8 a) (LInt8 b) = case eqSigned a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LInt16 a) (LInt16 b) = case eqSigned a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LInt32 a) (LInt32 b) = case eqSigned a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LInt64 a) (LInt64 b) = case eqSigned a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LWord8 a) (LWord8 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LWord16 a) (LWord16 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LWord32 a) (LWord32 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LWord64 a) (LWord64 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit _ _ = Nothing

-- | Strict numeric order of two magnitudes.
binaryLT :: Binary -> Binary -> Bool
binaryLT BZero BZero = False
binaryLT BZero _ = True
binaryLT _ BZero = False
binaryLT (B1 a) (B1 b) = binaryLT a b
binaryLT (B1 a) (B2 b) = not (binaryLT b a)
binaryLT (B2 a) (B1 b) = binaryLT a b
binaryLT (B2 a) (B2 b) = binaryLT a b

{- | Strict order for indices of one primitive type. Floating indices use their IEEE bits.
Keys of different types cannot occur in the same case.
-}
litLT :: PrimLit -> PrimLit -> Bool
litLT (LInt (Nonnegative a)) (LInt (Nonnegative b)) = binaryLT a b
litLT (LInt (Negative a)) (LInt (Negative b)) = binaryLT b a
litLT (LInt (Negative _)) (LInt (Nonnegative _)) = True
litLT (LChar (CodePoint a)) (LChar (CodePoint b)) = binaryLT a b
litLT (LWord a) (LWord b) = binaryLT a b
litLT (LFloat (Bits32 a)) (LFloat (Bits32 b)) = binaryLT a b
litLT (LDouble (Bits64 a)) (LDouble (Bits64 b)) = binaryLT a b
litLT (LBigNat a) (LBigNat b) = binaryLT a b
litLT (LAddr a) (LAddr b) = binaryLT a b
litLT (LInt8 (Nonnegative a)) (LInt8 (Nonnegative b)) = binaryLT a b
litLT (LInt8 (Negative a)) (LInt8 (Negative b)) = binaryLT b a
litLT (LInt8 (Negative _)) (LInt8 (Nonnegative _)) = True
litLT (LInt16 (Nonnegative a)) (LInt16 (Nonnegative b)) = binaryLT a b
litLT (LInt16 (Negative a)) (LInt16 (Negative b)) = binaryLT b a
litLT (LInt16 (Negative _)) (LInt16 (Nonnegative _)) = True
litLT (LInt32 (Nonnegative a)) (LInt32 (Nonnegative b)) = binaryLT a b
litLT (LInt32 (Negative a)) (LInt32 (Negative b)) = binaryLT b a
litLT (LInt32 (Negative _)) (LInt32 (Nonnegative _)) = True
litLT (LInt64 (Nonnegative a)) (LInt64 (Nonnegative b)) = binaryLT a b
litLT (LInt64 (Negative a)) (LInt64 (Negative b)) = binaryLT b a
litLT (LInt64 (Negative _)) (LInt64 (Nonnegative _)) = True
litLT (LWord8 a) (LWord8 b) = binaryLT a b
litLT (LWord16 a) (LWord16 b) = binaryLT a b
litLT (LWord32 a) (LWord32 b) = binaryLT a b
litLT (LWord64 a) (LWord64 b) = binaryLT a b
litLT _ _ = False

-- | No magnitude is less than itself in the binary literal order.
binaryLTIrrefl :: foreach (a :: Binary) -> binaryLT a a :~: False
binaryLTIrrefl BZero = Refl
binaryLTIrrefl (B1 a) = binaryLTIrrefl a
binaryLTIrrefl (B2 a) = binaryLTIrrefl a

-- | Two ordered literals cannot be the same literal.
litLTIrrefl :: foreach (a :: PrimLit) -> litLT a a :~: False
litLTIrrefl (LInt (Nonnegative a)) = binaryLTIrrefl a
litLTIrrefl (LInt (Negative a)) = binaryLTIrrefl a
litLTIrrefl (LChar (CodePoint a)) = binaryLTIrrefl a
litLTIrrefl (LWord a) = binaryLTIrrefl a
litLTIrrefl (LFloat (Bits32 a)) = binaryLTIrrefl a
litLTIrrefl (LDouble (Bits64 a)) = binaryLTIrrefl a
litLTIrrefl (LBigNat a) = binaryLTIrrefl a
litLTIrrefl LUnit = Refl
litLTIrrefl (LAddr a) = binaryLTIrrefl a
litLTIrrefl (LInt8 (Nonnegative a)) = binaryLTIrrefl a
litLTIrrefl (LInt8 (Negative a)) = binaryLTIrrefl a
litLTIrrefl (LInt16 (Nonnegative a)) = binaryLTIrrefl a
litLTIrrefl (LInt16 (Negative a)) = binaryLTIrrefl a
litLTIrrefl (LInt32 (Nonnegative a)) = binaryLTIrrefl a
litLTIrrefl (LInt32 (Negative a)) = binaryLTIrrefl a
litLTIrrefl (LInt64 (Nonnegative a)) = binaryLTIrrefl a
litLTIrrefl (LInt64 (Negative a)) = binaryLTIrrefl a
litLTIrrefl (LWord8 a) = binaryLTIrrefl a
litLTIrrefl (LWord16 a) = binaryLTIrrefl a
litLTIrrefl (LWord32 a) = binaryLTIrrefl a
litLTIrrefl (LWord64 a) = binaryLTIrrefl a
