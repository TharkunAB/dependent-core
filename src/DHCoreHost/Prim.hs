{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Convert between host numbers and the algebraic Core literal representation.
module DHCoreHost.Prim (
    bigNatLit,
    intLit,
    charLit,
    wordLit,
    addrLit,
    int8Lit,
    int16Lit,
    int32Lit,
    int64Lit,
    word8Lit,
    word16Lit,
    word32Lit,
    word64Lit,
    litInteger,
    floatBits,
    doubleBits,
) where

import DHCore.Dep.Prim (Binary (..), PrimLit (..), Signed (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import Data.Char (ord)
import Data.Word (Word32, Word64)
import Numeric.Natural (Natural)

-- | Encode a nonnegative host magnitude.
binary :: Natural -> Binary
binary n
    | n == 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (binary q)
        (q, _) -> B2 (binary q)

-- | Encode a host integer before target-width checking.
intLit :: Integer -> PrimLit
intLit n
    | n < 0 = LInt (Negative (binary (fromInteger (negate n - 1))))
    | otherwise = LInt (Nonnegative (binary (fromInteger n)))

-- | Encode the numeric value stored by a Core character literal.
charLit :: Char -> PrimLit
charLit c = LChar (CodePoint (binary (fromIntegral (ord c))))

-- | Encode an unsigned magnitude after the importer checks the target width.
wordLit :: Natural -> PrimLit
wordLit n = LWord (binary n)

-- | Encode a concrete machine address offset.
addrLit :: Natural -> PrimLit
addrLit n = LAddr (binary n)

-- | Encode a signed host integer into 'Signed'.
signedVal :: Integer -> Signed
signedVal n
    | n < 0 = Negative (binary (fromInteger (negate n - 1)))
    | otherwise = Nonnegative (binary (fromInteger n))

-- | Encode a fixed-width signed 8-bit literal.
int8Lit :: Integer -> PrimLit
int8Lit = LInt8 . signedVal

-- | Encode a fixed-width signed 16-bit literal.
int16Lit :: Integer -> PrimLit
int16Lit = LInt16 . signedVal

-- | Encode a fixed-width signed 32-bit literal.
int32Lit :: Integer -> PrimLit
int32Lit = LInt32 . signedVal

-- | Encode a fixed-width signed 64-bit literal.
int64Lit :: Integer -> PrimLit
int64Lit = LInt64 . signedVal

-- | Encode a fixed-width unsigned 8-bit literal.
word8Lit :: Natural -> PrimLit
word8Lit = LWord8 . binary

-- | Encode a fixed-width unsigned 16-bit literal.
word16Lit :: Natural -> PrimLit
word16Lit = LWord16 . binary

-- | Encode a fixed-width unsigned 32-bit literal.
word32Lit :: Natural -> PrimLit
word32Lit = LWord32 . binary

-- | Encode a fixed-width unsigned 64-bit literal.
word64Lit :: Natural -> PrimLit
word64Lit = LWord64 . binary

-- | Preserve the complete magnitude of a Core BigNat# literal.
bigNatLit :: Natural -> PrimLit
bigNatLit n = LBigNat (binary n)

-- | Decode a binary magnitude.
binaryInteger :: Binary -> Integer
binaryInteger BZero = 0
binaryInteger (B1 n) = 2 * binaryInteger n + 1
binaryInteger (B2 n) = 2 * binaryInteger n + 2

-- | Read the integer, code point or IEEE bit pattern of a numeric literal.
litInteger :: PrimLit -> Maybe Integer
litInteger (LInt (Nonnegative n)) = Just (binaryInteger n)
litInteger (LInt (Negative n)) = Just (negate (binaryInteger n + 1))
litInteger (LChar (CodePoint n)) = Just (binaryInteger n)
litInteger (LWord n) = Just (binaryInteger n)
litInteger (LBigNat n) = Just (binaryInteger n)
litInteger (LFloat (Bits32 a)) = Just (binaryInteger a)
litInteger (LDouble (Bits64 a)) = Just (binaryInteger a)
litInteger LUnit = Nothing
litInteger (LAddr n) = Just (binaryInteger n)
litInteger (LInt8 (Nonnegative n)) = Just (binaryInteger n)
litInteger (LInt8 (Negative n)) = Just (negate (binaryInteger n + 1))
litInteger (LInt16 (Nonnegative n)) = Just (binaryInteger n)
litInteger (LInt16 (Negative n)) = Just (negate (binaryInteger n + 1))
litInteger (LInt32 (Nonnegative n)) = Just (binaryInteger n)
litInteger (LInt32 (Negative n)) = Just (negate (binaryInteger n + 1))
litInteger (LInt64 (Nonnegative n)) = Just (binaryInteger n)
litInteger (LInt64 (Negative n)) = Just (negate (binaryInteger n + 1))
litInteger (LWord8 n) = Just (binaryInteger n)
litInteger (LWord16 n) = Just (binaryInteger n)
litInteger (LWord32 n) = Just (binaryInteger n)
litInteger (LWord64 n) = Just (binaryInteger n)

-- | Preserve the complete IEEE binary32 encoding of a literal.
floatBits :: Word32 -> PrimLit
floatBits w = LFloat (Bits32 (binary (fromIntegral w)))

-- | Preserve the complete IEEE binary64 encoding of a literal.
doubleBits :: Word64 -> PrimLit
doubleBits w = LDouble (Bits64 (binary (fromIntegral w)))
