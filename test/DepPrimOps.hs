{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compile-time and runtime verification of pure machine primitive semantics.
module Main (main, primOpsTests) where

import Control.Monad (unless)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Prim.IntAdd (IntWidth (..), addMachineInt)
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Prim.Ops
import DHCoreHost.Prim (charLit, doubleBits, floatBits, intLit, litInteger, wordLit)
import Data.Bits (complement, (.&.), (.|.))
import Data.Bits qualified as Bits
import Data.Char (ord)
import Data.Int (Int16, Int32, Int64, Int8)
import Data.Maybe (isJust, isNothing)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Word (Word16, Word32, Word64, Word8)
import GHC.Float (castDoubleToWord64, castFloatToWord32)
import System.Exit (exitFailure)

-- | Encode a nonnegative integer as canonical bijective 'Binary'.
mkBin :: Integer -> Binary
mkBin n
    | n <= 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (mkBin q)
        (q, _) -> B2 (mkBin q)

-- | Encode a signed integer as canonical 'Signed'.
mkSig :: Integer -> Signed
mkSig n
    | n < 0 = Negative (mkBin (negate n - 1))
    | otherwise = Nonnegative (mkBin n)

-- | Decode canonical 'Binary' to 'Integer'.
binToInteger :: Binary -> Integer
binToInteger BZero = 0
binToInteger (B1 n) = 2 * binToInteger n + 1
binToInteger (B2 n) = 2 * binToInteger n + 2

-- | Decode canonical 'Signed' to 'Integer'.
sigToInteger :: Signed -> Integer
sigToInteger (Nonnegative n) = binToInteger n
sigToInteger (Negative n) = negate (binToInteger n + 1)

-- | Decode an IEEE binary32 'Bits32' from a 'Word32'.
mkF32 :: Word32 -> ExtPrimLit
mkF32 w = ELFloat (Bits32 (mkBin (fromIntegral w)))

-- | Decode an IEEE binary64 'Bits64' from a 'Word64'.
mkF64 :: Word64 -> ExtPrimLit
mkF64 w = ELDouble (Bits64 (mkBin (fromIntegral w)))

-- | Encode a Haskell 'Float' bit-for-bit as an 'ExtPrimLit'.
f32 :: Float -> ExtPrimLit
f32 = mkF32 . castFloatToWord32

-- | Encode a Haskell 'Double' bit-for-bit as an 'ExtPrimLit'.
f64 :: Double -> ExtPrimLit
f64 = mkF64 . castDoubleToWord64

-- | Encode a Haskell 'Char' as an 'ExtPrimLit'.
cLit :: Char -> ExtPrimLit
cLit c = ELChar (CodePoint (mkBin (fromIntegral (ord c))))

-- | Expected comparison integer literal (@0#@ or @1#@).
cmpInt :: Bool -> Maybe ExtPrimLit
cmpInt False = Just (ELInt (Nonnegative BZero))
cmpInt True = Just (ELInt (Nonnegative (B1 BZero)))

-- | Compile-time universal witness checks exercising every theorem in "DHCore.Dep.Prim.Ops".
compileTimeWitnesses :: foreach (iw :: IntWidth) (a :: Binary) (b :: Binary) (x :: Signed) (y :: Signed) -> Bool
compileTimeWitnesses iw a b x y =
    and
        [ case extPrimRepCompat PInt of Refl -> True
        , case extPrimRepCompat PUnit of Refl -> True
        , case evalPrimOp1Ok iw OpIntNeg (ELInt x) Refl of MkOp1Eval Refl Refl -> True
        , case evalPrimOp2Ok iw (OpIntArith ArithAdd) (ELInt x) (ELInt y) Refl Refl of MkOp2Eval Refl Refl -> True
        , case evalPrimOp2Ok iw OpAddrPlus (ELAddr a) (ELInt x) Refl Refl of MkOp2Eval Refl Refl -> True
        , case notBitsInvolutive [True, False, True] of Refl -> True
        , case addBitVecNegSelf [True, False, True, True] of Refl -> True
        , case negBitVecInvolutive [False, True, False, True] of Refl -> True
        , case addBitVecAssoc [True, False] [True, True] [False, True] of Refl -> True
        , case cmpSignedAntiSym [False, True] [True, False] of Refl -> True
        , case cmpUnsignedAntiSym [True, False] [False, True] of Refl -> True
        , case extendNarrowRoundtrip (Succ Zero) (Succ (Succ Zero)) True False [True] (LESucc LEZero) (HasLenCons HasLenNil) of Refl -> True
        , case addrPlusZero iw a of Refl -> True
        , case addrPlusAssoc iw a x y of Refl -> True
        , case addrMinusPlusCancel iw a x of Refl -> True
        , case addrPlusMinusCancel iw a b of Refl -> True
        , case floatWord32Roundtrip iw a of Refl -> True
        , case word32FloatRoundtrip iw b of Refl -> True
        , case doubleWord64Roundtrip iw a of Refl -> True
        , case word64DoubleRoundtrip iw b of Refl -> True
        ]

-- | Test suite covering all pure total primitive operations, edge cases, and rejections.
primOpsTests :: IO [Bool]
primOpsTests = mapM report cases
  where
    minI32, maxI32, minI64, maxI64, maxW32, maxW64 :: Integer
    minI32 = toInteger (minBound :: Int32)
    maxI32 = toInteger (maxBound :: Int32)
    minI64 = toInteger (minBound :: Int64)
    maxI64 = toInteger (maxBound :: Int64)
    maxW32 = toInteger (maxBound :: Word32)
    maxW64 = toInteger (maxBound :: Word64)

    intAddGrid32 :: [Integer]
    intAddGrid32 = [0, 1, -1, 2, -2, 7, -8, 127, -128, 32767, -32768, maxI32, minI32, maxI32 - 1, minI32 + 1]

    intAddGrid64 :: [Integer]
    intAddGrid64 = intAddGrid32 ++ [maxI64, minI64, maxI64 - 1, minI64 + 1, 2 ^ (32 :: Int), -(2 ^ (32 :: Int))]

    agreesIntAdd :: IntWidth -> [Integer] -> Bool
    agreesIntAdd iw xs =
        and
            [ addSignedW (intWidthBits iw) (mkSig a) (mkSig b) == addMachineInt iw (mkSig a) (mkSig b)
                && evalPrimOp2 iw (OpIntArith ArithAdd) (ELInt (mkSig a)) (ELInt (mkSig b))
                    == Just (ELInt (addMachineInt iw (mkSig a) (mkSig b)))
            | a <- xs
            , b <- xs
            ]

    checkInt32Arith :: Bool
    checkInt32Arith =
        and
            [ evalPrimOp2 Int32Bits (OpIntArith ArithAdd) (ELInt (mkSig (toInteger a))) (ELInt (mkSig (toInteger b)))
                == Just (ELInt (mkSig (toInteger (a + b))))
                && evalPrimOp2 Int32Bits (OpIntArith ArithSub) (ELInt (mkSig (toInteger a))) (ELInt (mkSig (toInteger b)))
                    == Just (ELInt (mkSig (toInteger (a - b))))
                && evalPrimOp2 Int32Bits (OpIntArith ArithMul) (ELInt (mkSig (toInteger a))) (ELInt (mkSig (toInteger b)))
                    == Just (ELInt (mkSig (toInteger (a * b))))
                && evalPrimOp1 Int32Bits OpIntNeg (ELInt (mkSig (toInteger a)))
                    == Just (ELInt (mkSig (toInteger (negate a))))
            | a <- [0, 1, -1, 2, -3, 127, -128, minBound, maxBound, 100000, -100000 :: Int32]
            , b <- [0, 1, -1, 2, -3, 127, -128, minBound, maxBound, 50000, -50000 :: Int32]
            ]

    checkInt64Arith :: Bool
    checkInt64Arith =
        and
            [ evalPrimOp2 Int64Bits (OpIntArith ArithAdd) (ELInt (mkSig (toInteger a))) (ELInt (mkSig (toInteger b)))
                == Just (ELInt (mkSig (toInteger (a + b))))
                && evalPrimOp2 Int64Bits (OpIntArith ArithSub) (ELInt (mkSig (toInteger a))) (ELInt (mkSig (toInteger b)))
                    == Just (ELInt (mkSig (toInteger (a - b))))
                && evalPrimOp2 Int64Bits (OpIntArith ArithMul) (ELInt (mkSig (toInteger a))) (ELInt (mkSig (toInteger b)))
                    == Just (ELInt (mkSig (toInteger (a * b))))
                && evalPrimOp1 Int64Bits OpIntNeg (ELInt (mkSig (toInteger a)))
                    == Just (ELInt (mkSig (toInteger (negate a))))
            | a <- [0, 1, -1, 7, -9, minBound, maxBound, 0x123456789abcdef, -0x123456789abcdef :: Int64]
            , b <- [0, 1, -1, 7, -9, minBound, maxBound, 0x100000001, -0x100000001 :: Int64]
            ]

    checkWord64Ops :: Bool
    checkWord64Ops =
        and
            [ evalPrimOp2 Int64Bits (OpWordArith ArithAdd) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                == Just (ELWord (mkBin (toInteger (a + b))))
                && evalPrimOp2 Int64Bits (OpWordArith ArithSub) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                    == Just (ELWord (mkBin (toInteger (a - b))))
                && evalPrimOp2 Int64Bits (OpWordArith ArithMul) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                    == Just (ELWord (mkBin (toInteger (a * b))))
                && evalPrimOp2 Int64Bits (OpWordBit BitAnd) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                    == Just (ELWord (mkBin (toInteger (a .&. b))))
                && evalPrimOp2 Int64Bits (OpWordBit BitOr) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                    == Just (ELWord (mkBin (toInteger (a .|. b))))
                && evalPrimOp2 Int64Bits (OpWordBit BitXor) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                    == Just (ELWord (mkBin (toInteger (Bits.xor a b))))
                && evalPrimOp1 Int64Bits OpWordNot (ELWord (mkBin (toInteger a)))
                    == Just (ELWord (mkBin (toInteger (complement a))))
                && evalPrimOp2 Int64Bits (OpWordCmp CmpLt) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                    == cmpInt (a < b)
                && evalPrimOp2 Int64Bits (OpWordCmp CmpEq) (ELWord (mkBin (toInteger a))) (ELWord (mkBin (toInteger b)))
                    == cmpInt (a == b)
            | a <- [0, 1, 2, 0xff, 0xdeadbeefcafebabe, maxBound :: Word64]
            , b <- [0, 1, 2, 0xff, 0x0123456789abcdef, maxBound :: Word64]
            ]

    checkIntWordCasts :: Bool
    checkIntWordCasts =
        and
            [ evalPrimOp1 Int32Bits OpInt2Word (ELInt (mkSig (-1))) == Just (ELWord (mkBin maxW32))
            , evalPrimOp1 Int32Bits OpWord2Int (ELWord (mkBin maxW32)) == Just (ELInt (mkSig (-1)))
            , evalPrimOp1 Int64Bits OpInt2Word (ELInt (mkSig (-1))) == Just (ELWord (mkBin maxW64))
            , evalPrimOp1 Int64Bits OpWord2Int (ELWord (mkBin maxW64)) == Just (ELInt (mkSig (-1)))
            , evalPrimOp1 Int64Bits OpInt2Word (ELInt (mkSig minI64)) == Just (ELWord (mkBin (2 ^ (63 :: Int))))
            , evalPrimOp1 Int64Bits OpWord2Int (ELWord (mkBin (2 ^ (63 :: Int)))) == Just (ELInt (mkSig minI64))
            ]

    checkSizedInt8 :: Bool
    checkSizedInt8 =
        and
            [ evalPrimOp2 Int64Bits (OpIntSArith W8 ArithAdd) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                == Just (ELInt8 (mkSig (toInteger (a + b))))
                && evalPrimOp2 Int64Bits (OpIntSArith W8 ArithSub) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == Just (ELInt8 (mkSig (toInteger (a - b))))
                && evalPrimOp2 Int64Bits (OpIntSArith W8 ArithMul) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == Just (ELInt8 (mkSig (toInteger (a * b))))
                && evalPrimOp1 Int64Bits (OpIntSNeg W8) (ELInt8 (mkSig (toInteger a)))
                    == Just (ELInt8 (mkSig (toInteger (negate a))))
                && evalPrimOp2 Int64Bits (OpIntSCmp W8 CmpLt) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == cmpInt (a < b)
                && evalPrimOp2 Int64Bits (OpIntSCmp W8 CmpLe) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == cmpInt (a <= b)
                && evalPrimOp2 Int64Bits (OpIntSCmp W8 CmpGt) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == cmpInt (a > b)
                && evalPrimOp2 Int64Bits (OpIntSCmp W8 CmpGe) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == cmpInt (a >= b)
                && evalPrimOp2 Int64Bits (OpIntSCmp W8 CmpEq) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == cmpInt (a == b)
                && evalPrimOp2 Int64Bits (OpIntSCmp W8 CmpNe) (ELInt8 (mkSig (toInteger a))) (ELInt8 (mkSig (toInteger b)))
                    == cmpInt (a /= b)
            | a <- [-128, -127, -2, -1, 0, 1, 2, 64, 126, 127 :: Int8]
            , b <- [-128, -127, -2, -1, 0, 1, 2, 64, 126, 127 :: Int8]
            ]

    checkSizedWord8And16 :: Bool
    checkSizedWord8And16 =
        and
            [ evalPrimOp2 Int64Bits (OpWordSArith W8 ArithAdd) (ELWord8 (mkBin (toInteger a))) (ELWord8 (mkBin (toInteger b)))
                == Just (ELWord8 (mkBin (toInteger (a + b))))
                && evalPrimOp2 Int64Bits (OpWordSBit W8 BitXor) (ELWord8 (mkBin (toInteger a))) (ELWord8 (mkBin (toInteger b)))
                    == Just (ELWord8 (mkBin (toInteger (Bits.xor a b))))
                && evalPrimOp1 Int64Bits (OpWordSNot W8) (ELWord8 (mkBin (toInteger a)))
                    == Just (ELWord8 (mkBin (toInteger (complement a))))
                && evalPrimOp2 Int64Bits (OpWordSCmp W8 CmpLt) (ELWord8 (mkBin (toInteger a))) (ELWord8 (mkBin (toInteger b)))
                    == cmpInt (a < b)
            | a <- [0, 1, 127, 128, 254, 255 :: Word8]
            , b <- [0, 1, 127, 128, 254, 255 :: Word8]
            ]
            && and
                [ evalPrimOp2 Int64Bits (OpIntSArith W16 ArithAdd) (ELInt16 (mkSig (toInteger a))) (ELInt16 (mkSig (toInteger b)))
                    == Just (ELInt16 (mkSig (toInteger (a + b))))
                    && evalPrimOp2 Int64Bits (OpWordSArith W16 ArithSub) (ELWord16 (mkBin (toInteger c))) (ELWord16 (mkBin (toInteger d)))
                        == Just (ELWord16 (mkBin (toInteger (c - d))))
                | a <- [minBound, -1, 0, 1, maxBound :: Int16]
                , b <- [minBound, -1, 0, 1, maxBound :: Int16]
                , c <- [0, 1, 32768, maxBound :: Word16]
                , d <- [0, 1, maxBound :: Word16]
                ]

    checkConversions :: Bool
    checkConversions =
        and
            [ evalPrimOp1 Int64Bits (OpIntToIntS W8) (ELInt (mkSig 255)) == Just (ELInt8 (mkSig (-1)))
            , evalPrimOp1 Int64Bits (OpIntToIntS W8) (ELInt (mkSig 128)) == Just (ELInt8 (mkSig (-128)))
            , evalPrimOp1 Int64Bits (OpIntSToInt W8) (ELInt8 (mkSig (-1))) == Just (ELInt (mkSig (-1)))
            , evalPrimOp1 Int64Bits (OpIntSToInt W8) (ELInt8 (mkSig (-128))) == Just (ELInt (mkSig (-128)))
            , evalPrimOp1 Int64Bits (OpIntSToWordS W8) (ELInt8 (mkSig (-1))) == Just (ELWord8 (mkBin 255))
            , evalPrimOp1 Int64Bits (OpWordSToIntS W8) (ELWord8 (mkBin 255)) == Just (ELInt8 (mkSig (-1)))
            , evalPrimOp1 Int64Bits (OpWordToWordS W8) (ELWord (mkBin 257)) == Just (ELWord8 (mkBin 1))
            , evalPrimOp1 Int64Bits (OpWordSToWord W8) (ELWord8 (mkBin 255)) == Just (ELWord (mkBin 255))
            , -- 32-bit target narrowing and sign-extension for Int64# / Word64#
              evalPrimOp1 Int32Bits (OpIntSToInt W64) (ELInt64 (mkSig (2 ^ (32 :: Int) + 5))) == Just (ELInt (mkSig 5))
            , evalPrimOp1 Int32Bits (OpIntToIntS W64) (ELInt (mkSig minI32)) == Just (ELInt64 (mkSig minI32))
            , evalPrimOp1 Int32Bits (OpWordSToWord W64) (ELWord64 (mkBin (2 ^ (32 :: Int) + 9))) == Just (ELWord (mkBin 9))
            , evalPrimOp1 Int32Bits (OpWordToWordS W64) (ELWord (mkBin maxW32)) == Just (ELWord64 (mkBin maxW32))
            ]

    checkCharOps :: Bool
    checkCharOps =
        and
            [ evalPrimOp1 Int64Bits OpOrd (cLit '\0') == Just (ELInt (mkSig 0))
            , evalPrimOp1 Int64Bits OpOrd (cLit 'A') == Just (ELInt (mkSig 65))
            , evalPrimOp1 Int64Bits OpOrd (cLit '\x10FFFF') == Just (ELInt (mkSig 0x10FFFF))
            , evalPrimOp2 Int64Bits (OpCharCmp CmpEq) (cLit 'a') (cLit 'a') == cmpInt True
            , evalPrimOp2 Int64Bits (OpCharCmp CmpNe) (cLit 'a') (cLit 'b') == cmpInt True
            , evalPrimOp2 Int64Bits (OpCharCmp CmpLt) (cLit 'A') (cLit 'a') == cmpInt True
            , evalPrimOp2 Int64Bits (OpCharCmp CmpGt) (cLit '\x10FFFF') (cLit 'z') == cmpInt True
            , evalPrimOp2 Int64Bits (OpCharCmp CmpLe) (cLit 'z') (cLit 'z') == cmpInt True
            , evalPrimOp2 Int64Bits (OpCharCmp CmpGe) (cLit 'A') (cLit 'z') == cmpInt False
            ]

    checkAddrOps :: Bool
    checkAddrOps =
        and
            [ evalPrimOp2 Int64Bits OpAddrPlus nullAddrLit (ELInt (mkSig 0)) == Just nullAddrLit
            , evalPrimOp2 Int64Bits OpAddrPlus nullAddrLit (ELInt (mkSig (-1))) == Just (ELAddr (mkBin maxW64))
            , evalPrimOp2 Int32Bits OpAddrPlus nullAddrLit (ELInt (mkSig (-1))) == Just (ELAddr (mkBin maxW32))
            , evalPrimOp2 Int64Bits OpAddrMinus (ELAddr (mkBin 100)) (ELAddr (mkBin 120)) == Just (ELInt (mkSig (-20)))
            , evalPrimOp2 Int64Bits (OpAddrCmp CmpLt) nullAddrLit (ELAddr (mkBin maxW64)) == cmpInt True
            , evalPrimOp2 Int64Bits (OpAddrCmp CmpGt) (ELAddr (mkBin maxW64)) nullAddrLit == cmpInt True
            , evalPrimOp2 Int64Bits (OpAddrCmp CmpEq) (ELAddr (mkBin 42)) (ELAddr (mkBin 42)) == cmpInt True
            , -- Torsor laws at runtime on concrete 32-bit and 64-bit wraparound cases
              plusAddrW Int32Bits (mkBin maxW32) (mkSig 1) == BZero
            , minusAddrW Int32Bits BZero (mkBin maxW32) == mkSig 1
            , plusAddrW Int64Bits (mkBin 10) (minusAddrW Int64Bits (mkBin 3) (mkBin 10)) == mkBin 3
            ]

    checkIeeeFloat :: Bool
    checkIeeeFloat =
        let posZero = mkF32 0x00000000
            negZero = mkF32 0x80000000
            posSub = mkF32 0x00000001
            negSub = mkF32 0x80000001
            posInf = mkF32 0x7f800000
            negInf = mkF32 0xff800000
            qNaN = mkF32 0x7fc00000
            sNaN = mkF32 0x7f800001
            ordered = [negInf, f32 (-100.5), f32 (-1.0), negSub, posZero, posSub, f32 1.0, f32 100.5, posInf]
         in and
                [ evalPrimOp2 Int64Bits (OpFloatCmp CmpEq) posZero negZero == cmpInt True
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpNe) posZero negZero == cmpInt False
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpLt) posZero negZero == cmpInt False
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpLt) negZero posZero == cmpInt False
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpLe) posZero negZero == cmpInt True
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpGe) negZero posZero == cmpInt True
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpEq) qNaN qNaN == cmpInt False
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpNe) qNaN qNaN == cmpInt True
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpNe) sNaN posZero == cmpInt True
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpLt) qNaN posZero == cmpInt False
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpLe) qNaN posZero == cmpInt False
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpGt) qNaN posZero == cmpInt False
                , evalPrimOp2 Int64Bits (OpFloatCmp CmpGe) qNaN posZero == cmpInt False
                , and
                    [ evalPrimOp2 Int64Bits (OpFloatCmp CmpLt) a b == cmpInt (i < j)
                        && evalPrimOp2 Int64Bits (OpFloatCmp CmpLe) a b == cmpInt (i <= j)
                        && evalPrimOp2 Int64Bits (OpFloatCmp CmpEq) a b == cmpInt (i == j)
                    | (i, a) <- zip [(0 :: Int) ..] ordered
                    , (j, b) <- zip [(0 :: Int) ..] ordered
                    ]
                , evalPrimOp1 Int64Bits OpFloatToWord32 negZero == Just (ELWord32 (mkBin 0x80000000))
                , evalPrimOp1 Int64Bits OpWord32ToFloat (ELWord32 (mkBin 0x80000000)) == Just negZero
                , evalPrimOp1 Int64Bits OpFloatToWord32 qNaN == Just (ELWord32 (mkBin 0x7fc00000))
                , evalPrimOp1 Int64Bits OpWord32ToFloat (ELWord32 (mkBin 0x7fc00000)) == Just qNaN
                ]

    checkIeeeDouble :: Bool
    checkIeeeDouble =
        let posZero = mkF64 0x0000000000000000
            negZero = mkF64 0x8000000000000000
            posSub = mkF64 0x0000000000000001
            negSub = mkF64 0x8000000000000001
            posInf = mkF64 0x7ff0000000000000
            negInf = mkF64 0xfff0000000000000
            qNaN = mkF64 0x7ff8000000000000
            ordered = [negInf, f64 (-1e100), f64 (-1.0), negSub, posZero, posSub, f64 1.0, f64 1e100, posInf]
         in and
                [ evalPrimOp2 Int64Bits (OpDoubleCmp CmpEq) posZero negZero == cmpInt True
                , evalPrimOp2 Int64Bits (OpDoubleCmp CmpNe) posZero negZero == cmpInt False
                , evalPrimOp2 Int64Bits (OpDoubleCmp CmpEq) qNaN qNaN == cmpInt False
                , evalPrimOp2 Int64Bits (OpDoubleCmp CmpNe) qNaN qNaN == cmpInt True
                , evalPrimOp2 Int64Bits (OpDoubleCmp CmpLt) posZero qNaN == cmpInt False
                , and
                    [ evalPrimOp2 Int64Bits (OpDoubleCmp CmpLt) a b == cmpInt (i < j)
                        && evalPrimOp2 Int64Bits (OpDoubleCmp CmpGt) a b == cmpInt (i > j)
                    | (i, a) <- zip [(0 :: Int) ..] ordered
                    , (j, b) <- zip [(0 :: Int) ..] ordered
                    ]
                , evalPrimOp1 Int64Bits OpDoubleToWord64 negZero == Just (ELWord64 (mkBin 0x8000000000000000))
                , evalPrimOp1 Int64Bits OpWord64ToDouble (ELWord64 (mkBin 0x8000000000000000)) == Just negZero
                ]

    checkHostPrimCompat :: Bool
    checkHostPrimCompat =
        and
            [ fromPrimLit (intLit (-42)) == ELInt (mkSig (-42))
            , fromPrimLit (wordLit 99) == ELWord (mkBin 99)
            , fromPrimLit (charLit 'Z') == cLit 'Z'
            , fromPrimLit (floatBits 0x3f800000) == f32 1.0
            , fromPrimLit (doubleBits 0x3ff0000000000000) == f64 1.0
            , fromPrimLit LUnit == ELUnit
            , litInteger (intLit (-42)) == Just (-42)
            , sigToInteger (mkSig (-42)) == (-42)
            , binToInteger (mkBin 123456) == 123456
            ]

    checkDecEqAndRejections :: Bool
    checkDecEqAndRejections =
        and
            [ isJust (eqExtPrimTy EPAddr EPAddr)
            , isNothing (eqExtPrimTy EPAddr EPWord)
            , isNothing (eqExtPrimTy EPInt8 EPInt16)
            , isJust (eqExtUnliftedRep EAddrRep EAddrRep)
            , isNothing (eqExtUnliftedRep EInt8Rep EWord8Rep)
            , isJust (eqExtPrimLit nullAddrLit (ELAddr BZero))
            , isNothing (eqExtPrimLit nullAddrLit (ELWord BZero))
            , isJust (eqPrimOp1 (OpIntSNeg W32) (OpIntSNeg W32))
            , isNothing (eqPrimOp1 (OpIntSNeg W32) (OpIntSNeg W64))
            , isJust (eqPrimOp2 (OpWordSBit W16 BitXor) (OpWordSBit W16 BitXor))
            , isNothing (eqPrimOp2 (OpWordSBit W16 BitXor) (OpWordSBit W16 BitOr))
            , -- Negative controls: ill-typed arguments fail closed with Nothing
              isNothing (evalPrimOp1 Int64Bits OpIntNeg (ELWord BZero))
            , isNothing (evalPrimOp1 Int64Bits (OpIntSNeg W8) (ELInt16 (mkSig 0)))
            , isNothing (evalPrimOp1 Int64Bits (OpWordSNot W16) (ELWord32 BZero))
            , isNothing (evalPrimOp1 Int64Bits OpOrd (ELInt (mkSig 65)))
            , isNothing (evalPrimOp1 Int64Bits OpFloatToWord32 (f64 1.0))
            , isNothing (evalPrimOp1 Int64Bits OpDoubleToWord64 (f32 1.0))
            , isNothing (evalPrimOp1 Int64Bits OpIntNeg ELUnit)
            , isNothing (evalPrimOp1 Int64Bits OpWordNot (ELBigNat BZero))
            , isNothing (evalPrimOp2 Int64Bits (OpIntArith ArithAdd) (ELInt (mkSig 1)) (ELWord BZero))
            , isNothing (evalPrimOp2 Int64Bits OpAddrPlus (ELAddr BZero) (ELAddr BZero))
            , isNothing (evalPrimOp2 Int64Bits OpAddrMinus (ELAddr BZero) (ELInt (mkSig 0)))
            , isNothing (evalPrimOp2 Int64Bits (OpIntSArith W8 ArithAdd) (ELInt8 (mkSig 1)) (ELInt16 (mkSig 1)))
            , isNothing (evalPrimOp2 Int64Bits (OpFloatCmp CmpEq) (f32 1.0) (f64 1.0))
            , isNothing (evalPrimOp2 Int64Bits (OpCharCmp CmpEq) (cLit 'a') (ELInt (mkSig 97)))
            , not (extLitLT nullAddrLit nullAddrLit)
            , extLitLT (ELInt8 (mkSig (-5))) (ELInt8 (mkSig 3))
            , not (extLitLT (ELInt8 (mkSig 3)) (ELInt8 (mkSig (-5))))
            ]

    cases :: [(String, Bool)]
    cases =
        [ ("compile-time dependent theorems", compileTimeWitnesses Int64Bits BZero (B1 BZero) (Nonnegative BZero) (Negative BZero))
        , ("Int32# addition agrees with IntAdd.addMachineInt", agreesIntAdd Int32Bits intAddGrid32)
        , ("Int64# addition agrees with IntAdd.addMachineInt", agreesIntAdd Int64Bits intAddGrid64)
        , ("Int32# wrapping add/sub/mul/neg", checkInt32Arith)
        , ("Int64# wrapping add/sub/mul/neg", checkInt64Arith)
        , ("Word64# wrapping arith/bitwise/cmp", checkWord64Ops)
        , ("Int# <-> Word# bit reinterpretations", checkIntWordCasts)
        , ("Int8# wrapping arith/neg/cmp", checkSizedInt8)
        , ("Word8#/Int16#/Word16# ops", checkSizedWord8And16)
        , ("Sized narrow/sign-extend/zero-extend conversions", checkConversions)
        , ("Char# ord# and code-point comparisons", checkCharOps)
        , ("Addr# plusAddr#/minusAddr#/cmp and torsor laws", checkAddrOps)
        , ("Float# IEEE-754 cmp (-0.0, NaN, Inf, subnormals) and Word32# bit-casts", checkIeeeFloat)
        , ("Double# IEEE-754 cmp (-0.0, NaN, Inf, subnormals) and Word64# bit-casts", checkIeeeDouble)
        , ("Host PrimLit embedding compatibility", checkHostPrimCompat)
        , ("Decidable equality and ill-typed PrimOp rejections", checkDecEqAndRejections)
        ]

    report :: (String, Bool) -> IO Bool
    report (name, ok) = do
        putStrLn ((if ok then "PASS " else "FAIL ") ++ name)
        pure ok

-- | Standalone test runner for "DHCore.Dep.Prim.Ops".
main :: IO ()
main = do
    results <- primOpsTests
    let failures = length (filter not results)
    putStrLn (show (length results - failures) ++ "/" ++ show (length results) ++ " passed")
    unless (failures == 0) exitFailure
