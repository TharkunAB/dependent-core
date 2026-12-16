{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -Wall -Werror #-}

-- | Compare machine primitive results with an integer and rational reference.
module TestPrimProperties (primProperties) where

import DHCore.Dep.Prim (PrimLit (LUnit), PrimTy (..), litType)
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Prim.Ops (
    ArithOp (..),
    BitOp (..),
    BitWidth (..),
    CmpOp (..),
    PrimOp1 (..),
    PrimOp2 (..),
    evalPrimOp1Lit,
    evalPrimOp2Lit,
    primOp1Arg,
    primOp1Res,
    primOp2Arg1,
    primOp2Arg2,
    primOp2Res,
    toPrimTy,
 )
import DHCoreHost.Prim qualified as Lit
import Data.Bits (finiteBitSize, xor, (.&.), (.|.))
import Data.Char (chr)
import Data.List (nub)
import GHC.Exts (Float (F#), Int (I#), Word (W#), eqFloat#, int8ToInt#, intToInt8#, plusWord#, word2Int#, (+#))
import GHC.Float (castWord32ToFloat)
import Test.Tasty (TestTree, localOption, testGroup)
import Test.Tasty.QuickCheck (
    Property,
    QuickCheckReplay (QuickCheckReplayLegacy),
    chooseInteger,
    conjoin,
    counterexample,
    forAllShrink,
    once,
    shrink,
    testProperty,
    withNumTests,
    (===),
 )

-- | The literal representation and finite test input domain of an operand.
data Domain = Domain
    { tag :: PrimTy
    , literal :: Integer -> PrimLit
    , bounds :: (Integer, Integer)
    , edges :: [Integer]
    }

-- | A primitive with its reference operation and literal types.
data Unary = Unary PrimOp1 Domain PrimTy (Integer -> Integer)

-- | A primitive with its two operand types, result type, and reference operation.
data Binary = Binary PrimOp2 Domain Domain PrimTy (Integer -> Integer -> Integer)

-- | Take the least nonnegative representative modulo two to the power of the width.
unsigned :: Int -> Integer -> Integer
unsigned n x = x `mod` (2 ^ n)

-- | Take the signed representative of an integer at the given width.
signed :: Int -> Integer -> Integer
signed n x = unsigned n (x + half) - half
  where
    half = 2 ^ (n - 1)

-- | Use signed inputs near zero and the two overflow boundaries.
signedDomain :: Int -> PrimTy -> (Integer -> PrimLit) -> Domain
signedDomain n ty encode =
    Domain ty encode (lo, hi) [lo, lo + 1, -2, -1, 0, 1, 2, hi - 1, hi]
  where
    lo = negate (2 ^ (n - 1))
    hi = negate lo - 1

-- | Include zero, adjacent sign-bit values, and alternating bit masks.
wordDomain :: Int -> PrimTy -> (Integer -> PrimLit) -> Domain
wordDomain n ty encode =
    Domain ty encode (0, hi) [0, 1, 2, hi `quot` 3, 2 * (hi `quot` 3), half - 1, half, half + 1, hi - 1, hi]
  where
    half = 2 ^ (n - 1)
    hi = 2 * half - 1

-- | Include representable values on either side of the destination boundaries.
resizeEdges :: Int -> Domain -> Domain
resizeEdges n domain = domain{edges = nub (edges domain ++ filter (\x -> lo <= x && x <= hi) nearby)}
  where
    (lo, hi) = bounds domain
    half = 2 ^ (n - 1)
    nearby = [x + delta | x <- [negate (2 * half), negate half, half, 2 * half], delta <- [-1, 0, 1]]

-- | Construct the native signed, unsigned, and address domains.
machine :: Int -> (Domain, Domain, Domain)
machine n =
    ( signedDomain n PInt Lit.intLit
    , wordDomain n PWord (Lit.wordLit . fromInteger)
    , wordDomain n PAddr (Lit.addrLit . fromInteger)
    )

-- | Pair each fixed width with its signed and unsigned domains.
fixed :: [(BitWidth, Int, Domain, Domain)]
fixed =
    [ (W8, 8, signedDomain 8 PInt8 Lit.int8Lit, wordDomain 8 PWord8 (Lit.word8Lit . fromInteger))
    , (W16, 16, signedDomain 16 PInt16 Lit.int16Lit, wordDomain 16 PWord16 (Lit.word16Lit . fromInteger))
    , (W32, 32, signedDomain 32 PInt32 Lit.int32Lit, wordDomain 32 PWord32 (Lit.word32Lit . fromInteger))
    , (W64, 64, signedDomain 64 PInt64 Lit.int64Lit, wordDomain 64 PWord64 (Lit.word64Lit . fromInteger))
    ]

-- | Use numeric code points, including edges of the surrogate range.
charDomain :: Domain
charDomain = Domain PChar (Lit.charLit . chr . fromInteger) (0, 0x10ffff) [0, 127, 128, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0xffff, 0x10000, 0x10ffff]

-- | Include signed zeros, subnormals, finite extremes, infinities, and NaNs.
ieeeDomain :: Int -> Int -> PrimTy -> (Integer -> PrimLit) -> Domain
ieeeDomain eb fb ty encode =
    Domain ty encode (0, 2 * sign - 1) [s + x | s <- [0, sign], x <- [0, 1, unit - 1, unit, one, inf - 1, inf, inf + 1, inf + unit `quot` 2]]
  where
    unit = 2 ^ fb
    sign = 2 ^ eb * unit
    one = (2 ^ (eb - 1) - 1) * unit
    inf = sign - unit

-- | Use the exponent and fraction widths for binary32 and binary64.
floatDomain, doubleDomain :: Domain
floatDomain = ieeeDomain 8 23 PFloat (Lit.floatBits . fromInteger)
doubleDomain = ieeeDomain 11 52 PDouble (Lit.doubleBits . fromInteger)

-- | Use the IEEE edge patterns as unsigned bit-cast operands.
word32Domain, word64Domain :: Domain
word32Domain = floatDomain{tag = PWord32, literal = Lit.word32Lit . fromInteger}
word64Domain = doubleDomain{tag = PWord64, literal = Lit.word64Lit . fromInteger}

-- | The ordered IEEE values. NaNs are represented separately by Nothing.
data IEEE = NegativeInfinity | Finite Rational | PositiveInfinity
    deriving (Eq, Ord)

-- | Decode IEEE sign, exponent and fraction to the exact mathematical value.
ieee :: Int -> Int -> Integer -> Maybe IEEE
ieee eb fb bits
    | exponentField == highest =
        if fraction == 0 then Just (if signBit == 0 then PositiveInfinity else NegativeInfinity) else Nothing
    | otherwise =
        Just (Finite (sign * fromInteger significandValue * (2 ^^ exponentValue)))
  where
    highest = 2 ^ eb - 1
    bias = 2 ^ (eb - 1) - 1
    unit = 2 ^ fb
    (header, fraction) = bits `divMod` unit
    (signBit, exponentField) = header `divMod` (highest + 1)
    sign = if signBit == 0 then 1 else -1
    significandValue = if exponentField == 0 then fraction else unit + fraction
    exponentValue = max 1 exponentField - bias - toInteger fb

-- | Evaluate arithmetic over unbounded integers before applying the width.
arithmetic :: [(ArithOp, Integer -> Integer -> Integer)]
arithmetic = [(ArithAdd, (+)), (ArithSub, (-)), (ArithMul, (*))]

-- | Apply bitwise operations to nonnegative integer representations.
bitwise :: [(BitOp, Integer -> Integer -> Integer)]
bitwise = [(BitAnd, (.&.)), (BitOr, (.|.)), (BitXor, xor)]

-- | Specify each ordered comparison by the outcomes it accepts.
comparisons :: [(CmpOp, [Ordering])]
comparisons = [(CmpEq, [EQ]), (CmpNe, [LT, GT]), (CmpLt, [LT]), (CmpLe, [LT, EQ]), (CmpGt, [GT]), (CmpGe, [GT, EQ])]

-- | Prepare comparison operations with GHC's 0# and 1# result convention.
comparisonCases :: (CmpOp -> PrimOp2) -> Domain -> (Integer -> Integer -> Maybe Ordering) -> [Binary]
comparisonCases op arg order =
    [ Binary (op cmp) arg arg PInt (\x y -> fromIntegral (fromEnum (maybe (cmp == CmpNe) (`elem` accepted) (order x y))))
    | (cmp, accepted) <- comparisons
    ]

-- | All unary semantic operations at one native width.
unaryCases :: Int -> [Unary]
unaryCases n =
    [ Unary OpIntNeg i PInt (signed n . negate)
    , Unary OpWordNot w PWord (\x -> snd (bounds w) - x)
    , Unary OpInt2Word i PWord (unsigned n)
    , Unary OpWord2Int w PInt (signed n)
    , Unary OpOrd charDomain PInt id
    , Unary OpFloatToWord32 floatDomain PWord32 id
    , Unary OpWord32ToFloat word32Domain PFloat id
    , Unary OpDoubleToWord64 doubleDomain PWord64 id
    , Unary OpWord64ToDouble word64Domain PDouble id
    ]
        ++ concat
            [ [ Unary (OpIntSNeg width) si (tag si) (signed k . negate)
              , Unary (OpIntToIntS width) (resizeEdges k i) (tag si) (signed k)
              , Unary (OpIntSToInt width) (resizeEdges n si) PInt (signed n)
              , Unary (OpIntSToWordS width) si (tag sw) (unsigned k)
              , Unary (OpWordSNot width) sw (tag sw) (\x -> snd (bounds sw) - x)
              , Unary (OpWordToWordS width) (resizeEdges k w) (tag sw) (unsigned k)
              , Unary (OpWordSToWord width) (resizeEdges n sw) PWord (unsigned n)
              , Unary (OpWordSToIntS width) sw (tag si) (signed k)
              ]
            | (width, k, si, sw) <- fixed
            ]
  where
    (i, w, _) = machine n

-- | All binary semantic operations at one native width.
binaryCases :: Int -> [Binary]
binaryCases n =
    arith OpIntArith i (signed n)
        ++ arith OpWordArith w (unsigned n)
        ++ bits OpWordBit w
        ++ cmp OpIntCmp i
        ++ cmp OpWordCmp w
        ++ concat
            [ arith (OpIntSArith width) si (signed k)
                ++ arith (OpWordSArith width) sw (unsigned k)
                ++ bits (OpWordSBit width) sw
                ++ cmp (OpIntSCmp width) si
                ++ cmp (OpWordSCmp width) sw
            | (width, k, si, sw) <- fixed
            ]
        ++ cmp OpCharCmp charDomain
        ++ [ Binary OpAddrPlus address i PAddr (\x y -> unsigned n (x + y))
           , Binary OpAddrMinus address address PInt (\x y -> signed n (x - y))
           ]
        ++ cmp OpAddrCmp address
        ++ comparisonCases OpFloatCmp floatDomain (ieeeOrder 8 23)
        ++ comparisonCases OpDoubleCmp doubleDomain (ieeeOrder 11 52)
  where
    (i, w, address) = machine n
    arith op arg wrap =
        [Binary (op k) arg arg (tag arg) (\x y -> wrap (calculate x y)) | (k, calculate) <- arithmetic]
    bits op arg = [Binary (op k) arg arg (tag arg) calculate | (k, calculate) <- bitwise]
    cmp op arg = comparisonCases op arg (\x y -> Just (compare x y))
    ieeeOrder eb fb x y = compare <$> ieee eb fb x <*> ieee eb fb y

-- | Read both the result tag and its numeric value or exact bit pattern.
observed :: Maybe PrimLit -> Maybe (PrimTy, Maybe Integer)
observed = fmap (\result -> (litType result, Lit.litInteger result))

-- | Compare one unary evaluator result with the reference result.
checkUnary :: IntWidth -> Unary -> Integer -> Property
checkUnary iw (Unary op a result reference) x =
    counterexample (show (op, x)) $
        observed (evalPrimOp1Lit iw op (literal a x)) === Just (result, Just (reference x))

-- | Compare one binary evaluator result with the reference result.
checkBinary :: IntWidth -> Binary -> Integer -> Integer -> Property
checkBinary iw (Binary op a b result reference) x y =
    counterexample (show (op, x, y)) $
        observed (evalPrimOp2Lit iw op (literal a x) (literal b y)) === Just (result, Just (reference x y))

-- | Generation visits the full mathematical domain and shrinks within its bounds.
sample :: Domain -> (Integer -> Property) -> Property
sample domain = forAllShrink (chooseInteger (lo, hi)) (filter (\x -> lo <= x && x <= hi) . shrink)
  where
    (lo, hi) = bounds domain

-- | Check the declared unary signature and reject a unit operand.
checkUnaryType :: IntWidth -> Unary -> Property
checkUnaryType iw (Unary op a result _) =
    counterexample (show op) $
        (toPrimTy (primOp1Arg op), toPrimTy (primOp1Res op), observed (evalPrimOp1Lit iw op LUnit))
            === (tag a, result, Nothing)

-- | Check the declared binary signature and reject a unit in either slot.
checkBinaryType :: IntWidth -> Binary -> Property
checkBinaryType iw (Binary op a b result _) =
    counterexample (show op) $
        ( toPrimTy (primOp2Arg1 op)
        , toPrimTy (primOp2Arg2 op)
        , toPrimTy (primOp2Res op)
        , observed (evalPrimOp2Lit iw op LUnit (literal b (fst (bounds b))))
        , observed (evalPrimOp2Lit iw op (literal a (fst (bounds a))) LUnit)
        )
            === (tag a, tag b, result, Nothing, Nothing)

-- | Check fixed edge grids and generated operands for every catalog entry.
widthTests :: String -> IntWidth -> Int -> TestTree
widthTests name iw n =
    testGroup
        name
        [ testProperty ("operand and result types, " ++ counts)
            $ once
            $ conjoin
                ( [ (length us, length (nub [op | Unary op _ _ _ <- us])) === (41, 41)
                  , (length bs, length (nub [op | Binary op _ _ _ _ <- bs])) === (131, 131)
                  ]
                    ++ map (checkUnaryType iw) us
                    ++ map (checkBinaryType iw) bs
                )
        , testProperty ("edge operands, " ++ counts)
            $ once
            $ conjoin
                ( [checkUnary iw u x | u@(Unary _ a _ _) <- us, x <- edges a]
                    ++ [checkBinary iw op x y | op@(Binary _ a b _ _) <- bs, x <- edges a, y <- edges b]
                )
        , testProperty ("generated operands, " ++ counts)
            $ withNumTests 24
            $ conjoin
                ( [sample a (checkUnary iw u) | u@(Unary _ a _ _) <- us]
                    ++ [sample a (\x -> sample b (checkBinary iw op x)) | op@(Binary _ a b _ _) <- bs]
                )
        ]
  where
    us = unaryCases n
    bs = binaryCases n
    counts = show (length us) ++ " unary and " ++ show (length bs) ++ " binary"

-- These wrappers take runtime operands so GHC executes the native primops.
{-# NOINLINE nativeAdd #-}

-- | Execute native signed addition on runtime operands.
nativeAdd :: Int -> Int -> Int
nativeAdd (I# a) (I# b) = I# (a +# b)

{-# NOINLINE nativeWordAdd #-}

-- | Execute native unsigned addition on runtime operands.
nativeWordAdd :: Word -> Word -> Word
nativeWordAdd (W# a) (W# b) = W# (plusWord# a b)

{-# NOINLINE nativeWordToInt #-}

-- | Interpret the native word bits as a signed integer.
nativeWordToInt :: Word -> Int
nativeWordToInt (W# a) = I# (word2Int# a)

{-# NOINLINE nativeNarrow8 #-}

-- | Narrow to a native Int8# and widen the signed result.
nativeNarrow8 :: Int -> Int
nativeNarrow8 (I# a) = I# (int8ToInt# (intToInt8# a))

{-# NOINLINE nativeFloatEq #-}

-- | Execute the native binary32 equality comparison.
nativeFloatEq :: Float -> Float -> Int
nativeFloatEq (F# a) (F# b) = I# (eqFloat# a b)

-- | Compare the evaluator and a real GHC operation with the same reference.
nativeTests :: IntWidth -> Int -> Property
nativeTests iw n =
    conjoin
        [ both "signed addition overflow" (nativeAdd maxBound 1) (run2 (OpIntArith ArithAdd) i i (snd (bounds i)) 1) (fst (bounds i))
        , both "unsigned addition wrap" (nativeWordAdd maxBound 1) (run2 (OpWordArith ArithAdd) w w (snd (bounds w)) 1) 0
        , conjoin [both "word2Int# sign boundary" (nativeWordToInt (fromInteger x)) (run1 OpWord2Int w x) (signed n x) | x <- [2 ^ (n - 1) - 1, 2 ^ (n - 1), 2 ^ n - 1]]
        , conjoin [both "int8 narrowing" (nativeNarrow8 (fromInteger x)) (Lit.litInteger =<< narrowed x) (signed 8 x) | x <- [127, 128, 255, 256, -129]]
        , both "Float# signed zero" (nativeFloatEq (castWord32ToFloat 0) (castWord32ToFloat 0x80000000)) (run2 (OpFloatCmp CmpEq) floatDomain floatDomain 0 0x80000000) 1
        , both "Float# NaN" (nativeFloatEq (castWord32ToFloat 0x7fc00001) (castWord32ToFloat 0x7fc00001)) (run2 (OpFloatCmp CmpEq) floatDomain floatDomain 0x7fc00001 0x7fc00001) 0
        ]
  where
    (i, w, _) = machine n
    both label native kernel expected =
        counterexample label (conjoin [toInteger native === expected, kernel === Just expected])
    run1 op a x = Lit.litInteger =<< evalPrimOp1Lit iw op (literal a x)
    run2 op a b x y = Lit.litInteger =<< evalPrimOp2Lit iw op (literal a x) (literal b y)
    narrowed x = evalPrimOp1Lit iw (OpIntToIntS W8) (literal i x) >>= evalPrimOp1Lit iw (OpIntSToInt W8)

-- | Check both target-width models and a representative native-width subset.
primProperties :: TestTree
primProperties =
    localOption (QuickCheckReplayLegacy 1605) $
        testGroup
            "Machine primitive semantics"
            [ widthTests "32-bit target model" Int32Bits 32
            , widthTests "64-bit target model" Int64Bits 64
            , testProperty ("native GHC corner cases at " ++ show host ++ " bits") $
                once $
                    case host of
                        32 -> nativeTests Int32Bits 32
                        64 -> nativeTests Int64Bits 64
                        _ -> counterexample "unexpected native word width" False
            ]
  where
    host = finiteBitSize (0 :: Word)
