{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure total machine primitive types, widths, and operations for unboxed Core.

This module defines the extended pure primitive types, fixed widths,
bit-vector arithmetic, bitwise operations, comparisons, conversions,
address offsets, and IEEE-754 bit-exact comparisons and casts. All
operations are total and independent of the host architecture.

See Note [Pure machine primitive semantics], Note [LSB-first bit-vector engine],
and Note [Excluded partial primitive operations].
-}
module DHCore.Dep.Prim.Ops (
    BitWidth (..),
    eqBitWidth,
    intWidthBits (..),
    bitsBelowSignW (..),
    bitsCount (..),
    ExtPrimTy (..),
    fromPrimTy (..),
    toPrimTy (..),
    toFromPrimTy,
    fromToPrimTy,
    eqExtPrimTy,
    ExtUnliftedRep (..),
    fromUnliftedRep (..),
    extPrimRep (..),
    eqExtUnliftedRep,
    extPrimRepCompat,
    ExtPrimLit (..),
    fromPrimLit (..),
    toPrimLit (..),
    toFromPrimLit,
    fromToPrimLit,
    extLitTypeFrom,
    litTypeTo,
    extLitType (..),
    eqExtPrimLit,
    extLitLT (..),
    extLitLTIrrefl,
    nullAddrLit,
    CmpOp (..),
    eqCmpOp,
    ArithOp (..),
    eqArithOp,
    BitOp (..),
    eqBitOp,
    PrimOp1 (..),
    eqPrimOp1,
    primOp1Arg (..),
    primOp1Res (..),
    primOp1ArgTy (..),
    primOp1ResTy (..),
    PrimOp2 (..),
    eqPrimOp2,
    primOp2Arg1 (..),
    primOp2Arg2 (..),
    primOp2Res (..),
    primOp2Arg1Ty (..),
    primOp2Arg2Ty (..),
    primOp2ResTy (..),
    toUnsignedBits (..),
    fromUnsignedBits (..),
    toSignedBits (..),
    fromSignedBits (..),
    zeroBitsLike (..),
    notBits (..),
    andBits (..),
    orBits (..),
    xorBits (..),
    addBitVec (..),
    incBits (..),
    negBitVec (..),
    subBitVec (..),
    shiftLeft1 (..),
    mulBitVec (..),
    extendPadBits (..),
    resizeUnsignedBits (..),
    resizeSignedBits (..),
    cmpUnsignedBits (..),
    cmpSignedBits (..),
    evalFloatCmp (..),
    evalDoubleCmp (..),
    addSignedW (..),
    subSignedW (..),
    mulSignedW (..),
    negSignedW (..),
    addUnsignedW (..),
    subUnsignedW (..),
    mulUnsignedW (..),
    plusAddrW (..),
    minusAddrW (..),
    evalPrimOp1 (..),
    evalPrimOp2 (..),
    evalPrimOp1Lit (..),
    evalPrimOp2Lit (..),
    Op1Eval (..),
    evalPrimOp1Ok,
    Op2Eval (..),
    evalPrimOp2Ok,
    Op1LitEval (..),
    evalPrimOp1LitOk,
    Op2LitEval (..),
    evalPrimOp2LitOk,
    HasLen (..),
    hasLenBitsCount,
    notBitsInvolutive,
    andBitsComm,
    orBitsComm,
    xorBitsComm,
    andBitsAssoc,
    orBitsAssoc,
    xorBitsAssoc,
    andBitsIdem,
    orBitsIdem,
    xorBitsSelfZero,
    xorBitsZeroR,
    deMorganAnd,
    deMorganOr,
    addBitVecComm,
    addBitVecZeroR,
    addBitVecAssoc,
    addBitVecNegSelf,
    subBitVecSelf,
    negBitVecInvolutive,
    addSubCancelR,
    subAddCancelR,
    flipOrdering (..),
    cmpUnsignedRefl,
    cmpUnsignedAntiSym,
    cmpSignedRefl,
    cmpSignedAntiSym,
    extendNarrowRoundtrip,
    addrPlusZero,
    addrPlusAssoc,
    addrMinusPlusCancel,
    addrPlusMinusCancel,
    normU (..),
    floatWord32Roundtrip,
    word32FloatRoundtrip,
    doubleWord64Roundtrip,
    word64DoubleRoundtrip,
) where

import DHCore.Dep.Prim (
    Binary (..),
    CodePoint,
    PrimLit (..),
    PrimTy (..),
    Signed (..),
    UnliftedRep (..),
    codePointBits (..),
    litType (..),
    primRep (..),
 )
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..), plus)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Pure machine primitive semantics]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module models the pure, total machine primitive types and operations
needed for unboxed Core:

  * Native target-width Int# and Word# (parameterized by IntWidth: 32 or 64).
  * Fixed-width Int8#, Int16#, Int32#, Int64#, Word8#, Word16#, Word32#, Word64#.
  * Char# (ord# and exact code-point comparisons).
  * Concrete machine Addr# (nullAddr#, wrapping plusAddr# and minusAddr#, and
    unsigned address comparisons). Symbolic LitString addresses stay outside
    numeric address arithmetic and continue to use the importer's literal
    string unpacker.
  * IEEE-754 Float# and Double# bit-cast bijections (castFloatToWord32#,
    castWord32ToFloat#, castDoubleToWord64#, castWord64ToDouble#) and
    bit-exact comparisons (eq/ne/lt/le/gt/ge handling NaN and -0.0 == +0.0).

All comparison operations return an Int# literal (0# for false, 1# for true),
matching GHC.Builtin.PrimOps.
-}

{- Note [LSB-first bit-vector engine]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each fixed-width machine operation converts canonical bijective Binary or
Signed literals into an LSB-first List Bool of exact width 8, 16, 32, or 64,
runs a structurally total bit-vector operation, and converts the result back
into canonical Binary or Signed form.

Unsigned and two's-complement signed integers share the same modular adder,
subtractor, negator, and multiplier modulo 2^n. Fixed bit-vector lengths bound
every loop to at most 64 steps and allow direct inductive proofs of the
abelian-group, Boolean-algebra, comparison, and resize roundtrip laws.
-}

{- Note [Excluded partial primitive operations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Partial, unchecked, or platform-dependent GHC primops stay strictly outside
PrimOp1 and PrimOp2:

  * quotInt#, remInt#, quotWord#, remWord#, remAddr# (division by zero or
    minBound / (-1) overflow).
  * chr# (unchecked outside 0..0x10FFFF).
  * uncheckedShiftL#, uncheckedShiftRL#, uncheckedIShiftL#,
    uncheckedIShiftRA#, uncheckedIShiftRL# (undefined when shift count is
    negative or >= word width).
  * Floating-point arithmetic (plusFloat#, timesDouble#, etc.) whose NaN
    payload propagation depends on target hardware.
  * Arbitrary non-phantom UnivCo coercions and FFI / IO primops.
-}

-- | Exact bit widths for fixed-size primitive integer and word types.
data BitWidth = W8 | W16 | W32 | W64
    deriving (Eq, Show)

-- | Decide equality of fixed bit widths.
eqBitWidth :: foreach (a :: BitWidth) (b :: BitWidth) -> Maybe (a :~: b)
eqBitWidth W8 W8 = Just Refl
eqBitWidth W16 W16 = Just Refl
eqBitWidth W32 W32 = Just Refl
eqBitWidth W64 W64 = Just Refl
eqBitWidth _ _ = Nothing

-- | Convert a target native Int# width to its fixed bit width.
intWidthBits :: IntWidth -> BitWidth
intWidthBits Int32Bits = W32
intWidthBits Int64Bits = W64

-- | Double a bit count while excluding one sign bit.
doubleBelow :: Nat -> Nat
doubleBelow n = Succ (plus n n)

-- | Number of bits below the sign bit (7, 15, 31, or 63).
bitsBelowSignW :: BitWidth -> Nat
bitsBelowSignW W8 = doubleBelow (doubleBelow (doubleBelow Zero))
bitsBelowSignW W16 = doubleBelow (doubleBelow (doubleBelow (doubleBelow Zero)))
bitsBelowSignW W32 = doubleBelow (doubleBelow (doubleBelow (doubleBelow (doubleBelow Zero))))
bitsBelowSignW W64 = doubleBelow (doubleBelow (doubleBelow (doubleBelow (doubleBelow (doubleBelow Zero)))))

-- | Exact number of bits in a fixed width (8, 16, 32, or 64).
bitsCount :: BitWidth -> Nat
bitsCount w = Succ (bitsBelowSignW w)

-- | Extended unboxed primitive types, strictly extending 'PrimTy'.
data ExtPrimTy
    = EPInt
    | EPChar
    | EPWord
    | EPFloat
    | EPDouble
    | EPByteArray
    | EPUnit
    | EPAddr
    | EPInt8
    | EPInt16
    | EPInt32
    | EPInt64
    | EPWord8
    | EPWord16
    | EPWord32
    | EPWord64
    deriving (Eq, Show)

-- | Embed an existing kernel 'PrimTy' into 'ExtPrimTy'.
fromPrimTy :: PrimTy -> ExtPrimTy
fromPrimTy PInt = EPInt
fromPrimTy PChar = EPChar
fromPrimTy PWord = EPWord
fromPrimTy PFloat = EPFloat
fromPrimTy PDouble = EPDouble
fromPrimTy PByteArray = EPByteArray
fromPrimTy PUnit = EPUnit
fromPrimTy PAddr = EPAddr
fromPrimTy PInt8 = EPInt8
fromPrimTy PInt16 = EPInt16
fromPrimTy PInt32 = EPInt32
fromPrimTy PInt64 = EPInt64
fromPrimTy PWord8 = EPWord8
fromPrimTy PWord16 = EPWord16
fromPrimTy PWord32 = EPWord32
fromPrimTy PWord64 = EPWord64

-- | Convert an 'ExtPrimTy' back to the kernel 'PrimTy'.
toPrimTy :: ExtPrimTy -> PrimTy
toPrimTy EPInt = PInt
toPrimTy EPChar = PChar
toPrimTy EPWord = PWord
toPrimTy EPFloat = PFloat
toPrimTy EPDouble = PDouble
toPrimTy EPByteArray = PByteArray
toPrimTy EPUnit = PUnit
toPrimTy EPAddr = PAddr
toPrimTy EPInt8 = PInt8
toPrimTy EPInt16 = PInt16
toPrimTy EPInt32 = PInt32
toPrimTy EPInt64 = PInt64
toPrimTy EPWord8 = PWord8
toPrimTy EPWord16 = PWord16
toPrimTy EPWord32 = PWord32
toPrimTy EPWord64 = PWord64

-- | Roundtrip: converting 'PrimTy' through 'ExtPrimTy' is the identity.
toFromPrimTy :: foreach (p :: PrimTy) -> toPrimTy (fromPrimTy p) :~: p
toFromPrimTy PInt = Refl
toFromPrimTy PChar = Refl
toFromPrimTy PWord = Refl
toFromPrimTy PFloat = Refl
toFromPrimTy PDouble = Refl
toFromPrimTy PByteArray = Refl
toFromPrimTy PUnit = Refl
toFromPrimTy PAddr = Refl
toFromPrimTy PInt8 = Refl
toFromPrimTy PInt16 = Refl
toFromPrimTy PInt32 = Refl
toFromPrimTy PInt64 = Refl
toFromPrimTy PWord8 = Refl
toFromPrimTy PWord16 = Refl
toFromPrimTy PWord32 = Refl
toFromPrimTy PWord64 = Refl

-- | Roundtrip: converting 'ExtPrimTy' through 'PrimTy' is the identity.
fromToPrimTy :: foreach (p :: ExtPrimTy) -> fromPrimTy (toPrimTy p) :~: p
fromToPrimTy EPInt = Refl
fromToPrimTy EPChar = Refl
fromToPrimTy EPWord = Refl
fromToPrimTy EPFloat = Refl
fromToPrimTy EPDouble = Refl
fromToPrimTy EPByteArray = Refl
fromToPrimTy EPUnit = Refl
fromToPrimTy EPAddr = Refl
fromToPrimTy EPInt8 = Refl
fromToPrimTy EPInt16 = Refl
fromToPrimTy EPInt32 = Refl
fromToPrimTy EPInt64 = Refl
fromToPrimTy EPWord8 = Refl
fromToPrimTy EPWord16 = Refl
fromToPrimTy EPWord32 = Refl
fromToPrimTy EPWord64 = Refl

-- | Select the signed fixed-width primitive type for a 'BitWidth'.
intSTy :: BitWidth -> ExtPrimTy
intSTy W8 = EPInt8
intSTy W16 = EPInt16
intSTy W32 = EPInt32
intSTy W64 = EPInt64

-- | Select the unsigned fixed-width primitive type for a 'BitWidth'.
wordSTy :: BitWidth -> ExtPrimTy
wordSTy W8 = EPWord8
wordSTy W16 = EPWord16
wordSTy W32 = EPWord32
wordSTy W64 = EPWord64

-- | Decide equality of extended primitive types.
eqExtPrimTy :: foreach (a :: ExtPrimTy) (b :: ExtPrimTy) -> Maybe (a :~: b)
eqExtPrimTy EPInt EPInt = Just Refl
eqExtPrimTy EPChar EPChar = Just Refl
eqExtPrimTy EPWord EPWord = Just Refl
eqExtPrimTy EPFloat EPFloat = Just Refl
eqExtPrimTy EPDouble EPDouble = Just Refl
eqExtPrimTy EPByteArray EPByteArray = Just Refl
eqExtPrimTy EPUnit EPUnit = Just Refl
eqExtPrimTy EPAddr EPAddr = Just Refl
eqExtPrimTy EPInt8 EPInt8 = Just Refl
eqExtPrimTy EPInt16 EPInt16 = Just Refl
eqExtPrimTy EPInt32 EPInt32 = Just Refl
eqExtPrimTy EPInt64 EPInt64 = Just Refl
eqExtPrimTy EPWord8 EPWord8 = Just Refl
eqExtPrimTy EPWord16 EPWord16 = Just Refl
eqExtPrimTy EPWord32 EPWord32 = Just Refl
eqExtPrimTy EPWord64 EPWord64 = Just Refl
eqExtPrimTy _ _ = Nothing

-- | Extended unlifted runtime representations, strictly extending 'UnliftedRep'.
data ExtUnliftedRep
    = EIntRep
    | EWordRep
    | EFloatRep
    | EDoubleRep
    | EBoxedUnliftedRep
    | EZeroBitRep
    | ELiftedSoloRep
    | EAddrRep
    | EInt8Rep
    | EInt16Rep
    | EInt32Rep
    | EInt64Rep
    | EWord8Rep
    | EWord16Rep
    | EWord32Rep
    | EWord64Rep
    deriving (Eq, Show)

-- | Embed an existing kernel 'UnliftedRep' into 'ExtUnliftedRep'.
fromUnliftedRep :: UnliftedRep -> ExtUnliftedRep
fromUnliftedRep IntRep = EIntRep
fromUnliftedRep WordRep = EWordRep
fromUnliftedRep FloatRep = EFloatRep
fromUnliftedRep DoubleRep = EDoubleRep
fromUnliftedRep BoxedUnliftedRep = EBoxedUnliftedRep
fromUnliftedRep ZeroBitRep = EZeroBitRep
fromUnliftedRep LiftedSoloRep = ELiftedSoloRep
fromUnliftedRep AddrRep = EAddrRep
fromUnliftedRep Int8Rep = EInt8Rep
fromUnliftedRep Int16Rep = EInt16Rep
fromUnliftedRep Int32Rep = EInt32Rep
fromUnliftedRep Int64Rep = EInt64Rep
fromUnliftedRep Word8Rep = EWord8Rep
fromUnliftedRep Word16Rep = EWord16Rep
fromUnliftedRep Word32Rep = EWord32Rep
fromUnliftedRep Word64Rep = EWord64Rep

-- | Runtime representation of each extended primitive type.
extPrimRep :: ExtPrimTy -> ExtUnliftedRep
extPrimRep EPInt = EIntRep
extPrimRep EPChar = EWordRep
extPrimRep EPWord = EWordRep
extPrimRep EPFloat = EFloatRep
extPrimRep EPDouble = EDoubleRep
extPrimRep EPByteArray = EBoxedUnliftedRep
extPrimRep EPUnit = EZeroBitRep
extPrimRep EPAddr = EAddrRep
extPrimRep EPInt8 = EInt8Rep
extPrimRep EPInt16 = EInt16Rep
extPrimRep EPInt32 = EInt32Rep
extPrimRep EPInt64 = EInt64Rep
extPrimRep EPWord8 = EWord8Rep
extPrimRep EPWord16 = EWord16Rep
extPrimRep EPWord32 = EWord32Rep
extPrimRep EPWord64 = EWord64Rep

-- | Decide equality of extended unlifted representations.
eqExtUnliftedRep :: foreach (a :: ExtUnliftedRep) (b :: ExtUnliftedRep) -> Maybe (a :~: b)
eqExtUnliftedRep EIntRep EIntRep = Just Refl
eqExtUnliftedRep EWordRep EWordRep = Just Refl
eqExtUnliftedRep EFloatRep EFloatRep = Just Refl
eqExtUnliftedRep EDoubleRep EDoubleRep = Just Refl
eqExtUnliftedRep EBoxedUnliftedRep EBoxedUnliftedRep = Just Refl
eqExtUnliftedRep EZeroBitRep EZeroBitRep = Just Refl
eqExtUnliftedRep ELiftedSoloRep ELiftedSoloRep = Just Refl
eqExtUnliftedRep EAddrRep EAddrRep = Just Refl
eqExtUnliftedRep EInt8Rep EInt8Rep = Just Refl
eqExtUnliftedRep EInt16Rep EInt16Rep = Just Refl
eqExtUnliftedRep EInt32Rep EInt32Rep = Just Refl
eqExtUnliftedRep EInt64Rep EInt64Rep = Just Refl
eqExtUnliftedRep EWord8Rep EWord8Rep = Just Refl
eqExtUnliftedRep EWord16Rep EWord16Rep = Just Refl
eqExtUnliftedRep EWord32Rep EWord32Rep = Just Refl
eqExtUnliftedRep EWord64Rep EWord64Rep = Just Refl
eqExtUnliftedRep _ _ = Nothing

-- | Embedding 'PrimTy' commutes with runtime representation lookup.
extPrimRepCompat :: foreach (p :: PrimTy) -> extPrimRep (fromPrimTy p) :~: fromUnliftedRep (primRep p)
extPrimRepCompat PInt = Refl
extPrimRepCompat PChar = Refl
extPrimRepCompat PWord = Refl
extPrimRepCompat PFloat = Refl
extPrimRepCompat PDouble = Refl
extPrimRepCompat PByteArray = Refl
extPrimRepCompat PUnit = Refl
extPrimRepCompat PAddr = Refl
extPrimRepCompat PInt8 = Refl
extPrimRepCompat PInt16 = Refl
extPrimRepCompat PInt32 = Refl
extPrimRepCompat PInt64 = Refl
extPrimRepCompat PWord8 = Refl
extPrimRepCompat PWord16 = Refl
extPrimRepCompat PWord32 = Refl
extPrimRepCompat PWord64 = Refl

-- | Extended primitive literals, strictly extending 'PrimLit'.
data ExtPrimLit
    = ELInt Signed
    | ELChar CodePoint
    | ELWord Binary
    | ELFloat Bits32
    | ELDouble Bits64
    | ELBigNat Binary
    | ELUnit
    | ELAddr Binary
    | ELInt8 Signed
    | ELInt16 Signed
    | ELInt32 Signed
    | ELInt64 Signed
    | ELWord8 Binary
    | ELWord16 Binary
    | ELWord32 Binary
    | ELWord64 Binary
    deriving (Eq, Show)

-- | Embed an existing kernel 'PrimLit' into 'ExtPrimLit'.
fromPrimLit :: PrimLit -> ExtPrimLit
fromPrimLit (LInt n) = ELInt n
fromPrimLit (LChar c) = ELChar c
fromPrimLit (LWord w) = ELWord w
fromPrimLit (LFloat f) = ELFloat f
fromPrimLit (LDouble d) = ELDouble d
fromPrimLit (LBigNat b) = ELBigNat b
fromPrimLit LUnit = ELUnit
fromPrimLit (LAddr a) = ELAddr a
fromPrimLit (LInt8 n) = ELInt8 n
fromPrimLit (LInt16 n) = ELInt16 n
fromPrimLit (LInt32 n) = ELInt32 n
fromPrimLit (LInt64 n) = ELInt64 n
fromPrimLit (LWord8 w) = ELWord8 w
fromPrimLit (LWord16 w) = ELWord16 w
fromPrimLit (LWord32 w) = ELWord32 w
fromPrimLit (LWord64 w) = ELWord64 w

-- | Convert an 'ExtPrimLit' back to the kernel 'PrimLit'.
toPrimLit :: ExtPrimLit -> PrimLit
toPrimLit (ELInt n) = LInt n
toPrimLit (ELChar c) = LChar c
toPrimLit (ELWord w) = LWord w
toPrimLit (ELFloat f) = LFloat f
toPrimLit (ELDouble d) = LDouble d
toPrimLit (ELBigNat b) = LBigNat b
toPrimLit ELUnit = LUnit
toPrimLit (ELAddr a) = LAddr a
toPrimLit (ELInt8 n) = LInt8 n
toPrimLit (ELInt16 n) = LInt16 n
toPrimLit (ELInt32 n) = LInt32 n
toPrimLit (ELInt64 n) = LInt64 n
toPrimLit (ELWord8 w) = LWord8 w
toPrimLit (ELWord16 w) = LWord16 w
toPrimLit (ELWord32 w) = LWord32 w
toPrimLit (ELWord64 w) = LWord64 w

-- | Roundtrip: converting 'PrimLit' through 'ExtPrimLit' is the identity.
toFromPrimLit :: foreach (l :: PrimLit) -> toPrimLit (fromPrimLit l) :~: l
toFromPrimLit (LInt _) = Refl
toFromPrimLit (LChar _) = Refl
toFromPrimLit (LWord _) = Refl
toFromPrimLit (LFloat _) = Refl
toFromPrimLit (LDouble _) = Refl
toFromPrimLit (LBigNat _) = Refl
toFromPrimLit LUnit = Refl
toFromPrimLit (LAddr _) = Refl
toFromPrimLit (LInt8 _) = Refl
toFromPrimLit (LInt16 _) = Refl
toFromPrimLit (LInt32 _) = Refl
toFromPrimLit (LInt64 _) = Refl
toFromPrimLit (LWord8 _) = Refl
toFromPrimLit (LWord16 _) = Refl
toFromPrimLit (LWord32 _) = Refl
toFromPrimLit (LWord64 _) = Refl

-- | Roundtrip: converting 'ExtPrimLit' through 'PrimLit' is the identity.
fromToPrimLit :: foreach (l :: ExtPrimLit) -> fromPrimLit (toPrimLit l) :~: l
fromToPrimLit (ELInt _) = Refl
fromToPrimLit (ELChar _) = Refl
fromToPrimLit (ELWord _) = Refl
fromToPrimLit (ELFloat _) = Refl
fromToPrimLit (ELDouble _) = Refl
fromToPrimLit (ELBigNat _) = Refl
fromToPrimLit ELUnit = Refl
fromToPrimLit (ELAddr _) = Refl
fromToPrimLit (ELInt8 _) = Refl
fromToPrimLit (ELInt16 _) = Refl
fromToPrimLit (ELInt32 _) = Refl
fromToPrimLit (ELInt64 _) = Refl
fromToPrimLit (ELWord8 _) = Refl
fromToPrimLit (ELWord16 _) = Refl
fromToPrimLit (ELWord32 _) = Refl
fromToPrimLit (ELWord64 _) = Refl

-- | 'fromPrimLit' preserves literal types.
extLitTypeFrom :: foreach (l :: PrimLit) -> extLitType (fromPrimLit l) :~: fromPrimTy (litType l)
extLitTypeFrom (LInt _) = Refl
extLitTypeFrom (LChar _) = Refl
extLitTypeFrom (LWord _) = Refl
extLitTypeFrom (LFloat _) = Refl
extLitTypeFrom (LDouble _) = Refl
extLitTypeFrom (LBigNat _) = Refl
extLitTypeFrom LUnit = Refl
extLitTypeFrom (LAddr _) = Refl
extLitTypeFrom (LInt8 _) = Refl
extLitTypeFrom (LInt16 _) = Refl
extLitTypeFrom (LInt32 _) = Refl
extLitTypeFrom (LInt64 _) = Refl
extLitTypeFrom (LWord8 _) = Refl
extLitTypeFrom (LWord16 _) = Refl
extLitTypeFrom (LWord32 _) = Refl
extLitTypeFrom (LWord64 _) = Refl

-- | 'toPrimLit' preserves literal types.
litTypeTo :: foreach (l :: ExtPrimLit) -> litType (toPrimLit l) :~: toPrimTy (extLitType l)
litTypeTo (ELInt _) = Refl
litTypeTo (ELChar _) = Refl
litTypeTo (ELWord _) = Refl
litTypeTo (ELFloat _) = Refl
litTypeTo (ELDouble _) = Refl
litTypeTo (ELBigNat _) = Refl
litTypeTo ELUnit = Refl
litTypeTo (ELAddr _) = Refl
litTypeTo (ELInt8 _) = Refl
litTypeTo (ELInt16 _) = Refl
litTypeTo (ELInt32 _) = Refl
litTypeTo (ELInt64 _) = Refl
litTypeTo (ELWord8 _) = Refl
litTypeTo (ELWord16 _) = Refl
litTypeTo (ELWord32 _) = Refl
litTypeTo (ELWord64 _) = Refl

-- | Null machine address literal (@nullAddr#@).
nullAddrLit :: ExtPrimLit
nullAddrLit = ELAddr BZero

-- | Exact extended primitive type of a literal.
extLitType :: ExtPrimLit -> ExtPrimTy
extLitType (ELInt _) = EPInt
extLitType (ELChar _) = EPChar
extLitType (ELWord _) = EPWord
extLitType (ELFloat _) = EPFloat
extLitType (ELDouble _) = EPDouble
extLitType (ELBigNat _) = EPByteArray
extLitType ELUnit = EPUnit
extLitType (ELAddr _) = EPAddr
extLitType (ELInt8 _) = EPInt8
extLitType (ELInt16 _) = EPInt16
extLitType (ELInt32 _) = EPInt32
extLitType (ELInt64 _) = EPInt64
extLitType (ELWord8 _) = EPWord8
extLitType (ELWord16 _) = EPWord16
extLitType (ELWord32 _) = EPWord32
extLitType (ELWord64 _) = EPWord64

-- | Decide equality of binary magnitudes.
eqBin :: foreach (a :: Binary) (b :: Binary) -> Maybe (a :~: b)
eqBin BZero BZero = Just Refl
eqBin (B1 a) (B1 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBin (B2 a) (B2 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBin _ _ = Nothing

-- | Decide equality of signed literals.
eqSig :: foreach (a :: Signed) (b :: Signed) -> Maybe (a :~: b)
eqSig (Nonnegative a) (Nonnegative b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqSig (Negative a) (Negative b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqSig _ _ = Nothing

-- | Decide equality of extended primitive literals.
eqExtPrimLit :: foreach (a :: ExtPrimLit) (b :: ExtPrimLit) -> Maybe (a :~: b)
eqExtPrimLit (ELInt a) (ELInt b) = case eqSig a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELChar (CodePoint a)) (ELChar (CodePoint b)) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELWord a) (ELWord b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELFloat (Bits32 a)) (ELFloat (Bits32 b)) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELDouble (Bits64 a)) (ELDouble (Bits64 b)) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELBigNat a) (ELBigNat b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit ELUnit ELUnit = Just Refl
eqExtPrimLit (ELAddr a) (ELAddr b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELInt8 a) (ELInt8 b) = case eqSig a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELInt16 a) (ELInt16 b) = case eqSig a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELInt32 a) (ELInt32 b) = case eqSig a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELInt64 a) (ELInt64 b) = case eqSig a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELWord8 a) (ELWord8 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELWord16 a) (ELWord16 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELWord32 a) (ELWord32 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit (ELWord64 a) (ELWord64 b) = case eqBin a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqExtPrimLit _ _ = Nothing

-- | Strict numeric order on bijective binary magnitudes.
binLT :: Binary -> Binary -> Bool
binLT BZero BZero = False
binLT BZero _ = True
binLT _ BZero = False
binLT (B1 a) (B1 b) = binLT a b
binLT (B1 a) (B2 b) = not (binLT b a)
binLT (B2 a) (B1 b) = binLT a b
binLT (B2 a) (B2 b) = binLT a b

-- | No bijective magnitude is strictly less than itself.
binLTIrrefl :: foreach (a :: Binary) -> binLT a a :~: False
binLTIrrefl BZero = Refl
binLTIrrefl (B1 a) = binLTIrrefl a
binLTIrrefl (B2 a) = binLTIrrefl a

-- | Strict numeric order on signed integers.
signedLT :: Signed -> Signed -> Bool
signedLT (Nonnegative a) (Nonnegative b) = binLT a b
signedLT (Negative a) (Negative b) = binLT b a
signedLT (Negative _) (Nonnegative _) = True
signedLT (Nonnegative _) (Negative _) = False

-- | No signed integer is strictly less than itself.
signedLTIrrefl :: foreach (a :: Signed) -> signedLT a a :~: False
signedLTIrrefl (Nonnegative a) = binLTIrrefl a
signedLTIrrefl (Negative a) = binLTIrrefl a

-- | Strict case-key order for extended primitive literals of one type.
extLitLT :: ExtPrimLit -> ExtPrimLit -> Bool
extLitLT (ELInt a) (ELInt b) = signedLT a b
extLitLT (ELChar (CodePoint a)) (ELChar (CodePoint b)) = binLT a b
extLitLT (ELWord a) (ELWord b) = binLT a b
extLitLT (ELFloat (Bits32 a)) (ELFloat (Bits32 b)) = binLT a b
extLitLT (ELDouble (Bits64 a)) (ELDouble (Bits64 b)) = binLT a b
extLitLT (ELBigNat a) (ELBigNat b) = binLT a b
extLitLT (ELAddr a) (ELAddr b) = binLT a b
extLitLT (ELInt8 a) (ELInt8 b) = signedLT a b
extLitLT (ELInt16 a) (ELInt16 b) = signedLT a b
extLitLT (ELInt32 a) (ELInt32 b) = signedLT a b
extLitLT (ELInt64 a) (ELInt64 b) = signedLT a b
extLitLT (ELWord8 a) (ELWord8 b) = binLT a b
extLitLT (ELWord16 a) (ELWord16 b) = binLT a b
extLitLT (ELWord32 a) (ELWord32 b) = binLT a b
extLitLT (ELWord64 a) (ELWord64 b) = binLT a b
extLitLT _ _ = False

-- | No extended primitive literal is strictly less than itself.
extLitLTIrrefl :: foreach (a :: ExtPrimLit) -> extLitLT a a :~: False
extLitLTIrrefl (ELInt a) = signedLTIrrefl a
extLitLTIrrefl (ELChar (CodePoint a)) = binLTIrrefl a
extLitLTIrrefl (ELWord a) = binLTIrrefl a
extLitLTIrrefl (ELFloat (Bits32 a)) = binLTIrrefl a
extLitLTIrrefl (ELDouble (Bits64 a)) = binLTIrrefl a
extLitLTIrrefl (ELBigNat a) = binLTIrrefl a
extLitLTIrrefl ELUnit = Refl
extLitLTIrrefl (ELAddr a) = binLTIrrefl a
extLitLTIrrefl (ELInt8 a) = signedLTIrrefl a
extLitLTIrrefl (ELInt16 a) = signedLTIrrefl a
extLitLTIrrefl (ELInt32 a) = signedLTIrrefl a
extLitLTIrrefl (ELInt64 a) = signedLTIrrefl a
extLitLTIrrefl (ELWord8 a) = binLTIrrefl a
extLitLTIrrefl (ELWord16 a) = binLTIrrefl a
extLitLTIrrefl (ELWord32 a) = binLTIrrefl a
extLitLTIrrefl (ELWord64 a) = binLTIrrefl a

-- | Primitive comparison operators returning @0#@ or @1#@.
data CmpOp = CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe
    deriving (Eq, Show)

-- | Decide equality of comparison operators.
eqCmpOp :: foreach (a :: CmpOp) (b :: CmpOp) -> Maybe (a :~: b)
eqCmpOp CmpEq CmpEq = Just Refl
eqCmpOp CmpNe CmpNe = Just Refl
eqCmpOp CmpLt CmpLt = Just Refl
eqCmpOp CmpLe CmpLe = Just Refl
eqCmpOp CmpGt CmpGt = Just Refl
eqCmpOp CmpGe CmpGe = Just Refl
eqCmpOp _ _ = Nothing

-- | Primitive wrapping modular arithmetic operators.
data ArithOp = ArithAdd | ArithSub | ArithMul
    deriving (Eq, Show)

-- | Decide equality of arithmetic operators.
eqArithOp :: foreach (a :: ArithOp) (b :: ArithOp) -> Maybe (a :~: b)
eqArithOp ArithAdd ArithAdd = Just Refl
eqArithOp ArithSub ArithSub = Just Refl
eqArithOp ArithMul ArithMul = Just Refl
eqArithOp _ _ = Nothing

-- | Primitive bitwise binary operators.
data BitOp = BitAnd | BitOr | BitXor
    deriving (Eq, Show)

-- | Decide equality of bitwise operators.
eqBitOp :: foreach (a :: BitOp) (b :: BitOp) -> Maybe (a :~: b)
eqBitOp BitAnd BitAnd = Just Refl
eqBitOp BitOr BitOr = Just Refl
eqBitOp BitXor BitXor = Just Refl
eqBitOp _ _ = Nothing

-- | Pure total unary machine primitive operations.
data PrimOp1
    = -- | @negateInt# :: Int# -> Int#@.
      OpIntNeg
    | -- | @not# :: Word# -> Word#@.
      OpWordNot
    | -- | @int2Word# :: Int# -> Word#@.
      OpInt2Word
    | -- | @word2Int# :: Word# -> Int#@.
      OpWord2Int
    | -- | @ord# :: Char# -> Int#@.
      OpOrd
    | -- | @negateInt8#@ .. @negateInt64#@.
      OpIntSNeg BitWidth
    | -- | @intToInt8#@ .. @intToInt64#@.
      OpIntToIntS BitWidth
    | -- | @int8ToInt#@ .. @int64ToInt#@.
      OpIntSToInt BitWidth
    | -- | @int8ToWord8#@ .. @int64ToWord64#@.
      OpIntSToWordS BitWidth
    | -- | @notWord8#@ .. @notWord64#@.
      OpWordSNot BitWidth
    | -- | @wordToWord8#@ .. @wordToWord64#@.
      OpWordToWordS BitWidth
    | -- | @word8ToWord#@ .. @word64ToWord#@.
      OpWordSToWord BitWidth
    | -- | @word8ToInt8#@ .. @word64ToInt64#@.
      OpWordSToIntS BitWidth
    | -- | @castFloatToWord32# :: Float# -> Word32#@.
      OpFloatToWord32
    | -- | @castWord32ToFloat# :: Word32# -> Float#@.
      OpWord32ToFloat
    | -- | @castDoubleToWord64# :: Double# -> Word64#@.
      OpDoubleToWord64
    | -- | @castWord64ToDouble# :: Word64# -> Double#@.
      OpWord64ToDouble
    deriving (Eq, Show)

-- | Decide equality of unary primitive operations.
eqPrimOp1 :: foreach (a :: PrimOp1) (b :: PrimOp1) -> Maybe (a :~: b)
eqPrimOp1 OpIntNeg OpIntNeg = Just Refl
eqPrimOp1 OpWordNot OpWordNot = Just Refl
eqPrimOp1 OpInt2Word OpInt2Word = Just Refl
eqPrimOp1 OpWord2Int OpWord2Int = Just Refl
eqPrimOp1 OpOrd OpOrd = Just Refl
eqPrimOp1 (OpIntSNeg w1) (OpIntSNeg w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 (OpIntToIntS w1) (OpIntToIntS w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 (OpIntSToInt w1) (OpIntSToInt w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 (OpIntSToWordS w1) (OpIntSToWordS w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 (OpWordSNot w1) (OpWordSNot w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 (OpWordToWordS w1) (OpWordToWordS w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 (OpWordSToWord w1) (OpWordSToWord w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 (OpWordSToIntS w1) (OpWordSToIntS w2) = case eqBitWidth w1 w2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp1 OpFloatToWord32 OpFloatToWord32 = Just Refl
eqPrimOp1 OpWord32ToFloat OpWord32ToFloat = Just Refl
eqPrimOp1 OpDoubleToWord64 OpDoubleToWord64 = Just Refl
eqPrimOp1 OpWord64ToDouble OpWord64ToDouble = Just Refl
eqPrimOp1 _ _ = Nothing

-- | Argument primitive type of a unary primitive operation.
primOp1Arg :: PrimOp1 -> ExtPrimTy
primOp1Arg OpIntNeg = EPInt
primOp1Arg OpWordNot = EPWord
primOp1Arg OpInt2Word = EPInt
primOp1Arg OpWord2Int = EPWord
primOp1Arg OpOrd = EPChar
primOp1Arg (OpIntSNeg w) = intSTy w
primOp1Arg (OpIntToIntS _) = EPInt
primOp1Arg (OpIntSToInt w) = intSTy w
primOp1Arg (OpIntSToWordS w) = intSTy w
primOp1Arg (OpWordSNot w) = wordSTy w
primOp1Arg (OpWordToWordS _) = EPWord
primOp1Arg (OpWordSToWord w) = wordSTy w
primOp1Arg (OpWordSToIntS w) = wordSTy w
primOp1Arg OpFloatToWord32 = EPFloat
primOp1Arg OpWord32ToFloat = EPWord32
primOp1Arg OpDoubleToWord64 = EPDouble
primOp1Arg OpWord64ToDouble = EPWord64

-- | Result primitive type of a unary primitive operation.
primOp1Res :: PrimOp1 -> ExtPrimTy
primOp1Res OpIntNeg = EPInt
primOp1Res OpWordNot = EPWord
primOp1Res OpInt2Word = EPWord
primOp1Res OpWord2Int = EPInt
primOp1Res OpOrd = EPInt
primOp1Res (OpIntSNeg w) = intSTy w
primOp1Res (OpIntToIntS w) = intSTy w
primOp1Res (OpIntSToInt _) = EPInt
primOp1Res (OpIntSToWordS w) = wordSTy w
primOp1Res (OpWordSNot w) = wordSTy w
primOp1Res (OpWordToWordS w) = wordSTy w
primOp1Res (OpWordSToWord _) = EPWord
primOp1Res (OpWordSToIntS w) = intSTy w
primOp1Res OpFloatToWord32 = EPWord32
primOp1Res OpWord32ToFloat = EPFloat
primOp1Res OpDoubleToWord64 = EPWord64
primOp1Res OpWord64ToDouble = EPDouble

-- | Pure total binary machine primitive operations.
data PrimOp2
    = -- | @+#@, @-#@, @*#@ on native @Int#@.
      OpIntArith ArithOp
    | -- | @==#@ .. @>=#@ on native @Int#@.
      OpIntCmp CmpOp
    | -- | @plusWord#@, @minusWord#@, @timesWord#@ on native @Word#@.
      OpWordArith ArithOp
    | -- | @and#@, @or#@, @xor#@ on native @Word#@.
      OpWordBit BitOp
    | -- | @eqWord#@ .. @geWord#@ on native @Word#@.
      OpWordCmp CmpOp
    | -- | Fixed-width signed addition, subtraction, multiplication.
      OpIntSArith BitWidth ArithOp
    | -- | Fixed-width signed comparisons.
      OpIntSCmp BitWidth CmpOp
    | -- | Fixed-width unsigned addition, subtraction, multiplication.
      OpWordSArith BitWidth ArithOp
    | -- | Fixed-width unsigned bitwise operations.
      OpWordSBit BitWidth BitOp
    | -- | Fixed-width unsigned comparisons.
      OpWordSCmp BitWidth CmpOp
    | -- | @eqChar#@ .. @geChar#@.
      OpCharCmp CmpOp
    | -- | @plusAddr# :: Addr# -> Int# -> Addr#@.
      OpAddrPlus
    | -- | @minusAddr# :: Addr# -> Addr# -> Int#@.
      OpAddrMinus
    | -- | @eqAddr#@ .. @geAddr#@.
      OpAddrCmp CmpOp
    | -- | @eqFloat#@ .. @geFloat#@ (IEEE-754 exact).
      OpFloatCmp CmpOp
    | -- | @==##@ .. @>=##@ (IEEE-754 exact).
      OpDoubleCmp CmpOp
    deriving (Eq, Show)

-- | Decide equality of binary primitive operations.
eqPrimOp2 :: foreach (a :: PrimOp2) (b :: PrimOp2) -> Maybe (a :~: b)
eqPrimOp2 (OpIntArith o1) (OpIntArith o2) = case eqArithOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 (OpIntCmp o1) (OpIntCmp o2) = case eqCmpOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 (OpWordArith o1) (OpWordArith o2) = case eqArithOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 (OpWordBit o1) (OpWordBit o2) = case eqBitOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 (OpWordCmp o1) (OpWordCmp o2) = case eqCmpOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 (OpIntSArith w1 o1) (OpIntSArith w2 o2) = case eqBitWidth w1 w2 of
    Just Refl -> case eqArithOp o1 o2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqPrimOp2 (OpIntSCmp w1 o1) (OpIntSCmp w2 o2) = case eqBitWidth w1 w2 of
    Just Refl -> case eqCmpOp o1 o2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqPrimOp2 (OpWordSArith w1 o1) (OpWordSArith w2 o2) = case eqBitWidth w1 w2 of
    Just Refl -> case eqArithOp o1 o2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqPrimOp2 (OpWordSBit w1 o1) (OpWordSBit w2 o2) = case eqBitWidth w1 w2 of
    Just Refl -> case eqBitOp o1 o2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqPrimOp2 (OpWordSCmp w1 o1) (OpWordSCmp w2 o2) = case eqBitWidth w1 w2 of
    Just Refl -> case eqCmpOp o1 o2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqPrimOp2 (OpCharCmp o1) (OpCharCmp o2) = case eqCmpOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 OpAddrPlus OpAddrPlus = Just Refl
eqPrimOp2 OpAddrMinus OpAddrMinus = Just Refl
eqPrimOp2 (OpAddrCmp o1) (OpAddrCmp o2) = case eqCmpOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 (OpFloatCmp o1) (OpFloatCmp o2) = case eqCmpOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 (OpDoubleCmp o1) (OpDoubleCmp o2) = case eqCmpOp o1 o2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimOp2 _ _ = Nothing

-- | First argument primitive type of a binary primitive operation.
primOp2Arg1 :: PrimOp2 -> ExtPrimTy
primOp2Arg1 (OpIntArith _) = EPInt
primOp2Arg1 (OpIntCmp _) = EPInt
primOp2Arg1 (OpWordArith _) = EPWord
primOp2Arg1 (OpWordBit _) = EPWord
primOp2Arg1 (OpWordCmp _) = EPWord
primOp2Arg1 (OpIntSArith w _) = intSTy w
primOp2Arg1 (OpIntSCmp w _) = intSTy w
primOp2Arg1 (OpWordSArith w _) = wordSTy w
primOp2Arg1 (OpWordSBit w _) = wordSTy w
primOp2Arg1 (OpWordSCmp w _) = wordSTy w
primOp2Arg1 (OpCharCmp _) = EPChar
primOp2Arg1 OpAddrPlus = EPAddr
primOp2Arg1 OpAddrMinus = EPAddr
primOp2Arg1 (OpAddrCmp _) = EPAddr
primOp2Arg1 (OpFloatCmp _) = EPFloat
primOp2Arg1 (OpDoubleCmp _) = EPDouble

-- | Second argument primitive type of a binary primitive operation.
primOp2Arg2 :: PrimOp2 -> ExtPrimTy
primOp2Arg2 (OpIntArith _) = EPInt
primOp2Arg2 (OpIntCmp _) = EPInt
primOp2Arg2 (OpWordArith _) = EPWord
primOp2Arg2 (OpWordBit _) = EPWord
primOp2Arg2 (OpWordCmp _) = EPWord
primOp2Arg2 (OpIntSArith w _) = intSTy w
primOp2Arg2 (OpIntSCmp w _) = intSTy w
primOp2Arg2 (OpWordSArith w _) = wordSTy w
primOp2Arg2 (OpWordSBit w _) = wordSTy w
primOp2Arg2 (OpWordSCmp w _) = wordSTy w
primOp2Arg2 (OpCharCmp _) = EPChar
primOp2Arg2 OpAddrPlus = EPInt
primOp2Arg2 OpAddrMinus = EPAddr
primOp2Arg2 (OpAddrCmp _) = EPAddr
primOp2Arg2 (OpFloatCmp _) = EPFloat
primOp2Arg2 (OpDoubleCmp _) = EPDouble

-- | Result primitive type of a binary primitive operation.
primOp2Res :: PrimOp2 -> ExtPrimTy
primOp2Res (OpIntArith _) = EPInt
primOp2Res (OpIntCmp _) = EPInt
primOp2Res (OpWordArith _) = EPWord
primOp2Res (OpWordBit _) = EPWord
primOp2Res (OpWordCmp _) = EPInt
primOp2Res (OpIntSArith w _) = intSTy w
primOp2Res (OpIntSCmp _ _) = EPInt
primOp2Res (OpWordSArith w _) = wordSTy w
primOp2Res (OpWordSBit w _) = wordSTy w
primOp2Res (OpWordSCmp _ _) = EPInt
primOp2Res (OpCharCmp _) = EPInt
primOp2Res OpAddrPlus = EPAddr
primOp2Res OpAddrMinus = EPInt
primOp2Res (OpAddrCmp _) = EPInt
primOp2Res (OpFloatCmp _) = EPInt
primOp2Res (OpDoubleCmp _) = EPInt

-- ---------------------------------------------------------------------------
-- LSB-first bit-vector engine
-- ---------------------------------------------------------------------------

-- | Bit reader state for bijective base-two magnitudes with optional complement.
data BitReader = MkBitReader Bool Bool Binary

-- | Exclusive-or of two Boolean bits.
xorB :: Bool -> Bool -> Bool
xorB False b = b
xorB True b = not b

-- | Read @n@ LSB-first bits from a 'BitReader', matching on the magnitude so symbolic operands do not unroll at the type level.
readBits :: Nat -> BitReader -> List Bool
readBits Zero _ = []
readBits (Succ n) (MkBitReader inv carry BZero) = xorB inv carry : readBits n (MkBitReader inv False BZero)
readBits (Succ n) (MkBitReader inv carry (B1 m)) = xorB inv (not carry) : readBits n (MkBitReader inv carry m)
readBits (Succ n) (MkBitReader inv carry (B2 m)) = xorB inv carry : readBits n (MkBitReader inv True m)

-- | Read @n@ LSB-first bits of an unsigned bijective magnitude.
toUnsignedBits :: Nat -> Binary -> List Bool
toUnsignedBits n b = readBits n (MkBitReader False False b)

-- | Read @n@ LSB-first two's-complement bits of a signed literal.
toSignedBits :: Nat -> Signed -> List Bool
toSignedBits n (Nonnegative b) = readBits n (MkBitReader False False b)
toSignedBits n (Negative b) = readBits n (MkBitReader True False b)

-- | Double a canonical bijective magnitude.
twiceMag :: Binary -> Binary
twiceMag BZero = BZero
twiceMag (B1 n) = B2 (twiceMag n)
twiceMag (B2 n) = B2 (B1 n)

-- | Prepend one low bit onto a high bijective magnitude.
prependMagBit :: Bool -> Binary -> Binary
prependMagBit False n = twiceMag n
prependMagBit True n = B1 n

-- | Convert an LSB-first bit vector to a canonical unsigned bijective magnitude.
fromUnsignedBits :: List Bool -> Binary
fromUnsignedBits [] = BZero
fromUnsignedBits (b : bs) = prependMagBit b (fromUnsignedBits bs)

-- | Interpret a single sign bit as a signed one-bit value.
extendSignBit :: Bool -> Signed
extendSignBit False = Nonnegative BZero
extendSignBit True = Negative BZero

-- | Prepend one low bit onto a signed high part.
prependSignedBit :: Bool -> Signed -> Signed
prependSignedBit b (Nonnegative n) = Nonnegative (prependMagBit b n)
prependSignedBit b (Negative n) = Negative (prependMagBit (not b) n)

-- | Helper converting a non-empty LSB-first two's-complement bit vector to 'Signed'.
fromSignedBitsAux :: Bool -> List Bool -> Signed
fromSignedBitsAux b [] = extendSignBit b
fromSignedBitsAux b (b2 : bs) = prependSignedBit b (fromSignedBitsAux b2 bs)

-- | Convert an LSB-first two's-complement bit vector to a canonical 'Signed' literal.
fromSignedBits :: List Bool -> Signed
fromSignedBits [] = Nonnegative BZero
fromSignedBits (b : bs) = fromSignedBitsAux b bs

-- | Zero bit vector of the same length as the input.
zeroBitsLike :: List Bool -> List Bool
zeroBitsLike [] = []
zeroBitsLike (_ : xs) = False : zeroBitsLike xs

-- | Bitwise negation of a bit vector.
notBits :: List Bool -> List Bool
notBits [] = []
notBits (x : xs) = not x : notBits xs

-- | Bitwise conjunction of two bit vectors.
andBits :: List Bool -> List Bool -> List Bool
andBits [] _ = []
andBits (_ : _) [] = []
andBits (x : xs) (y : ys) = (x && y) : andBits xs ys

-- | Bitwise disjunction of two bit vectors.
orBits :: List Bool -> List Bool -> List Bool
orBits [] _ = []
orBits (_ : _) [] = []
orBits (x : xs) (y : ys) = (x || y) : orBits xs ys

-- | Bitwise exclusive-or of two bit vectors.
xorBits :: List Bool -> List Bool -> List Bool
xorBits [] _ = []
xorBits (_ : _) [] = []
xorBits (x : xs) (y : ys) = xorB x y : xorBits xs ys

-- | Low sum bit of a full adder.
fullAddBit :: Bool -> Bool -> Bool -> Bool
fullAddBit a b c = xorB (xorB a b) c

-- | Carry-out bit of a full adder.
fullCarryBit :: Bool -> Bool -> Bool -> Bool
fullCarryBit False False _ = False
fullCarryBit True True _ = True
fullCarryBit _ _ c = c

-- | Ripple-carry modular addition on LSB-first bit vectors with initial carry.
addBitVec :: Bool -> List Bool -> List Bool -> List Bool
addBitVec _ [] _ = []
addBitVec _ (_ : _) [] = []
addBitVec c (a : as) (b : bs) = fullAddBit a b c : addBitVec (fullCarryBit a b c) as bs

-- | Increment an LSB-first bit vector modulo @2^n@.
incBits :: List Bool -> List Bool
incBits [] = []
incBits (False : xs) = True : xs
incBits (True : xs) = False : incBits xs

-- | Two's-complement negation of an LSB-first bit vector modulo @2^n@.
negBitVec :: List Bool -> List Bool
negBitVec xs = incBits (notBits xs)

-- | Modular subtraction @xs - ys@ on LSB-first bit vectors.
subBitVec :: List Bool -> List Bool -> List Bool
subBitVec xs ys = addBitVec True xs (notBits ys)

-- | Drop the highest bit of a non-empty bit vector while preserving lower bits.
dropLastBit :: Bool -> List Bool -> List Bool
dropLastBit _ [] = []
dropLastBit prev (x : xs) = prev : dropLastBit x xs

-- | Logical left shift by one bit, preserving bit-vector length.
shiftLeft1 :: List Bool -> List Bool
shiftLeft1 [] = []
shiftLeft1 (x : xs) = False : dropLastBit x xs

-- | Modular multiplication on LSB-first bit vectors modulo @2^n@.
mulBitVec :: List Bool -> List Bool -> List Bool
mulBitVec [] ys = zeroBitsLike ys
mulBitVec (False : xs) ys = mulBitVec xs (shiftLeft1 ys)
mulBitVec (True : xs) ys = addBitVec False ys (mulBitVec xs (shiftLeft1 ys))

-- | Read the highest (sign) bit of an LSB-first bit vector, defaulting to 'False'.
signBitOf :: List Bool -> Bool
signBitOf [] = False
signBitOf (b : []) = b
signBitOf (_ : bs@(_ : _)) = signBitOf bs

-- | Resize an LSB-first bit vector to exact length @n@, padding high bits with @pad@.
extendPadBits :: Nat -> Bool -> List Bool -> List Bool
extendPadBits Zero _ _ = []
extendPadBits (Succ n) pad [] = pad : extendPadBits n pad []
extendPadBits (Succ n) pad (b : bs) = b : extendPadBits n pad bs

-- | Truncate or zero-extend an LSB-first unsigned bit vector to exact length @n@.
resizeUnsignedBits :: Nat -> List Bool -> List Bool
resizeUnsignedBits n bs = extendPadBits n False bs

-- | Truncate or sign-extend an LSB-first two's-complement bit vector to exact length @n@.
resizeSignedBits :: Nat -> List Bool -> List Bool
resizeSignedBits n bs = extendPadBits n (signBitOf bs) bs

-- | Compare two single bits (@False < True@).
cmpBit :: Bool -> Bool -> Ordering
cmpBit False False = EQ
cmpBit False True = LT
cmpBit True False = GT
cmpBit True True = EQ

-- | Combine a lower-bit comparison with a higher-bit comparison (higher wins).
combineCmp :: Ordering -> Ordering -> Ordering
combineCmp low EQ = low
combineCmp _ LT = LT
combineCmp _ GT = GT

-- | Compare two equal-width LSB-first unsigned bit vectors.
cmpUnsignedBits :: List Bool -> List Bool -> Ordering
cmpUnsignedBits [] _ = EQ
cmpUnsignedBits (_ : _) [] = EQ
cmpUnsignedBits (a : as) (b : bs) = combineCmp (cmpBit a b) (cmpUnsignedBits as bs)

-- | Compare two equal-width LSB-first two's-complement bit vectors.
cmpSignedBits :: List Bool -> List Bool -> Ordering
cmpSignedBits [] _ = EQ
cmpSignedBits (_ : _) [] = EQ
cmpSignedBits (a : []) (b : []) = cmpBit b a
cmpSignedBits (a : as@(_ : _)) (b : bs@(_ : _)) = combineCmp (cmpBit a b) (cmpSignedBits as bs)
cmpSignedBits (_ : _) (_ : _) = EQ

-- | Encode a Boolean comparison result as GHC's @0#@ or @1#@ @Int#@ literal.
boolToIntLit :: Bool -> Signed
boolToIntLit False = Nonnegative BZero
boolToIntLit True = Nonnegative (B1 BZero)

-- | Evaluate a comparison operator on an 'Ordering'.
evalOrdering :: CmpOp -> Ordering -> Signed
evalOrdering CmpEq EQ = boolToIntLit True
evalOrdering CmpEq _ = boolToIntLit False
evalOrdering CmpNe EQ = boolToIntLit False
evalOrdering CmpNe _ = boolToIntLit True
evalOrdering CmpLt LT = boolToIntLit True
evalOrdering CmpLt _ = boolToIntLit False
evalOrdering CmpLe GT = boolToIntLit False
evalOrdering CmpLe _ = boolToIntLit True
evalOrdering CmpGt GT = boolToIntLit True
evalOrdering CmpGt _ = boolToIntLit False
evalOrdering CmpGe LT = boolToIntLit False
evalOrdering CmpGe _ = boolToIntLit True

-- ---------------------------------------------------------------------------
-- IEEE-754 bit-exact Float# and Double# comparisons
-- ---------------------------------------------------------------------------

-- | Result of splitting an LSB-first bit vector into low and high segments.
data BitSplit = BitSplit (List Bool) (List Bool)

-- | Prepend one bit to the lower half of a 'BitSplit'.
consBitSplit :: Bool -> BitSplit -> BitSplit
consBitSplit x (BitSplit lo hi) = BitSplit (x : lo) hi

-- | Split an LSB-first bit vector into its low @n@ bits and remaining high bits.
splitBitsAt :: Nat -> List Bool -> BitSplit
splitBitsAt Zero xs = BitSplit [] xs
splitBitsAt (Succ _) [] = BitSplit [] []
splitBitsAt (Succ n) (x : xs) = consBitSplit x (splitBitsAt n xs)

-- | True when every bit in a list is 'True'.
allTrueBits :: List Bool -> Bool
allTrueBits [] = True
allTrueBits (b : bs) = b && allTrueBits bs

-- | True when every bit in a list is 'False'.
allFalseBits :: List Bool -> Bool
allFalseBits [] = True
allFalseBits (b : bs) = not b && allFalseBits bs

-- | True when at least one bit in a list is 'True'.
anyTrueBits :: List Bool -> Bool
anyTrueBits [] = False
anyTrueBits (b : bs) = b || anyTrueBits bs

-- | Append two bit vectors.
appendBits :: List Bool -> List Bool -> List Bool
appendBits [] ys = ys
appendBits (x : xs) ys = x : appendBits xs ys

-- | Decoded IEEE-754 sign, exponent, and fraction bit fields.
data IeeeFields = IeeeFields Bool (List Bool) (List Bool)

-- | Read the first bit of a list, defaulting to 'False' when empty.
headBitFalse :: List Bool -> Bool
headBitFalse (s : _) = s
headBitFalse [] = False

-- | Build 'IeeeFields' from the exponent and sign split plus fraction bits.
decodeIeeeFinish :: List Bool -> BitSplit -> IeeeFields
decodeIeeeFinish frac (BitSplit ex signBits) = IeeeFields (headBitFalse signBits) ex frac

-- | Split the exponent and sign after splitting off the fraction bits.
decodeIeeeRest :: Nat -> BitSplit -> IeeeFields
decodeIeeeRest expN (BitSplit frac rest) = decodeIeeeFinish frac (splitBitsAt expN rest)

-- | Decode an LSB-first IEEE-754 bit vector with @fracN@ fraction and @expN@ exponent bits.
decodeIeee :: Nat -> Nat -> List Bool -> IeeeFields
decodeIeee fracN expN bits = decodeIeeeRest expN (splitBitsAt fracN bits)

-- | Test whether decoded IEEE-754 fields encode a NaN (exponent all ones, nonzero fraction).
ieeeIsNaN :: IeeeFields -> Bool
ieeeIsNaN (IeeeFields _ ex frac) = allTrueBits ex && anyTrueBits frac

-- | Test whether decoded IEEE-754 fields encode +0.0 or -0.0.
ieeeIsZero :: IeeeFields -> Bool
ieeeIsZero (IeeeFields _ ex frac) = allFalseBits ex && allFalseBits frac

-- | Return the IEEE-754 NaN comparison result.
evalIeeeNaN :: CmpOp -> Signed
evalIeeeNaN CmpNe = boolToIntLit True
evalIeeeNaN _ = boolToIntLit False

-- | Compare two non-NaN, non-both-zero IEEE-754 values by sign and magnitude.
cmpIeeeSigns :: Bool -> Bool -> List Bool -> List Bool -> Ordering
cmpIeeeSigns True False _ _ = LT
cmpIeeeSigns False True _ _ = GT
cmpIeeeSigns False False mag1 mag2 = cmpUnsignedBits mag1 mag2
cmpIeeeSigns True True mag1 mag2 = cmpUnsignedBits mag2 mag1

-- | Compare two non-NaN, non-both-zero decoded IEEE-754 values.
evalIeeeCmpNonZero :: CmpOp -> IeeeFields -> IeeeFields -> Signed
evalIeeeCmpNonZero op (IeeeFields s1 e1 f1) (IeeeFields s2 e2 f2) =
    evalOrdering op (cmpIeeeSigns s1 s2 (appendBits f1 e1) (appendBits f2 e2))

-- | Dispatch on whether both IEEE-754 operands are zero.
evalIeeeCmpZero :: Bool -> CmpOp -> IeeeFields -> IeeeFields -> Signed
evalIeeeCmpZero True op _ _ = evalOrdering op EQ
evalIeeeCmpZero False op a b = evalIeeeCmpNonZero op a b

-- | Dispatch on whether either IEEE-754 operand is NaN.
evalIeeeCmpNaN :: Bool -> CmpOp -> IeeeFields -> IeeeFields -> Signed
evalIeeeCmpNaN True op _ _ = evalIeeeNaN op
evalIeeeCmpNaN False op a b = evalIeeeCmpZero (ieeeIsZero a && ieeeIsZero b) op a b

-- | Bit-exact IEEE-754 comparison on decoded fields, returning @0#@ or @1#@.
evalIeeeCmp :: CmpOp -> IeeeFields -> IeeeFields -> Signed
evalIeeeCmp op a b = evalIeeeCmpNaN (ieeeIsNaN a || ieeeIsNaN b) op a b

-- | IEEE-754 bit-exact comparison of two @Float#@ literals (23-bit fraction, 8-bit exponent).
evalFloatCmp :: CmpOp -> Bits32 -> Bits32 -> Signed
evalFloatCmp op (Bits32 a) (Bits32 b) =
    evalIeeeCmp
        op
        (decodeIeee (plus (bitsCount W16) (bitsBelowSignW W8)) (bitsCount W8) (toUnsignedBits (bitsCount W32) a))
        (decodeIeee (plus (bitsCount W16) (bitsBelowSignW W8)) (bitsCount W8) (toUnsignedBits (bitsCount W32) b))

-- | IEEE-754 bit-exact comparison of two @Double#@ literals (52-bit fraction, 11-bit exponent).
evalDoubleCmp :: CmpOp -> Bits64 -> Bits64 -> Signed
evalDoubleCmp op (Bits64 a) (Bits64 b) =
    evalIeeeCmp
        op
        ( decodeIeee
            (plus (bitsCount W32) (plus (bitsCount W16) (Succ (Succ (Succ (Succ Zero))))))
            (Succ (Succ (Succ (bitsCount W8))))
            (toUnsignedBits (bitsCount W64) a)
        )
        ( decodeIeee
            (plus (bitsCount W32) (plus (bitsCount W16) (Succ (Succ (Succ (Succ Zero))))))
            (Succ (Succ (Succ (bitsCount W8))))
            (toUnsignedBits (bitsCount W64) b)
        )

-- ---------------------------------------------------------------------------
-- Width-indexed arithmetic, bitwise, and address helpers
-- ---------------------------------------------------------------------------

-- | Apply an arithmetic operator to two equal-width LSB-first bit vectors.
evalArithBits :: ArithOp -> List Bool -> List Bool -> List Bool
evalArithBits ArithAdd xs ys = addBitVec False xs ys
evalArithBits ArithSub xs ys = subBitVec xs ys
evalArithBits ArithMul xs ys = mulBitVec xs ys

-- | Apply a bitwise binary operator to two equal-width LSB-first bit vectors.
evalBitBits :: BitOp -> List Bool -> List Bool -> List Bool
evalBitBits BitAnd xs ys = andBits xs ys
evalBitBits BitOr xs ys = orBits xs ys
evalBitBits BitXor xs ys = xorBits xs ys

-- | Wrapping signed addition at fixed width @w@.
addSignedW :: BitWidth -> Signed -> Signed -> Signed
addSignedW w a b = fromSignedBits (addBitVec False (toSignedBits (bitsCount w) a) (toSignedBits (bitsCount w) b))

-- | Wrapping signed subtraction at fixed width @w@.
subSignedW :: BitWidth -> Signed -> Signed -> Signed
subSignedW w a b = fromSignedBits (subBitVec (toSignedBits (bitsCount w) a) (toSignedBits (bitsCount w) b))

-- | Wrapping signed multiplication at fixed width @w@.
mulSignedW :: BitWidth -> Signed -> Signed -> Signed
mulSignedW w a b = fromSignedBits (mulBitVec (toSignedBits (bitsCount w) a) (toSignedBits (bitsCount w) b))

-- | Wrapping signed negation at fixed width @w@.
negSignedW :: BitWidth -> Signed -> Signed
negSignedW w a = fromSignedBits (negBitVec (toSignedBits (bitsCount w) a))

-- | Wrapping unsigned addition at fixed width @w@.
addUnsignedW :: BitWidth -> Binary -> Binary -> Binary
addUnsignedW w a b = fromUnsignedBits (addBitVec False (toUnsignedBits (bitsCount w) a) (toUnsignedBits (bitsCount w) b))

-- | Wrapping unsigned subtraction at fixed width @w@.
subUnsignedW :: BitWidth -> Binary -> Binary -> Binary
subUnsignedW w a b = fromUnsignedBits (subBitVec (toUnsignedBits (bitsCount w) a) (toUnsignedBits (bitsCount w) b))

-- | Wrapping unsigned multiplication at fixed width @w@.
mulUnsignedW :: BitWidth -> Binary -> Binary -> Binary
mulUnsignedW w a b = fromUnsignedBits (mulBitVec (toUnsignedBits (bitsCount w) a) (toUnsignedBits (bitsCount w) b))

-- | Offset a concrete machine address by a signed displacement modulo target width.
plusAddrW :: IntWidth -> Binary -> Signed -> Binary
plusAddrW iw addr off =
    fromUnsignedBits (addBitVec False (toUnsignedBits (bitsCount (intWidthBits iw)) addr) (toSignedBits (bitsCount (intWidthBits iw)) off))

-- | Signed displacement between two concrete machine addresses modulo target width.
minusAddrW :: IntWidth -> Binary -> Binary -> Signed
minusAddrW iw a b =
    fromSignedBits (subBitVec (toUnsignedBits (bitsCount (intWidthBits iw)) a) (toUnsignedBits (bitsCount (intWidthBits iw)) b))

-- | Wrap a signed integer into a fixed-width signed literal of width @w@.
mkIntSLit :: BitWidth -> Signed -> ExtPrimLit
mkIntSLit W8 s = ELInt8 s
mkIntSLit W16 s = ELInt16 s
mkIntSLit W32 s = ELInt32 s
mkIntSLit W64 s = ELInt64 s

-- | Wrap an unsigned magnitude into a fixed-width unsigned literal of width @w@.
mkWordSLit :: BitWidth -> Binary -> ExtPrimLit
mkWordSLit W8 b = ELWord8 b
mkWordSLit W16 b = ELWord16 b
mkWordSLit W32 b = ELWord32 b
mkWordSLit W64 b = ELWord64 b

-- | Compare two bijective magnitudes and encode the result as @0#@ or @1#@.
evalBinCmp :: CmpOp -> Binary -> Binary -> Signed
evalBinCmp op a b = evalOrdering op (cmpBin a b)

-- | Resolve ordering when @a < b@ is false.
cmpBinGtEq :: Bool -> Ordering
cmpBinGtEq True = GT
cmpBinGtEq False = EQ

-- | Resolve ordering from the @a < b@ and @b < a@ tests.
cmpBinLt :: Bool -> Binary -> Binary -> Ordering
cmpBinLt True _ _ = LT
cmpBinLt False a b = cmpBinGtEq (binLT b a)

-- | Compare two bijective magnitudes directly into an 'Ordering'.
cmpBin :: Binary -> Binary -> Ordering
cmpBin a b = cmpBinLt (binLT a b) a b

-- | Evaluate a pure total unary primitive operation at target width @iw@.
evalPrimOp1 :: IntWidth -> PrimOp1 -> ExtPrimLit -> Maybe ExtPrimLit
evalPrimOp1 iw OpIntNeg (ELInt s) = Just (ELInt (negSignedW (intWidthBits iw) s))
evalPrimOp1 iw OpWordNot (ELWord b) = Just (ELWord (fromUnsignedBits (notBits (toUnsignedBits (bitsCount (intWidthBits iw)) b))))
evalPrimOp1 iw OpInt2Word (ELInt s) = Just (ELWord (fromUnsignedBits (toSignedBits (bitsCount (intWidthBits iw)) s)))
evalPrimOp1 iw OpWord2Int (ELWord b) = Just (ELInt (fromSignedBits (toUnsignedBits (bitsCount (intWidthBits iw)) b)))
evalPrimOp1 _ OpOrd (ELChar c) = Just (ELInt (Nonnegative (codePointBits c)))
evalPrimOp1 _ (OpIntSNeg W8) (ELInt8 s) = Just (ELInt8 (negSignedW W8 s))
evalPrimOp1 _ (OpIntSNeg W16) (ELInt16 s) = Just (ELInt16 (negSignedW W16 s))
evalPrimOp1 _ (OpIntSNeg W32) (ELInt32 s) = Just (ELInt32 (negSignedW W32 s))
evalPrimOp1 _ (OpIntSNeg W64) (ELInt64 s) = Just (ELInt64 (negSignedW W64 s))
evalPrimOp1 iw (OpIntToIntS w) (ELInt s) =
    Just (mkIntSLit w (fromSignedBits (resizeSignedBits (bitsCount w) (toSignedBits (bitsCount (intWidthBits iw)) s))))
evalPrimOp1 iw (OpIntSToInt W8) (ELInt8 s) =
    Just (ELInt (fromSignedBits (resizeSignedBits (bitsCount (intWidthBits iw)) (toSignedBits (bitsCount W8) s))))
evalPrimOp1 iw (OpIntSToInt W16) (ELInt16 s) =
    Just (ELInt (fromSignedBits (resizeSignedBits (bitsCount (intWidthBits iw)) (toSignedBits (bitsCount W16) s))))
evalPrimOp1 iw (OpIntSToInt W32) (ELInt32 s) =
    Just (ELInt (fromSignedBits (resizeSignedBits (bitsCount (intWidthBits iw)) (toSignedBits (bitsCount W32) s))))
evalPrimOp1 iw (OpIntSToInt W64) (ELInt64 s) =
    Just (ELInt (fromSignedBits (resizeSignedBits (bitsCount (intWidthBits iw)) (toSignedBits (bitsCount W64) s))))
evalPrimOp1 _ (OpIntSToWordS W8) (ELInt8 s) = Just (ELWord8 (fromUnsignedBits (toSignedBits (bitsCount W8) s)))
evalPrimOp1 _ (OpIntSToWordS W16) (ELInt16 s) = Just (ELWord16 (fromUnsignedBits (toSignedBits (bitsCount W16) s)))
evalPrimOp1 _ (OpIntSToWordS W32) (ELInt32 s) = Just (ELWord32 (fromUnsignedBits (toSignedBits (bitsCount W32) s)))
evalPrimOp1 _ (OpIntSToWordS W64) (ELInt64 s) = Just (ELWord64 (fromUnsignedBits (toSignedBits (bitsCount W64) s)))
evalPrimOp1 _ (OpWordSNot W8) (ELWord8 b) = Just (ELWord8 (fromUnsignedBits (notBits (toUnsignedBits (bitsCount W8) b))))
evalPrimOp1 _ (OpWordSNot W16) (ELWord16 b) = Just (ELWord16 (fromUnsignedBits (notBits (toUnsignedBits (bitsCount W16) b))))
evalPrimOp1 _ (OpWordSNot W32) (ELWord32 b) = Just (ELWord32 (fromUnsignedBits (notBits (toUnsignedBits (bitsCount W32) b))))
evalPrimOp1 _ (OpWordSNot W64) (ELWord64 b) = Just (ELWord64 (fromUnsignedBits (notBits (toUnsignedBits (bitsCount W64) b))))
evalPrimOp1 iw (OpWordToWordS w) (ELWord b) =
    Just (mkWordSLit w (fromUnsignedBits (resizeUnsignedBits (bitsCount w) (toUnsignedBits (bitsCount (intWidthBits iw)) b))))
evalPrimOp1 iw (OpWordSToWord W8) (ELWord8 b) =
    Just (ELWord (fromUnsignedBits (resizeUnsignedBits (bitsCount (intWidthBits iw)) (toUnsignedBits (bitsCount W8) b))))
evalPrimOp1 iw (OpWordSToWord W16) (ELWord16 b) =
    Just (ELWord (fromUnsignedBits (resizeUnsignedBits (bitsCount (intWidthBits iw)) (toUnsignedBits (bitsCount W16) b))))
evalPrimOp1 iw (OpWordSToWord W32) (ELWord32 b) =
    Just (ELWord (fromUnsignedBits (resizeUnsignedBits (bitsCount (intWidthBits iw)) (toUnsignedBits (bitsCount W32) b))))
evalPrimOp1 iw (OpWordSToWord W64) (ELWord64 b) =
    Just (ELWord (fromUnsignedBits (resizeUnsignedBits (bitsCount (intWidthBits iw)) (toUnsignedBits (bitsCount W64) b))))
evalPrimOp1 _ (OpWordSToIntS W8) (ELWord8 b) = Just (ELInt8 (fromSignedBits (toUnsignedBits (bitsCount W8) b)))
evalPrimOp1 _ (OpWordSToIntS W16) (ELWord16 b) = Just (ELInt16 (fromSignedBits (toUnsignedBits (bitsCount W16) b)))
evalPrimOp1 _ (OpWordSToIntS W32) (ELWord32 b) = Just (ELInt32 (fromSignedBits (toUnsignedBits (bitsCount W32) b)))
evalPrimOp1 _ (OpWordSToIntS W64) (ELWord64 b) = Just (ELInt64 (fromSignedBits (toUnsignedBits (bitsCount W64) b)))
evalPrimOp1 _ OpFloatToWord32 (ELFloat (Bits32 b)) = Just (ELWord32 (fromUnsignedBits (toUnsignedBits (bitsCount W32) b)))
evalPrimOp1 _ OpWord32ToFloat (ELWord32 b) = Just (ELFloat (Bits32 (fromUnsignedBits (toUnsignedBits (bitsCount W32) b))))
evalPrimOp1 _ OpDoubleToWord64 (ELDouble (Bits64 b)) = Just (ELWord64 (fromUnsignedBits (toUnsignedBits (bitsCount W64) b)))
evalPrimOp1 _ OpWord64ToDouble (ELWord64 b) = Just (ELDouble (Bits64 (fromUnsignedBits (toUnsignedBits (bitsCount W64) b))))
evalPrimOp1 _ _ _ = Nothing

-- | Evaluate signed arithmetic at fixed width @w@.
evalSignedArith :: BitWidth -> ArithOp -> Signed -> Signed -> Signed
evalSignedArith w op a b = fromSignedBits (evalArithBits op (toSignedBits (bitsCount w) a) (toSignedBits (bitsCount w) b))

-- | Evaluate signed comparison at fixed width @w@.
evalSignedCmp :: BitWidth -> CmpOp -> Signed -> Signed -> Signed
evalSignedCmp w op a b = evalOrdering op (cmpSignedBits (toSignedBits (bitsCount w) a) (toSignedBits (bitsCount w) b))

-- | Evaluate unsigned arithmetic at fixed width @w@.
evalUnsignedArith :: BitWidth -> ArithOp -> Binary -> Binary -> Binary
evalUnsignedArith w op a b = fromUnsignedBits (evalArithBits op (toUnsignedBits (bitsCount w) a) (toUnsignedBits (bitsCount w) b))

-- | Evaluate unsigned bitwise op at fixed width @w@.
evalUnsignedBit :: BitWidth -> BitOp -> Binary -> Binary -> Binary
evalUnsignedBit w op a b = fromUnsignedBits (evalBitBits op (toUnsignedBits (bitsCount w) a) (toUnsignedBits (bitsCount w) b))

-- | Evaluate unsigned comparison at fixed width @w@.
evalUnsignedCmp :: BitWidth -> CmpOp -> Binary -> Binary -> Signed
evalUnsignedCmp w op a b = evalOrdering op (cmpUnsignedBits (toUnsignedBits (bitsCount w) a) (toUnsignedBits (bitsCount w) b))

-- | Evaluate a pure total binary primitive operation at target width @iw@.
evalPrimOp2 :: IntWidth -> PrimOp2 -> ExtPrimLit -> ExtPrimLit -> Maybe ExtPrimLit
evalPrimOp2 iw (OpIntArith op) (ELInt a) (ELInt b) = Just (ELInt (evalSignedArith (intWidthBits iw) op a b))
evalPrimOp2 iw (OpIntCmp op) (ELInt a) (ELInt b) = Just (ELInt (evalSignedCmp (intWidthBits iw) op a b))
evalPrimOp2 iw (OpWordArith op) (ELWord a) (ELWord b) = Just (ELWord (evalUnsignedArith (intWidthBits iw) op a b))
evalPrimOp2 iw (OpWordBit op) (ELWord a) (ELWord b) = Just (ELWord (evalUnsignedBit (intWidthBits iw) op a b))
evalPrimOp2 iw (OpWordCmp op) (ELWord a) (ELWord b) = Just (ELInt (evalUnsignedCmp (intWidthBits iw) op a b))
evalPrimOp2 _ (OpIntSArith W8 op) (ELInt8 a) (ELInt8 b) = Just (ELInt8 (evalSignedArith W8 op a b))
evalPrimOp2 _ (OpIntSArith W16 op) (ELInt16 a) (ELInt16 b) = Just (ELInt16 (evalSignedArith W16 op a b))
evalPrimOp2 _ (OpIntSArith W32 op) (ELInt32 a) (ELInt32 b) = Just (ELInt32 (evalSignedArith W32 op a b))
evalPrimOp2 _ (OpIntSArith W64 op) (ELInt64 a) (ELInt64 b) = Just (ELInt64 (evalSignedArith W64 op a b))
evalPrimOp2 _ (OpIntSCmp W8 op) (ELInt8 a) (ELInt8 b) = Just (ELInt (evalSignedCmp W8 op a b))
evalPrimOp2 _ (OpIntSCmp W16 op) (ELInt16 a) (ELInt16 b) = Just (ELInt (evalSignedCmp W16 op a b))
evalPrimOp2 _ (OpIntSCmp W32 op) (ELInt32 a) (ELInt32 b) = Just (ELInt (evalSignedCmp W32 op a b))
evalPrimOp2 _ (OpIntSCmp W64 op) (ELInt64 a) (ELInt64 b) = Just (ELInt (evalSignedCmp W64 op a b))
evalPrimOp2 _ (OpWordSArith W8 op) (ELWord8 a) (ELWord8 b) = Just (ELWord8 (evalUnsignedArith W8 op a b))
evalPrimOp2 _ (OpWordSArith W16 op) (ELWord16 a) (ELWord16 b) = Just (ELWord16 (evalUnsignedArith W16 op a b))
evalPrimOp2 _ (OpWordSArith W32 op) (ELWord32 a) (ELWord32 b) = Just (ELWord32 (evalUnsignedArith W32 op a b))
evalPrimOp2 _ (OpWordSArith W64 op) (ELWord64 a) (ELWord64 b) = Just (ELWord64 (evalUnsignedArith W64 op a b))
evalPrimOp2 _ (OpWordSBit W8 op) (ELWord8 a) (ELWord8 b) = Just (ELWord8 (evalUnsignedBit W8 op a b))
evalPrimOp2 _ (OpWordSBit W16 op) (ELWord16 a) (ELWord16 b) = Just (ELWord16 (evalUnsignedBit W16 op a b))
evalPrimOp2 _ (OpWordSBit W32 op) (ELWord32 a) (ELWord32 b) = Just (ELWord32 (evalUnsignedBit W32 op a b))
evalPrimOp2 _ (OpWordSBit W64 op) (ELWord64 a) (ELWord64 b) = Just (ELWord64 (evalUnsignedBit W64 op a b))
evalPrimOp2 _ (OpWordSCmp W8 op) (ELWord8 a) (ELWord8 b) = Just (ELInt (evalUnsignedCmp W8 op a b))
evalPrimOp2 _ (OpWordSCmp W16 op) (ELWord16 a) (ELWord16 b) = Just (ELInt (evalUnsignedCmp W16 op a b))
evalPrimOp2 _ (OpWordSCmp W32 op) (ELWord32 a) (ELWord32 b) = Just (ELInt (evalUnsignedCmp W32 op a b))
evalPrimOp2 _ (OpWordSCmp W64 op) (ELWord64 a) (ELWord64 b) = Just (ELInt (evalUnsignedCmp W64 op a b))
evalPrimOp2 _ (OpCharCmp op) (ELChar c1) (ELChar c2) = Just (ELInt (evalBinCmp op (codePointBits c1) (codePointBits c2)))
evalPrimOp2 iw OpAddrPlus (ELAddr a) (ELInt off) = Just (ELAddr (plusAddrW iw a off))
evalPrimOp2 iw OpAddrMinus (ELAddr a) (ELAddr b) = Just (ELInt (minusAddrW iw a b))
evalPrimOp2 iw (OpAddrCmp op) (ELAddr a) (ELAddr b) = Just (ELInt (evalUnsignedCmp (intWidthBits iw) op a b))
evalPrimOp2 _ (OpFloatCmp op) (ELFloat a) (ELFloat b) = Just (ELInt (evalFloatCmp op a b))
evalPrimOp2 _ (OpDoubleCmp op) (ELDouble a) (ELDouble b) = Just (ELInt (evalDoubleCmp op a b))
evalPrimOp2 _ _ _ _ = Nothing

-- ---------------------------------------------------------------------------
-- Type preservation and totality proofs for PrimOp1 and PrimOp2
-- ---------------------------------------------------------------------------

-- | Witness that a unary primop succeeds and yields a literal of its declared result type.
type Op1Eval :: IntWidth -> PrimOp1 -> ExtPrimLit -> Type
data Op1Eval iw op v where
    MkOp1Eval ::
        evalPrimOp1 iw op v :~: Just r ->
        extLitType r :~: primOp1Res op ->
        Op1Eval iw op v

-- | Witness that a binary primop succeeds and yields a literal of its declared result type.
type Op2Eval :: IntWidth -> PrimOp2 -> ExtPrimLit -> ExtPrimLit -> Type
data Op2Eval iw op v1 v2 where
    MkOp2Eval ::
        evalPrimOp2 iw op v1 v2 :~: Just r ->
        extLitType r :~: primOp2Res op ->
        Op2Eval iw op v1 v2

-- | Helper proving 'mkIntSLit' produces the exact type @intSTy w@.
mkIntSLitTy :: foreach (w :: BitWidth) (s :: Signed) -> extLitType (mkIntSLit w s) :~: intSTy w
mkIntSLitTy W8 _ = Refl
mkIntSLitTy W16 _ = Refl
mkIntSLitTy W32 _ = Refl
mkIntSLitTy W64 _ = Refl

-- | Helper proving 'mkWordSLit' produces the exact type @wordSTy w@.
mkWordSLitTy :: foreach (w :: BitWidth) (b :: Binary) -> extLitType (mkWordSLit w b) :~: wordSTy w
mkWordSLitTy W8 _ = Refl
mkWordSLitTy W16 _ = Refl
mkWordSLitTy W32 _ = Refl
mkWordSLitTy W64 _ = Refl

-- | Every well-typed unary primitive operation evaluates to a literal of its declared result type.
evalPrimOp1Ok :: foreach (iw :: IntWidth) (op :: PrimOp1) (v :: ExtPrimLit) -> extLitType v :~: primOp1Arg op -> Op1Eval iw op v
evalPrimOp1Ok _ OpIntNeg v Refl = case v of
    ELInt _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpWordNot v Refl = case v of
    ELWord _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpInt2Word v Refl = case v of
    ELInt _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpWord2Int v Refl = case v of
    ELWord _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpOrd v Refl = case v of
    ELChar _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ (OpIntSNeg w) v Refl = case w of
    W8 -> case v of ELInt8 _ -> MkOp1Eval Refl Refl
    W16 -> case v of ELInt16 _ -> MkOp1Eval Refl Refl
    W32 -> case v of ELInt32 _ -> MkOp1Eval Refl Refl
    W64 -> case v of ELInt64 _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok iw (OpIntToIntS w) v Refl = case v of
    ELInt s -> MkOp1Eval Refl (mkIntSLitTy w (fromSignedBits (resizeSignedBits (bitsCount w) (toSignedBits (bitsCount (intWidthBits iw)) s))))
evalPrimOp1Ok _ (OpIntSToInt w) v Refl = case w of
    W8 -> case v of ELInt8 _ -> MkOp1Eval Refl Refl
    W16 -> case v of ELInt16 _ -> MkOp1Eval Refl Refl
    W32 -> case v of ELInt32 _ -> MkOp1Eval Refl Refl
    W64 -> case v of ELInt64 _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ (OpIntSToWordS w) v Refl = case w of
    W8 -> case v of ELInt8 _ -> MkOp1Eval Refl Refl
    W16 -> case v of ELInt16 _ -> MkOp1Eval Refl Refl
    W32 -> case v of ELInt32 _ -> MkOp1Eval Refl Refl
    W64 -> case v of ELInt64 _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ (OpWordSNot w) v Refl = case w of
    W8 -> case v of ELWord8 _ -> MkOp1Eval Refl Refl
    W16 -> case v of ELWord16 _ -> MkOp1Eval Refl Refl
    W32 -> case v of ELWord32 _ -> MkOp1Eval Refl Refl
    W64 -> case v of ELWord64 _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok iw (OpWordToWordS w) v Refl = case v of
    ELWord b -> MkOp1Eval Refl (mkWordSLitTy w (fromUnsignedBits (resizeUnsignedBits (bitsCount w) (toUnsignedBits (bitsCount (intWidthBits iw)) b))))
evalPrimOp1Ok _ (OpWordSToWord w) v Refl = case w of
    W8 -> case v of ELWord8 _ -> MkOp1Eval Refl Refl
    W16 -> case v of ELWord16 _ -> MkOp1Eval Refl Refl
    W32 -> case v of ELWord32 _ -> MkOp1Eval Refl Refl
    W64 -> case v of ELWord64 _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ (OpWordSToIntS w) v Refl = case w of
    W8 -> case v of ELWord8 _ -> MkOp1Eval Refl Refl
    W16 -> case v of ELWord16 _ -> MkOp1Eval Refl Refl
    W32 -> case v of ELWord32 _ -> MkOp1Eval Refl Refl
    W64 -> case v of ELWord64 _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpFloatToWord32 v Refl = case v of
    ELFloat (Bits32 _) -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpWord32ToFloat v Refl = case v of
    ELWord32 _ -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpDoubleToWord64 v Refl = case v of
    ELDouble (Bits64 _) -> MkOp1Eval Refl Refl
evalPrimOp1Ok _ OpWord64ToDouble v Refl = case v of
    ELWord64 _ -> MkOp1Eval Refl Refl

-- | Every well-typed binary primitive operation evaluates to a literal of its declared result type.
evalPrimOp2Ok ::
    foreach (iw :: IntWidth) (op :: PrimOp2) (v1 :: ExtPrimLit) (v2 :: ExtPrimLit) ->
    extLitType v1 :~: primOp2Arg1 op ->
    extLitType v2 :~: primOp2Arg2 op ->
    Op2Eval iw op v1 v2
evalPrimOp2Ok _ (OpIntArith _) v1 v2 Refl Refl = case v1 of
    ELInt _ -> case v2 of
        ELInt _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpIntCmp _) v1 v2 Refl Refl = case v1 of
    ELInt _ -> case v2 of
        ELInt _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpWordArith _) v1 v2 Refl Refl = case v1 of
    ELWord _ -> case v2 of
        ELWord _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpWordBit _) v1 v2 Refl Refl = case v1 of
    ELWord _ -> case v2 of
        ELWord _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpWordCmp _) v1 v2 Refl Refl = case v1 of
    ELWord _ -> case v2 of
        ELWord _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpIntSArith w _) v1 v2 Refl Refl = case w of
    W8 -> case v1 of ELInt8 _ -> case v2 of ELInt8 _ -> MkOp2Eval Refl Refl
    W16 -> case v1 of ELInt16 _ -> case v2 of ELInt16 _ -> MkOp2Eval Refl Refl
    W32 -> case v1 of ELInt32 _ -> case v2 of ELInt32 _ -> MkOp2Eval Refl Refl
    W64 -> case v1 of ELInt64 _ -> case v2 of ELInt64 _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpIntSCmp w _) v1 v2 Refl Refl = case w of
    W8 -> case v1 of ELInt8 _ -> case v2 of ELInt8 _ -> MkOp2Eval Refl Refl
    W16 -> case v1 of ELInt16 _ -> case v2 of ELInt16 _ -> MkOp2Eval Refl Refl
    W32 -> case v1 of ELInt32 _ -> case v2 of ELInt32 _ -> MkOp2Eval Refl Refl
    W64 -> case v1 of ELInt64 _ -> case v2 of ELInt64 _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpWordSArith w _) v1 v2 Refl Refl = case w of
    W8 -> case v1 of ELWord8 _ -> case v2 of ELWord8 _ -> MkOp2Eval Refl Refl
    W16 -> case v1 of ELWord16 _ -> case v2 of ELWord16 _ -> MkOp2Eval Refl Refl
    W32 -> case v1 of ELWord32 _ -> case v2 of ELWord32 _ -> MkOp2Eval Refl Refl
    W64 -> case v1 of ELWord64 _ -> case v2 of ELWord64 _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpWordSBit w _) v1 v2 Refl Refl = case w of
    W8 -> case v1 of ELWord8 _ -> case v2 of ELWord8 _ -> MkOp2Eval Refl Refl
    W16 -> case v1 of ELWord16 _ -> case v2 of ELWord16 _ -> MkOp2Eval Refl Refl
    W32 -> case v1 of ELWord32 _ -> case v2 of ELWord32 _ -> MkOp2Eval Refl Refl
    W64 -> case v1 of ELWord64 _ -> case v2 of ELWord64 _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpWordSCmp w _) v1 v2 Refl Refl = case w of
    W8 -> case v1 of ELWord8 _ -> case v2 of ELWord8 _ -> MkOp2Eval Refl Refl
    W16 -> case v1 of ELWord16 _ -> case v2 of ELWord16 _ -> MkOp2Eval Refl Refl
    W32 -> case v1 of ELWord32 _ -> case v2 of ELWord32 _ -> MkOp2Eval Refl Refl
    W64 -> case v1 of ELWord64 _ -> case v2 of ELWord64 _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpCharCmp _) v1 v2 Refl Refl = case v1 of
    ELChar _ -> case v2 of
        ELChar _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ OpAddrPlus v1 v2 Refl Refl = case v1 of
    ELAddr _ -> case v2 of
        ELInt _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ OpAddrMinus v1 v2 Refl Refl = case v1 of
    ELAddr _ -> case v2 of
        ELAddr _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpAddrCmp _) v1 v2 Refl Refl = case v1 of
    ELAddr _ -> case v2 of
        ELAddr _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpFloatCmp _) v1 v2 Refl Refl = case v1 of
    ELFloat _ -> case v2 of
        ELFloat _ -> MkOp2Eval Refl Refl
evalPrimOp2Ok _ (OpDoubleCmp _) v1 v2 Refl Refl = case v1 of
    ELDouble _ -> case v2 of
        ELDouble _ -> MkOp2Eval Refl Refl

-- | Argument 'PrimTy' of a unary primop.
primOp1ArgTy :: PrimOp1 -> PrimTy
primOp1ArgTy op = toPrimTy (primOp1Arg op)

-- | Result 'PrimTy' of a unary primop.
primOp1ResTy :: PrimOp1 -> PrimTy
primOp1ResTy op = toPrimTy (primOp1Res op)

-- | First argument 'PrimTy' of a binary primop.
primOp2Arg1Ty :: PrimOp2 -> PrimTy
primOp2Arg1Ty op = toPrimTy (primOp2Arg1 op)

-- | Second argument 'PrimTy' of a binary primop.
primOp2Arg2Ty :: PrimOp2 -> PrimTy
primOp2Arg2Ty op = toPrimTy (primOp2Arg2 op)

-- | Result 'PrimTy' of a binary primop.
primOp2ResTy :: PrimOp2 -> PrimTy
primOp2ResTy op = toPrimTy (primOp2Res op)

-- | Convert a 'Maybe ExtPrimLit' back to 'Maybe PrimLit'.
maybeToPrimLit :: Maybe ExtPrimLit -> Maybe PrimLit
maybeToPrimLit Nothing = Nothing
maybeToPrimLit (Just r) = Just (toPrimLit r)

-- | Evaluate a pure total unary primitive operation directly on kernel 'PrimLit'.
evalPrimOp1Lit :: IntWidth -> PrimOp1 -> PrimLit -> Maybe PrimLit
evalPrimOp1Lit iw op v = maybeToPrimLit (evalPrimOp1 iw op (fromPrimLit v))

-- | Evaluate a pure total binary primitive operation directly on kernel 'PrimLit'.
evalPrimOp2Lit :: IntWidth -> PrimOp2 -> PrimLit -> PrimLit -> Maybe PrimLit
evalPrimOp2Lit iw op v1 v2 = maybeToPrimLit (evalPrimOp2 iw op (fromPrimLit v1) (fromPrimLit v2))

-- | Witness that a unary primop succeeds on a kernel 'PrimLit' with its declared result type.
type Op1LitEval :: IntWidth -> PrimOp1 -> PrimLit -> Type
data Op1LitEval iw op v where
    MkOp1LitEval ::
        evalPrimOp1Lit iw op v :~: Just r ->
        litType r :~: primOp1ResTy op ->
        Op1LitEval iw op v

-- | Witness that a binary primop succeeds on kernel 'PrimLit' operands with its declared result type.
type Op2LitEval :: IntWidth -> PrimOp2 -> PrimLit -> PrimLit -> Type
data Op2LitEval iw op v1 v2 where
    MkOp2LitEval ::
        evalPrimOp2Lit iw op v1 v2 :~: Just r ->
        litType r :~: primOp2ResTy op ->
        Op2LitEval iw op v1 v2

-- | Helper converting a successful 'ExtPrimLit' evaluation into 'Op1LitEval'.
finishOp1Lit ::
    forall iw op v r.
    foreach (m :: Maybe ExtPrimLit) ->
    evalPrimOp1 iw op (fromPrimLit v) :~: m ->
    m :~: Just r ->
    extLitType r :~: primOp1Res op ->
    Op1LitEval iw op v
finishOp1Lit Nothing _ eq _ = case eq of {}
finishOp1Lit (Just r') eq1 eq2 eqRes = case eq1 of
    Refl -> case eq2 of
        Refl -> case eqRes of
            Refl -> case litTypeTo r' of
                Refl -> MkOp1LitEval Refl Refl

-- | Helper converting a successful 'ExtPrimLit' evaluation into 'Op2LitEval'.
finishOp2Lit ::
    forall iw op v1 v2 r.
    foreach (m :: Maybe ExtPrimLit) ->
    evalPrimOp2 iw op (fromPrimLit v1) (fromPrimLit v2) :~: m ->
    m :~: Just r ->
    extLitType r :~: primOp2Res op ->
    Op2LitEval iw op v1 v2
finishOp2Lit Nothing _ eq _ = case eq of {}
finishOp2Lit (Just r') eq1 eq2 eqRes = case eq1 of
    Refl -> case eq2 of
        Refl -> case eqRes of
            Refl -> case litTypeTo r' of
                Refl -> MkOp2LitEval Refl Refl

-- | Every well-typed unary primitive operation evaluates to a kernel literal of its declared result type.
evalPrimOp1LitOk ::
    foreach (iw :: IntWidth) (op :: PrimOp1) (v :: PrimLit) ->
    litType v :~: primOp1ArgTy op ->
    Op1LitEval iw op v
evalPrimOp1LitOk iw op v eqArg =
    case extLitTypeFrom v of
        Refl -> case eqArg of
            Refl -> case fromToPrimTy (primOp1Arg op) of
                Refl -> case evalPrimOp1Ok iw op (fromPrimLit v) Refl of
                    MkOp1Eval eqEval eqRes -> finishOp1Lit (evalPrimOp1 iw op (fromPrimLit v)) Refl eqEval eqRes

-- | Every well-typed binary primitive operation evaluates to a kernel literal of its declared result type.
evalPrimOp2LitOk ::
    foreach (iw :: IntWidth) (op :: PrimOp2) (v1 :: PrimLit) (v2 :: PrimLit) ->
    litType v1 :~: primOp2Arg1Ty op ->
    litType v2 :~: primOp2Arg2Ty op ->
    Op2LitEval iw op v1 v2
evalPrimOp2LitOk iw op v1 v2 eq1 eq2 =
    case (extLitTypeFrom v1, extLitTypeFrom v2) of
        (Refl, Refl) -> case (eq1, eq2) of
            (Refl, Refl) -> case (fromToPrimTy (primOp2Arg1 op), fromToPrimTy (primOp2Arg2 op)) of
                (Refl, Refl) -> case evalPrimOp2Ok iw op (fromPrimLit v1) (fromPrimLit v2) Refl Refl of
                    MkOp2Eval eqEval eqRes -> finishOp2Lit (evalPrimOp2 iw op (fromPrimLit v1) (fromPrimLit v2)) Refl eqEval eqRes

-- ---------------------------------------------------------------------------
-- Algebraic, order, resize, and torsor soundness proofs
-- ---------------------------------------------------------------------------

-- | Length witness for a bit vector.
type HasLen :: Nat -> List Bool -> Type
data HasLen n bs where
    HasLenNil :: HasLen Zero []
    HasLenCons :: HasLen n bs -> HasLen (Succ n) (b : bs)

-- | Reading @n@ bits from any 'BitReader' produces a bit vector of exact length @n@.
readBitsHasLen :: foreach (n :: Nat) (r :: BitReader) -> HasLen n (readBits n r)
readBitsHasLen Zero _ = HasLenNil
readBitsHasLen (Succ n) (MkBitReader inv _ BZero) = HasLenCons (readBitsHasLen n (MkBitReader inv False BZero))
readBitsHasLen (Succ n) (MkBitReader inv carry (B1 m)) = HasLenCons (readBitsHasLen n (MkBitReader inv carry m))
readBitsHasLen (Succ n) (MkBitReader inv _ (B2 m)) = HasLenCons (readBitsHasLen n (MkBitReader inv True m))

-- | Reading unsigned bits at width @w@ produces a bit vector of length @bitsCount w@.
hasLenBitsCount :: foreach (w :: BitWidth) (b :: Binary) -> HasLen (bitsCount w) (toUnsignedBits (bitsCount w) b)
hasLenBitsCount w b = readBitsHasLen (bitsCount w) (MkBitReader False False b)

-- | Double bitwise negation is the identity.
notBitsInvolutive :: foreach (xs :: List Bool) -> notBits (notBits xs) :~: xs
notBitsInvolutive [] = Refl
notBitsInvolutive (False : xs) = case notBitsInvolutive xs of
    Refl -> Refl
notBitsInvolutive (True : xs) = case notBitsInvolutive xs of
    Refl -> Refl

-- | Bitwise conjunction is commutative.
andBitsComm :: foreach (xs :: List Bool) (ys :: List Bool) -> andBits xs ys :~: andBits ys xs
andBitsComm [] [] = Refl
andBitsComm [] (_ : _) = Refl
andBitsComm (_ : _) [] = Refl
andBitsComm (False : xs) (False : ys) = case andBitsComm xs ys of
    Refl -> Refl
andBitsComm (False : xs) (True : ys) = case andBitsComm xs ys of
    Refl -> Refl
andBitsComm (True : xs) (False : ys) = case andBitsComm xs ys of
    Refl -> Refl
andBitsComm (True : xs) (True : ys) = case andBitsComm xs ys of
    Refl -> Refl

-- | Bitwise disjunction is commutative.
orBitsComm :: foreach (xs :: List Bool) (ys :: List Bool) -> orBits xs ys :~: orBits ys xs
orBitsComm [] [] = Refl
orBitsComm [] (_ : _) = Refl
orBitsComm (_ : _) [] = Refl
orBitsComm (False : xs) (False : ys) = case orBitsComm xs ys of
    Refl -> Refl
orBitsComm (False : xs) (True : ys) = case orBitsComm xs ys of
    Refl -> Refl
orBitsComm (True : xs) (False : ys) = case orBitsComm xs ys of
    Refl -> Refl
orBitsComm (True : xs) (True : ys) = case orBitsComm xs ys of
    Refl -> Refl

-- | Bitwise exclusive-or is commutative.
xorBitsComm :: foreach (xs :: List Bool) (ys :: List Bool) -> xorBits xs ys :~: xorBits ys xs
xorBitsComm [] [] = Refl
xorBitsComm [] (_ : _) = Refl
xorBitsComm (_ : _) [] = Refl
xorBitsComm (False : xs) (False : ys) = case xorBitsComm xs ys of
    Refl -> Refl
xorBitsComm (False : xs) (True : ys) = case xorBitsComm xs ys of
    Refl -> Refl
xorBitsComm (True : xs) (False : ys) = case xorBitsComm xs ys of
    Refl -> Refl
xorBitsComm (True : xs) (True : ys) = case xorBitsComm xs ys of
    Refl -> Refl

-- | Bitwise conjunction is associative.
andBitsAssoc :: foreach (xs :: List Bool) (ys :: List Bool) (zs :: List Bool) -> andBits (andBits xs ys) zs :~: andBits xs (andBits ys zs)
andBitsAssoc [] _ _ = Refl
andBitsAssoc (_ : _) [] _ = Refl
andBitsAssoc (_ : _) (_ : _) [] = Refl
andBitsAssoc (False : xs) (_ : ys) (_ : zs) = case andBitsAssoc xs ys zs of
    Refl -> Refl
andBitsAssoc (True : xs) (False : ys) (_ : zs) = case andBitsAssoc xs ys zs of
    Refl -> Refl
andBitsAssoc (True : xs) (True : ys) (_ : zs) = case andBitsAssoc xs ys zs of
    Refl -> Refl

-- | Bitwise disjunction is associative.
orBitsAssoc :: foreach (xs :: List Bool) (ys :: List Bool) (zs :: List Bool) -> orBits (orBits xs ys) zs :~: orBits xs (orBits ys zs)
orBitsAssoc [] _ _ = Refl
orBitsAssoc (_ : _) [] _ = Refl
orBitsAssoc (_ : _) (_ : _) [] = Refl
orBitsAssoc (False : xs) (False : ys) (_ : zs) = case orBitsAssoc xs ys zs of
    Refl -> Refl
orBitsAssoc (False : xs) (True : ys) (_ : zs) = case orBitsAssoc xs ys zs of
    Refl -> Refl
orBitsAssoc (True : xs) (_ : ys) (_ : zs) = case orBitsAssoc xs ys zs of
    Refl -> Refl

-- | Bitwise exclusive-or is associative.
xorBitsAssoc :: foreach (xs :: List Bool) (ys :: List Bool) (zs :: List Bool) -> xorBits (xorBits xs ys) zs :~: xorBits xs (xorBits ys zs)
xorBitsAssoc [] _ _ = Refl
xorBitsAssoc (_ : _) [] _ = Refl
xorBitsAssoc (_ : _) (_ : _) [] = Refl
xorBitsAssoc (False : xs) (False : ys) (False : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl
xorBitsAssoc (False : xs) (False : ys) (True : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl
xorBitsAssoc (False : xs) (True : ys) (False : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl
xorBitsAssoc (False : xs) (True : ys) (True : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl
xorBitsAssoc (True : xs) (False : ys) (False : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl
xorBitsAssoc (True : xs) (False : ys) (True : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl
xorBitsAssoc (True : xs) (True : ys) (False : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl
xorBitsAssoc (True : xs) (True : ys) (True : zs) = case xorBitsAssoc xs ys zs of
    Refl -> Refl

-- | Bitwise conjunction is idempotent.
andBitsIdem :: foreach (xs :: List Bool) -> andBits xs xs :~: xs
andBitsIdem [] = Refl
andBitsIdem (False : xs) = case andBitsIdem xs of
    Refl -> Refl
andBitsIdem (True : xs) = case andBitsIdem xs of
    Refl -> Refl

-- | Bitwise disjunction is idempotent.
orBitsIdem :: foreach (xs :: List Bool) -> orBits xs xs :~: xs
orBitsIdem [] = Refl
orBitsIdem (False : xs) = case orBitsIdem xs of
    Refl -> Refl
orBitsIdem (True : xs) = case orBitsIdem xs of
    Refl -> Refl

-- | Bitwise exclusive-or of a bit vector with itself is zero.
xorBitsSelfZero :: foreach (xs :: List Bool) -> xorBits xs xs :~: zeroBitsLike xs
xorBitsSelfZero [] = Refl
xorBitsSelfZero (False : xs) = case xorBitsSelfZero xs of
    Refl -> Refl
xorBitsSelfZero (True : xs) = case xorBitsSelfZero xs of
    Refl -> Refl

-- | Zero is a right identity for bitwise exclusive-or.
xorBitsZeroR :: foreach (xs :: List Bool) -> xorBits xs (zeroBitsLike xs) :~: xs
xorBitsZeroR [] = Refl
xorBitsZeroR (False : xs) = case xorBitsZeroR xs of
    Refl -> Refl
xorBitsZeroR (True : xs) = case xorBitsZeroR xs of
    Refl -> Refl

-- | De Morgan law for bitwise conjunction.
deMorganAnd :: foreach (xs :: List Bool) (ys :: List Bool) -> notBits (andBits xs ys) :~: orBits (notBits xs) (notBits ys)
deMorganAnd [] [] = Refl
deMorganAnd [] (_ : _) = Refl
deMorganAnd (_ : _) [] = Refl
deMorganAnd (False : xs) (False : ys) = case deMorganAnd xs ys of
    Refl -> Refl
deMorganAnd (False : xs) (True : ys) = case deMorganAnd xs ys of
    Refl -> Refl
deMorganAnd (True : xs) (False : ys) = case deMorganAnd xs ys of
    Refl -> Refl
deMorganAnd (True : xs) (True : ys) = case deMorganAnd xs ys of
    Refl -> Refl

-- | De Morgan law for bitwise disjunction.
deMorganOr :: foreach (xs :: List Bool) (ys :: List Bool) -> notBits (orBits xs ys) :~: andBits (notBits xs) (notBits ys)
deMorganOr [] [] = Refl
deMorganOr [] (_ : _) = Refl
deMorganOr (_ : _) [] = Refl
deMorganOr (False : xs) (False : ys) = case deMorganOr xs ys of
    Refl -> Refl
deMorganOr (False : xs) (True : ys) = case deMorganOr xs ys of
    Refl -> Refl
deMorganOr (True : xs) (False : ys) = case deMorganOr xs ys of
    Refl -> Refl
deMorganOr (True : xs) (True : ys) = case deMorganOr xs ys of
    Refl -> Refl

-- | Single-bit full-adder sum is commutative in its operands.
fullAddBitComm :: foreach (a :: Bool) (b :: Bool) (c :: Bool) -> fullAddBit a b c :~: fullAddBit b a c
fullAddBitComm False False _ = Refl
fullAddBitComm False True False = Refl
fullAddBitComm False True True = Refl
fullAddBitComm True False False = Refl
fullAddBitComm True False True = Refl
fullAddBitComm True True _ = Refl

-- | Single-bit full-adder carry is commutative in its operands.
fullCarryBitComm :: foreach (a :: Bool) (b :: Bool) (c :: Bool) -> fullCarryBit a b c :~: fullCarryBit b a c
fullCarryBitComm False False _ = Refl
fullCarryBitComm False True _ = Refl
fullCarryBitComm True False _ = Refl
fullCarryBitComm True True _ = Refl

-- | Modular ripple-carry addition is commutative.
addBitVecComm :: foreach (c :: Bool) (xs :: List Bool) (ys :: List Bool) -> addBitVec c xs ys :~: addBitVec c ys xs
addBitVecComm _ [] [] = Refl
addBitVecComm _ [] (_ : _) = Refl
addBitVecComm _ (_ : _) [] = Refl
addBitVecComm c (x : xs) (y : ys) = case fullAddBitComm x y c of
    Refl -> case fullCarryBitComm x y c of
        Refl -> case addBitVecComm (fullCarryBit x y c) xs ys of
            Refl -> Refl

-- | Zero is a right identity for modular addition without incoming carry.
addBitVecZeroR :: foreach (xs :: List Bool) -> addBitVec False xs (zeroBitsLike xs) :~: xs
addBitVecZeroR [] = Refl
addBitVecZeroR (False : xs) = case addBitVecZeroR xs of
    Refl -> Refl
addBitVecZeroR (True : xs) = case addBitVecZeroR xs of
    Refl -> Refl

-- | Addition with carry-in 'True' and zero right operand equals 'incBits'.
addBitVecIncR :: foreach (xs :: List Bool) -> addBitVec True xs (zeroBitsLike xs) :~: incBits xs
addBitVecIncR [] = Refl
addBitVecIncR (False : xs) = case addBitVecZeroR xs of
    Refl -> Refl
addBitVecIncR (True : xs) = case addBitVecIncR xs of
    Refl -> Refl

-- | Two pairs of Boolean carries have equal arithmetic sum (0, 1, or 2).
type CarryEq :: Bool -> Bool -> Bool -> Bool -> Type
data CarryEq c1 c2 d1 d2 where
    CE0 :: CarryEq False False False False
    CE1A :: CarryEq False True False True
    CE1B :: CarryEq False True True False
    CE1C :: CarryEq True False False True
    CE1D :: CarryEq True False True False
    CE2 :: CarryEq True True True True

-- | Single-bit associativity witness for equal-sum incoming carries.
type StepCarryEq :: Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Type
data StepCarryEq c1 c2 d1 d2 x y z where
    MkStepCarryEq ::
        fullAddBit (fullAddBit x y c2) z c1 :~: fullAddBit x (fullAddBit y z d2) d1 ->
        CarryEq
            (fullCarryBit (fullAddBit x y c2) z c1)
            (fullCarryBit x y c2)
            (fullCarryBit x (fullAddBit y z d2) d1)
            (fullCarryBit y z d2) ->
        StepCarryEq c1 c2 d1 d2 x y z

-- | Helper computing the outgoing carry equivalence for one bit position.
stepCarryEqAux ::
    foreach (c1 :: Bool) (c2 :: Bool) (d1 :: Bool) (d2 :: Bool) (x :: Bool) (y :: Bool) (z :: Bool) ->
    CarryEq c1 c2 d1 d2 ->
    StepCarryEq c1 c2 d1 d2 x y z
stepCarryEqAux _ _ _ _ False False False CE0 = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ False False True CE0 = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ False True False CE0 = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ False True True CE0 = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ True False False CE0 = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ True False True CE0 = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ True True False CE0 = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ True True True CE0 = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ False False False CE1A = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ False False True CE1A = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ False True False CE1A = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ False True True CE1A = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ True False False CE1A = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ True False True CE1A = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ True True False CE1A = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ True True True CE1A = MkStepCarryEq Refl CE2
stepCarryEqAux _ _ _ _ False False False CE1B = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ False False True CE1B = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ False True False CE1B = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ False True True CE1B = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ True False False CE1B = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ True False True CE1B = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ True True False CE1B = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ True True True CE1B = MkStepCarryEq Refl CE2
stepCarryEqAux _ _ _ _ False False False CE1C = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ False False True CE1C = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ False True False CE1C = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ False True True CE1C = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ True False False CE1C = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ True False True CE1C = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ True True False CE1C = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ True True True CE1C = MkStepCarryEq Refl CE2
stepCarryEqAux _ _ _ _ False False False CE1D = MkStepCarryEq Refl CE0
stepCarryEqAux _ _ _ _ False False True CE1D = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ False True False CE1D = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ False True True CE1D = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ True False False CE1D = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ True False True CE1D = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ True True False CE1D = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ True True True CE1D = MkStepCarryEq Refl CE2
stepCarryEqAux _ _ _ _ False False False CE2 = MkStepCarryEq Refl CE1D
stepCarryEqAux _ _ _ _ False False True CE2 = MkStepCarryEq Refl CE1C
stepCarryEqAux _ _ _ _ False True False CE2 = MkStepCarryEq Refl CE1A
stepCarryEqAux _ _ _ _ False True True CE2 = MkStepCarryEq Refl CE2
stepCarryEqAux _ _ _ _ True False False CE2 = MkStepCarryEq Refl CE1B
stepCarryEqAux _ _ _ _ True False True CE2 = MkStepCarryEq Refl CE2
stepCarryEqAux _ _ _ _ True True False CE2 = MkStepCarryEq Refl CE2
stepCarryEqAux _ _ _ _ True True True CE2 = MkStepCarryEq Refl CE2

-- | Generalized associativity of ripple-carry addition for equal-sum carry pairs.
addBitVecAssocGen ::
    foreach (c1 :: Bool) (c2 :: Bool) (d1 :: Bool) (d2 :: Bool) (xs :: List Bool) (ys :: List Bool) (zs :: List Bool) ->
    CarryEq c1 c2 d1 d2 ->
    addBitVec c1 (addBitVec c2 xs ys) zs :~: addBitVec d1 xs (addBitVec d2 ys zs)
addBitVecAssocGen _ _ _ _ [] _ _ _ = Refl
addBitVecAssocGen _ _ _ _ (_ : _) [] _ _ = Refl
addBitVecAssocGen _ _ _ _ (_ : _) (_ : _) [] _ = Refl
addBitVecAssocGen c1 c2 d1 d2 (x : xs) (y : ys) (z : zs) ce = case stepCarryEqAux c1 c2 d1 d2 x y z ce of
    MkStepCarryEq bitEq nextCe -> case bitEq of
        Refl ->
            case addBitVecAssocGen
                (fullCarryBit (fullAddBit x y c2) z c1)
                (fullCarryBit x y c2)
                (fullCarryBit x (fullAddBit y z d2) d1)
                (fullCarryBit y z d2)
                xs
                ys
                zs
                nextCe of
                Refl -> Refl

-- | Modular addition is associative.
addBitVecAssoc ::
    foreach (xs :: List Bool) (ys :: List Bool) (zs :: List Bool) ->
    addBitVec False (addBitVec False xs ys) zs :~: addBitVec False xs (addBitVec False ys zs)
addBitVecAssoc xs ys zs = addBitVecAssocGen False False False False xs ys zs CE0

-- | Adding a bit vector and its bitwise complement with carry-in 'True' produces zero.
addBitVecCompTrue :: foreach (xs :: List Bool) -> addBitVec True xs (notBits xs) :~: zeroBitsLike xs
addBitVecCompTrue [] = Refl
addBitVecCompTrue (False : xs) = case addBitVecCompTrue xs of
    Refl -> Refl
addBitVecCompTrue (True : xs) = case addBitVecCompTrue xs of
    Refl -> Refl

-- | Modular subtraction of a bit vector from itself is zero.
subBitVecSelf :: foreach (xs :: List Bool) -> subBitVec xs xs :~: zeroBitsLike xs
subBitVecSelf = addBitVecCompTrue

-- | Adding a bit vector and its two's-complement negation produces zero.
addBitVecNegSelf :: foreach (xs :: List Bool) -> addBitVec False xs (negBitVec xs) :~: zeroBitsLike xs
addBitVecNegSelf [] = Refl
addBitVecNegSelf (False : xs) = case addBitVecNegSelf xs of
    Refl -> Refl
addBitVecNegSelf (True : xs) = case addBitVecCompTrue xs of
    Refl -> Refl

-- | Two's-complement negation is an involution.
negBitVecInvolutive :: foreach (xs :: List Bool) -> negBitVec (negBitVec xs) :~: xs
negBitVecInvolutive [] = Refl
negBitVecInvolutive (False : xs) = case negBitVecInvolutive xs of
    Refl -> Refl
negBitVecInvolutive (True : xs) = case notBitsInvolutive xs of
    Refl -> Refl

-- | Subtraction agrees with adding the two's-complement negation.
subAsAddNeg :: foreach (n :: Nat) (xs :: List Bool) (ys :: List Bool) -> HasLen n xs -> HasLen n ys -> subBitVec xs ys :~: addBitVec False xs (negBitVec ys)
subAsAddNeg n xs ys hx hy =
    case zeroBitsSameLen n (addBitVec True xs (notBits ys)) ys (addBitVecHasLen n True xs (notBits ys) hx (notBitsHasLen n ys hy)) hy of
        Refl -> case addBitVecZeroR (addBitVec True xs (notBits ys)) of
            Refl -> case addBitVecAssocGen False True False True xs (notBits ys) (zeroBitsLike ys) CE1A of
                Refl -> case zeroBitsSameLen n ys (notBits ys) hy (notBitsHasLen n ys hy) of
                    Refl -> case addBitVecIncR (notBits ys) of
                        Refl -> Refl

-- | Bitwise negation preserves bit-vector length.
notBitsHasLen :: foreach (n :: Nat) (xs :: List Bool) -> HasLen n xs -> HasLen n (notBits xs)
notBitsHasLen Zero [] HasLenNil = HasLenNil
notBitsHasLen (Succ n) (_ : xs) (HasLenCons h) = HasLenCons (notBitsHasLen n xs h)

-- | Ripple-carry addition preserves the common bit-vector length.
addBitVecHasLen :: foreach (n :: Nat) (c :: Bool) (xs :: List Bool) (ys :: List Bool) -> HasLen n xs -> HasLen n ys -> HasLen n (addBitVec c xs ys)
addBitVecHasLen Zero _ [] [] HasLenNil HasLenNil = HasLenNil
addBitVecHasLen (Succ n) c (x : xs) (y : ys) (HasLenCons hx) (HasLenCons hy) =
    HasLenCons (addBitVecHasLen n (fullCarryBit x y c) xs ys hx hy)

-- | Two bit vectors of the same length produce identical zero bit vectors.
zeroBitsSameLen :: foreach (n :: Nat) (xs :: List Bool) (ys :: List Bool) -> HasLen n xs -> HasLen n ys -> zeroBitsLike xs :~: zeroBitsLike ys
zeroBitsSameLen Zero [] [] HasLenNil HasLenNil = Refl
zeroBitsSameLen (Succ n) (_ : xs) (_ : ys) (HasLenCons hx) (HasLenCons hy) = case zeroBitsSameLen n xs ys hx hy of
    Refl -> Refl

-- | @(x + y) - y = x@ for equal-length bit vectors.
addSubCancelR ::
    foreach (n :: Nat) (xs :: List Bool) (ys :: List Bool) ->
    HasLen n xs ->
    HasLen n ys ->
    subBitVec (addBitVec False xs ys) ys :~: xs
addSubCancelR n xs ys hx hy =
    let hxy = addBitVecHasLen n False xs ys hx hy
     in case subAsAddNeg n (addBitVec False xs ys) ys hxy hy of
            Refl -> case addBitVecAssoc xs ys (negBitVec ys) of
                Refl -> case addBitVecNegSelf ys of
                    Refl -> case zeroBitsSameLen n ys xs hy hx of
                        Refl -> addBitVecZeroR xs

-- | @(x - y) + y = x@ for equal-length bit vectors.
subAddCancelR ::
    foreach (n :: Nat) (xs :: List Bool) (ys :: List Bool) ->
    HasLen n xs ->
    HasLen n ys ->
    addBitVec False (subBitVec xs ys) ys :~: xs
subAddCancelR n xs ys hx hy =
    case subAsAddNeg n xs ys hx hy of
        Refl -> case addBitVecAssoc xs (negBitVec ys) ys of
            Refl -> case addBitVecComm False (negBitVec ys) ys of
                Refl -> case addBitVecNegSelf ys of
                    Refl -> case zeroBitsSameLen n ys xs hy hx of
                        Refl -> addBitVecZeroR xs

-- | Reverse an 'Ordering'.
flipOrdering :: Ordering -> Ordering
flipOrdering LT = GT
flipOrdering EQ = EQ
flipOrdering GT = LT

-- | Reversing 'combineCmp' distributes over both components.
flipCombineCmp :: foreach (a :: Ordering) (b :: Ordering) -> combineCmp (flipOrdering a) (flipOrdering b) :~: flipOrdering (combineCmp a b)
flipCombineCmp LT EQ = Refl
flipCombineCmp EQ EQ = Refl
flipCombineCmp GT EQ = Refl
flipCombineCmp _ LT = Refl
flipCombineCmp _ GT = Refl

-- | Single-bit comparison is antisymmetric.
cmpBitAntiSym :: foreach (a :: Bool) (b :: Bool) -> cmpBit b a :~: flipOrdering (cmpBit a b)
cmpBitAntiSym False False = Refl
cmpBitAntiSym False True = Refl
cmpBitAntiSym True False = Refl
cmpBitAntiSym True True = Refl

-- | Unsigned bit-vector comparison is reflexive.
cmpUnsignedRefl :: foreach (xs :: List Bool) -> cmpUnsignedBits xs xs :~: EQ
cmpUnsignedRefl [] = Refl
cmpUnsignedRefl (False : xs) = case cmpUnsignedRefl xs of
    Refl -> Refl
cmpUnsignedRefl (True : xs) = case cmpUnsignedRefl xs of
    Refl -> Refl

-- | Unsigned bit-vector comparison is antisymmetric.
cmpUnsignedAntiSym :: foreach (xs :: List Bool) (ys :: List Bool) -> cmpUnsignedBits ys xs :~: flipOrdering (cmpUnsignedBits xs ys)
cmpUnsignedAntiSym [] [] = Refl
cmpUnsignedAntiSym [] (_ : _) = Refl
cmpUnsignedAntiSym (_ : _) [] = Refl
cmpUnsignedAntiSym (x : xs) (y : ys) =
    case cmpBitAntiSym x y of
        Refl -> case cmpUnsignedAntiSym xs ys of
            Refl -> flipCombineCmp (cmpBit x y) (cmpUnsignedBits xs ys)

-- | Signed two's-complement bit-vector comparison is reflexive.
cmpSignedRefl :: foreach (xs :: List Bool) -> cmpSignedBits xs xs :~: EQ
cmpSignedRefl [] = Refl
cmpSignedRefl (False : []) = Refl
cmpSignedRefl (True : []) = Refl
cmpSignedRefl (False : b : xs) = case cmpSignedRefl (b : xs) of
    Refl -> Refl
cmpSignedRefl (True : b : xs) = case cmpSignedRefl (b : xs) of
    Refl -> Refl

-- | Signed two's-complement bit-vector comparison is antisymmetric.
cmpSignedAntiSym :: foreach (xs :: List Bool) (ys :: List Bool) -> cmpSignedBits ys xs :~: flipOrdering (cmpSignedBits xs ys)
cmpSignedAntiSym [] [] = Refl
cmpSignedAntiSym [] (_ : _) = Refl
cmpSignedAntiSym (_ : _) [] = Refl
cmpSignedAntiSym (x : []) (y : []) = cmpBitAntiSym y x
cmpSignedAntiSym (_ : []) (_ : _ : _) = Refl
cmpSignedAntiSym (_ : _ : _) (_ : []) = Refl
cmpSignedAntiSym (x : x2 : xs) (y : y2 : ys) =
    case cmpBitAntiSym x y of
        Refl -> case cmpSignedAntiSym (x2 : xs) (y2 : ys) of
            Refl -> flipCombineCmp (cmpBit x y) (cmpSignedBits (x2 : xs) (y2 : ys))

-- | Extending a @k@-bit vector to @m >= k@ bits and narrowing back to @k@ bits is the identity.
extendNarrowRoundtrip ::
    foreach (k :: Nat) (m :: Nat) (pad1 :: Bool) (pad2 :: Bool) (bs :: List Bool) ->
    LE k m ->
    HasLen k bs ->
    extendPadBits k pad2 (extendPadBits m pad1 bs) :~: bs
extendNarrowRoundtrip Zero _ _ _ [] _ HasLenNil = Refl
extendNarrowRoundtrip (Succ k) (Succ m) pad1 pad2 (_ : bs) (LESucc le) (HasLenCons h) =
    case extendNarrowRoundtrip k m pad1 pad2 bs le h of
        Refl -> Refl

-- ---------------------------------------------------------------------------
-- Concrete Addr# torsor laws (on target-width bit vectors)
-- ---------------------------------------------------------------------------

-- | Reading signed bits of length @n@ produces a bit vector of exact length @n@.
toSignedBitsHasLen :: foreach (n :: Nat) (s :: Signed) -> HasLen n (toSignedBits n s)
toSignedBitsHasLen n (Nonnegative b) = readBitsHasLen n (MkBitReader False False b)
toSignedBitsHasLen n (Negative b) = readBitsHasLen n (MkBitReader True False b)

-- | Converting @fromUnsignedBits@ back to @n@ bits is the identity on @n@-bit vectors.
toFromUnsignedBits :: foreach (n :: Nat) (bs :: List Bool) -> HasLen n bs -> toUnsignedBits n (fromUnsignedBits bs) :~: bs
toFromUnsignedBits Zero [] HasLenNil = Refl
toFromUnsignedBits (Succ n) (b : bs) (HasLenCons h) =
    case readPrependMag n b (fromUnsignedBits bs) of
        Refl -> case toFromUnsignedBits n bs h of
            Refl -> Refl

-- | Helper showing 'readBits' inverts 'prependMagBit' at bit 0.
readPrependMag ::
    foreach (n :: Nat) (b :: Bool) (m :: Binary) ->
    readBits (Succ n) (MkBitReader False False (prependMagBit b m)) :~: b : readBits n (MkBitReader False False m)
readPrependMag _ True _ = Refl
readPrependMag _ False BZero = Refl
readPrependMag n False (B1 m) = case readCarryTwiceMag n m of
    Refl -> Refl
readPrependMag Zero False (B2 _) = Refl
readPrependMag (Succ _) False (B2 _) = Refl

-- | Reading @twiceMag m@ with incoming carry 'True' equals reading @B1 m@ without carry.
readCarryTwiceMag ::
    foreach (n :: Nat) (m :: Binary) ->
    readBits n (MkBitReader False True (twiceMag m)) :~: readBits n (MkBitReader False False (B1 m))
readCarryTwiceMag Zero _ = Refl
readCarryTwiceMag (Succ _) BZero = Refl
readCarryTwiceMag (Succ n) (B1 m) = case readCarryTwiceMag n m of
    Refl -> Refl
readCarryTwiceMag (Succ Zero) (B2 _) = Refl
readCarryTwiceMag (Succ (Succ _)) (B2 _) = Refl

-- | Helper: reading @Zero@ offset gives @zeroBitsLike@.
toSignedBitsZero :: foreach (n :: Nat) (xs :: List Bool) -> HasLen n xs -> toSignedBits n (Nonnegative BZero) :~: zeroBitsLike xs
toSignedBitsZero Zero [] HasLenNil = Refl
toSignedBitsZero (Succ n) (_ : xs) (HasLenCons h) = case toSignedBitsZero n xs h of
    Refl -> Refl

-- | Converting @fromSignedBits@ back to @n@ bits is the identity on non-empty @n@-bit vectors.
toFromSignedBits :: foreach (n :: Nat) (b :: Bool) (bs :: List Bool) -> HasLen n bs -> toSignedBits (Succ n) (fromSignedBitsAux b bs) :~: b : bs
toFromSignedBits Zero False [] HasLenNil = Refl
toFromSignedBits Zero True [] HasLenNil = Refl
toFromSignedBits (Succ n) b (b2 : bs) (HasLenCons h) =
    case readPrependSigned (Succ n) b (fromSignedBitsAux b2 bs) of
        Refl -> case toFromSignedBits n b2 bs h of
            Refl -> Refl

-- | Helper showing 'readBits' inverts 'prependSignedBit' at bit 0.
readPrependSigned ::
    foreach (n :: Nat) (b :: Bool) (s :: Signed) ->
    toSignedBits (Succ n) (prependSignedBit b s) :~: b : toSignedBits n s
readPrependSigned n b (Nonnegative m) = readPrependMag n b m
readPrependSigned _ False (Negative _) = Refl
readPrependSigned _ True (Negative BZero) = Refl
readPrependSigned n True (Negative (B1 m)) = case readCarryTwiceMagInv n m of
    Refl -> Refl
readPrependSigned Zero True (Negative (B2 _)) = Refl
readPrependSigned (Succ _) True (Negative (B2 _)) = Refl

-- | Reading inverted @twiceMag m@ with incoming carry 'True' equals reading inverted @B1 m@.
readCarryTwiceMagInv ::
    foreach (n :: Nat) (m :: Binary) ->
    readBits n (MkBitReader True True (twiceMag m)) :~: readBits n (MkBitReader True False (B1 m))
readCarryTwiceMagInv Zero _ = Refl
readCarryTwiceMagInv (Succ _) BZero = Refl
readCarryTwiceMagInv (Succ n) (B1 m) = case readCarryTwiceMagInv n m of
    Refl -> Refl
readCarryTwiceMagInv (Succ Zero) (B2 _) = Refl
readCarryTwiceMagInv (Succ (Succ _)) (B2 _) = Refl

-- | Roundtrip @toSignedBits (bitsCount w) (fromSignedBits bs) = bs@ for fixed-width vectors.
toFromSignedBitsW :: foreach (w :: BitWidth) (bs :: List Bool) -> HasLen (bitsCount w) bs -> toSignedBits (bitsCount w) (fromSignedBits bs) :~: bs
toFromSignedBitsW w (b : bs) (HasLenCons h) = toFromSignedBits (bitsBelowSignW w) b bs h

-- | Helper: @plusAddrW iw a 0@ truncates @a@ to target width.
addrPlusZero :: foreach (iw :: IntWidth) (a :: Binary) -> plusAddrW iw a (Nonnegative BZero) :~: fromUnsignedBits (toUnsignedBits (bitsCount (intWidthBits iw)) a)
addrPlusZero iw a =
    case toSignedBitsZero
        (bitsCount (intWidthBits iw))
        (toUnsignedBits (bitsCount (intWidthBits iw)) a)
        (readBitsHasLen (bitsCount (intWidthBits iw)) (MkBitReader False False a)) of
        Refl -> case addBitVecZeroR (toUnsignedBits (bitsCount (intWidthBits iw)) a) of
            Refl -> Refl

-- | Transitivity of propositional equality.
eqTrans :: a :~: b -> b :~: c -> a :~: c
eqTrans Refl Refl = Refl

-- | Symmetry of propositional equality.
eqSym :: a :~: b -> b :~: a
eqSym Refl = Refl

-- | Helper rewriting the left argument of @addBitVec False _ vy@.
congAddL :: foreach (xs1 :: List Bool) (xs2 :: List Bool) (vy :: List Bool) -> xs1 :~: xs2 -> addBitVec False xs1 vy :~: addBitVec False xs2 vy
congAddL _ _ _ Refl = Refl

-- | Helper rewriting the right argument of @addBitVec False va _@.
congAddR :: foreach (va :: List Bool) (ys1 :: List Bool) (ys2 :: List Bool) -> ys1 :~: ys2 -> addBitVec False va ys1 :~: addBitVec False va ys2
congAddR _ _ _ Refl = Refl

-- | Helper for 'addrPlusAssoc' parameterized over arbitrary bit-vector operands.
addrPlusAssocBits ::
    foreach (w :: BitWidth) (va :: List Bool) (vx :: List Bool) (vy :: List Bool) ->
    HasLen (bitsCount w) va ->
    HasLen (bitsCount w) vx ->
    HasLen (bitsCount w) vy ->
    fromUnsignedBits (addBitVec False (toUnsignedBits (bitsCount w) (fromUnsignedBits (addBitVec False va vx))) vy)
        :~: fromUnsignedBits (addBitVec False va (toSignedBits (bitsCount w) (fromSignedBits (addBitVec False vx vy))))
addrPlusAssocBits w va vx vy ha hx hy =
    case eqTrans
        ( congAddL
            (toUnsignedBits (bitsCount w) (fromUnsignedBits (addBitVec False va vx)))
            (addBitVec False va vx)
            vy
            (toFromUnsignedBits (bitsCount w) (addBitVec False va vx) (addBitVecHasLen (bitsCount w) False va vx ha hx))
        )
        ( eqTrans
            (addBitVecAssoc va vx vy)
            ( congAddR
                va
                (addBitVec False vx vy)
                (toSignedBits (bitsCount w) (fromSignedBits (addBitVec False vx vy)))
                (eqSym (toFromSignedBitsW w (addBitVec False vx vy) (addBitVecHasLen (bitsCount w) False vx vy hx hy)))
            )
        ) of
        Refl -> Refl

-- | Adding two signed offsets to an address is associative with modular integer addition.
addrPlusAssoc ::
    foreach (iw :: IntWidth) (a :: Binary) (x :: Signed) (y :: Signed) ->
    plusAddrW iw (plusAddrW iw a x) y :~: plusAddrW iw a (addSignedW (intWidthBits iw) x y)
addrPlusAssoc iw a x y =
    addrPlusAssocBits
        (intWidthBits iw)
        (toUnsignedBits (bitsCount (intWidthBits iw)) a)
        (toSignedBits (bitsCount (intWidthBits iw)) x)
        (toSignedBits (bitsCount (intWidthBits iw)) y)
        (readBitsHasLen (bitsCount (intWidthBits iw)) (MkBitReader False False a))
        (toSignedBitsHasLen (bitsCount (intWidthBits iw)) x)
        (toSignedBitsHasLen (bitsCount (intWidthBits iw)) y)

-- | Helper for 'addrMinusPlusCancel' parameterized over arbitrary bit-vector operands.
addrMinusPlusCancelBits ::
    foreach (n :: Nat) (va :: List Bool) (vx :: List Bool) ->
    HasLen n va ->
    HasLen n vx ->
    fromSignedBits (subBitVec (toUnsignedBits n (fromUnsignedBits (addBitVec False va vx))) va) :~: fromSignedBits vx
addrMinusPlusCancelBits n va vx ha hx =
    case toFromUnsignedBits n (addBitVec False va vx) (addBitVecHasLen n False va vx ha hx) of
        Refl -> case addBitVecComm False va vx of
            Refl -> case addSubCancelR n vx va hx ha of
                Refl -> Refl

-- | @(a + x) - a = trunc_w x@ for every machine address and signed offset.
addrMinusPlusCancel ::
    foreach (iw :: IntWidth) (a :: Binary) (x :: Signed) ->
    minusAddrW iw (plusAddrW iw a x) a :~: fromSignedBits (toSignedBits (bitsCount (intWidthBits iw)) x)
addrMinusPlusCancel iw a x =
    addrMinusPlusCancelBits
        (bitsCount (intWidthBits iw))
        (toUnsignedBits (bitsCount (intWidthBits iw)) a)
        (toSignedBits (bitsCount (intWidthBits iw)) x)
        (readBitsHasLen (bitsCount (intWidthBits iw)) (MkBitReader False False a))
        (toSignedBitsHasLen (bitsCount (intWidthBits iw)) x)

-- | @b + (a - b) = trunc_w a@ for every pair of machine addresses.
addrPlusMinusCancel ::
    foreach (iw :: IntWidth) (a :: Binary) (b :: Binary) ->
    plusAddrW iw b (minusAddrW iw a b) :~: fromUnsignedBits (toUnsignedBits (bitsCount (intWidthBits iw)) a)
addrPlusMinusCancel iw a b =
    case toFromSignedBitsW
        (intWidthBits iw)
        (subBitVec (toUnsignedBits (bitsCount (intWidthBits iw)) a) (toUnsignedBits (bitsCount (intWidthBits iw)) b))
        ( addBitVecHasLen
            (bitsCount (intWidthBits iw))
            True
            (toUnsignedBits (bitsCount (intWidthBits iw)) a)
            (notBits (toUnsignedBits (bitsCount (intWidthBits iw)) b))
            (readBitsHasLen (bitsCount (intWidthBits iw)) (MkBitReader False False a))
            (notBitsHasLen (bitsCount (intWidthBits iw)) (toUnsignedBits (bitsCount (intWidthBits iw)) b) (readBitsHasLen (bitsCount (intWidthBits iw)) (MkBitReader False False b)))
        ) of
        Refl ->
            case addBitVecComm
                False
                (toUnsignedBits (bitsCount (intWidthBits iw)) b)
                (subBitVec (toUnsignedBits (bitsCount (intWidthBits iw)) a) (toUnsignedBits (bitsCount (intWidthBits iw)) b)) of
                Refl ->
                    case subAddCancelR
                        (bitsCount (intWidthBits iw))
                        (toUnsignedBits (bitsCount (intWidthBits iw)) a)
                        (toUnsignedBits (bitsCount (intWidthBits iw)) b)
                        (readBitsHasLen (bitsCount (intWidthBits iw)) (MkBitReader False False a))
                        (readBitsHasLen (bitsCount (intWidthBits iw)) (MkBitReader False False b)) of
                        Refl -> Refl

-- | Normalize an unsigned magnitude to fixed width @w@.
normU :: BitWidth -> Binary -> Binary
normU w b = fromUnsignedBits (toUnsignedBits (bitsCount w) b)

-- | @castWord32ToFloat# (castFloatToWord32# x)@ preserves the normalized 32-bit IEEE pattern.
floatWord32Roundtrip ::
    foreach (iw :: IntWidth) (b :: Binary) ->
    evalPrimOp1 iw OpWord32ToFloat (ELWord32 (normU W32 b)) :~: Just (ELFloat ('Bits32 (normU W32 b)))
floatWord32Roundtrip _ b =
    let h = readBitsHasLen (bitsCount W32) (MkBitReader False False b)
     in case toFromUnsignedBits (bitsCount W32) (toUnsignedBits (bitsCount W32) b) h of
            Refl -> Refl

-- | @castFloatToWord32# (castWord32ToFloat# x)@ preserves the normalized 32-bit word.
word32FloatRoundtrip ::
    foreach (iw :: IntWidth) (b :: Binary) ->
    evalPrimOp1 iw OpFloatToWord32 (ELFloat ('Bits32 (normU W32 b))) :~: Just (ELWord32 (normU W32 b))
word32FloatRoundtrip _ b =
    let h = readBitsHasLen (bitsCount W32) (MkBitReader False False b)
     in case toFromUnsignedBits (bitsCount W32) (toUnsignedBits (bitsCount W32) b) h of
            Refl -> Refl

-- | @castWord64ToDouble# (castDoubleToWord64# x)@ preserves the normalized 64-bit IEEE pattern.
doubleWord64Roundtrip ::
    foreach (iw :: IntWidth) (b :: Binary) ->
    evalPrimOp1 iw OpWord64ToDouble (ELWord64 (normU W64 b)) :~: Just (ELDouble ('Bits64 (normU W64 b)))
doubleWord64Roundtrip _ b =
    let h = readBitsHasLen (bitsCount W64) (MkBitReader False False b)
     in case toFromUnsignedBits (bitsCount W64) (toUnsignedBits (bitsCount W64) b) h of
            Refl -> Refl

-- | @castDoubleToWord64# (castWord64ToDouble# x)@ preserves the normalized 64-bit word.
word64DoubleRoundtrip ::
    foreach (iw :: IntWidth) (b :: Binary) ->
    evalPrimOp1 iw OpDoubleToWord64 (ELDouble ('Bits64 (normU W64 b))) :~: Just (ELWord64 (normU W64 b))
word64DoubleRoundtrip _ b =
    let h = readBitsHasLen (bitsCount W64) (MkBitReader False False b)
     in case toFromUnsignedBits (bitsCount W64) (toUnsignedBits (bitsCount W64) b) h of
            Refl -> Refl
