{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | In-kernel 100%-total LL(1) lexer and parser for Surface Dependent Haskell (@.dhs@).

This module operates directly on raw bytes represented as @List Binary@ (each
byte @0..255@ encoded in bijective base two from "DHCore.Dep.Prim"). Host tools
perform only a 1-to-1 @Word8 -> Binary@ conversion and hand the byte list to
the kernel, leaving zero host parser code in the trusted computing base.

The concrete syntax is explicit-delimiter Haskell-like syntax with no offside
rule and no user-defined fixity: blocks use explicit @{ ... ; ... }@, top-level
declarations and bindings are @;@-separated, application is left-associative,
and keywords disambiguate every form with 1-to-2 token lookahead.

See Note [Fuel-indexed total LL(1) parsing] and Note [Explicit-delimiter .dhs grammar].
-}
module DHCore.Dep.Surface.Parse (
    -- * Lexical tokens and parse diagnostics
    Token (..),
    ParseError (..),
    ParseResult (..),
    ParsedFile (..),

    -- * Pure byte-level comparison helpers
    OrdBin (..),
    cmpBin (..),
    lexBytes (..),

    -- * Top-level parsing entry points
    parseTokensProgram (..),
    parseTokensModule (..),
    parseTokensFile (..),
    parseProgram (..),
    parseModule (..),
    parseFile (..),
) where

import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..), UnliftedRep (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Prim.Ops (ArithOp (..), BitOp (..), BitWidth (..), CmpOp (..), PrimOp1 (..), PrimOp2 (..))
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), ScalarRep (..), SortTyCon (..))
import DHCore.Dep.Surface.AST
import DHCore.Dep.Syntax (ExistsFlag (..), IntWidth (..), MatchFlag (..), RetVis (..), SizeOrdRel (..), SizeSort (..), TermMode (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Fuel-indexed total LL(1) parsing]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A recursive-descent parser passes a token stream @List Token@ and returns the
remaining suffix after each sub-expression. Because the returned suffix comes
through a result constructor, GHC's size-change termination (SCT) checker
cannot track that the suffix is structurally shorter than the input stream.

Both the lexer loop and the parser therefore take an explicit Peano 'Nat' fuel
parameter as argument 0, initialized to a linear bound in the input length
(@Succ (lenBytes bs)@ for lexing; @mul8 (Succ (lenTokens toks))@ for parsing).
Every recursive call in the parser SCC strictly decrements argument 0, which
guarantees 100% GHC-SCT totality with small size-change graphs and zero
@too-many-graphs@ failures.
-}

{- Note [Explicit-delimiter .dhs grammar]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Top-level programs consist of @;@-separated declarations (@data@, @newtype@),
definitions (@def@, @fun@ / @transparent@, @assume@), and a final @main = e;@
(or @entry = e;@) entry point:

  * @data D (a :: K) ... where { C :: slots -> D ...; ... };@
  * @newtype N (a :: K) ... = MkN Ty;@
  * @def f :: Ty = Expr;@
  * @transparent f [eq_f] :: Ty = Expr;@ (or @fun f [eq_f] :: Ty = Expr;@)
  * @assume f :: Ty;@
  * @main = Expr;@

A module or a program can start with @\@target 32;@ or @\@target 64;@.
The target also records the requirement of a width-independent body.
Write @\@intAdd 32 (left) (right)@ or @\@intAdd 64 (left) (right)@ for
strict machine Int addition. Use parentheses around the full addition
when it is itself an argument. The marker names are contextual.

Case expressions carry explicit scrutinee and result types and named arms in
any order:

  * @case (e :: ScrutTy) returning ResTy of { Con x y -> body; ... }@
  * @caseR (e :: ScrutTy) returning ResTy of { Con x [c] -> body; ... }@

Constructor applications list leading datatype type arguments with @\@T@,
followed by telescope-ordered arguments: @{\@T}@ (existential type),
@{~co}@ (nominal coercion), @{~R rco}@ (representational coercion), and
ordinary atomic expressions. Term-in-type indices use @[e]@ inside types.
-}

--------------------------------------------------------------------------------
-- Pure algebraic byte ordering and ASCII constants
--------------------------------------------------------------------------------

-- | Ordering of two bijective base-2 magnitudes.
data OrdBin = BLT | BEQ | BGT
    deriving (Eq, Show)

-- | Total structural comparison on bijective base-2 'Binary' numbers.
cmpBin :: Binary -> Binary -> OrdBin
cmpBin BZero BZero = BEQ
cmpBin BZero (B1 _) = BLT
cmpBin BZero (B2 _) = BLT
cmpBin (B1 _) BZero = BGT
cmpBin (B2 _) BZero = BGT
cmpBin (B1 a) (B1 b) = cmpBin a b
cmpBin (B2 a) (B2 b) = cmpBin a b
cmpBin (B1 a) (B2 b) = case cmpBin a b of
    BGT -> BGT
    _ -> BLT
cmpBin (B2 a) (B1 b) = case cmpBin a b of
    BLT -> BLT
    _ -> BGT

inRangeBin :: Binary -> Binary -> Binary -> Bool
inRangeBin lo hi b = case cmpBin b lo of
    BLT -> False
    _ -> case cmpBin b hi of
        BGT -> False
        _ -> True

bTab, bNL, bCR, bSpace :: Binary
bTab = B1 (B2 (B1 BZero))
bNL = B2 (B2 (B1 BZero))
bCR = B1 (B2 (B2 BZero))
bSpace = B2 (B1 (B1 (B1 (B1 BZero))))

bHash, bPercent, bQuote, bLParen, bRParen, bComma, bDash, bDot, bSlash :: Binary
bHash = B1 (B1 (B2 (B1 (B1 BZero))))
bPercent = B1 (B2 (B2 (B1 (B1 BZero))))
bQuote = B1 (B1 (B1 (B2 (B1 BZero))))
bLParen = B2 (B1 (B1 (B2 (B1 BZero))))
bRParen = B1 (B2 (B1 (B2 (B1 BZero))))
bComma = B2 (B1 (B2 (B2 (B1 BZero))))
bDash = B1 (B2 (B2 (B2 (B1 BZero))))
bDot = B2 (B2 (B2 (B2 (B1 BZero))))
bSlash = B1 (B1 (B1 (B1 (B2 BZero))))

b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 :: Binary
b0 = B2 (B1 (B1 (B1 (B2 BZero))))
b1 = B1 (B2 (B1 (B1 (B2 BZero))))
b2 = B2 (B2 (B1 (B1 (B2 BZero))))
b3 = B1 (B1 (B2 (B1 (B2 BZero))))
b4 = B2 (B1 (B2 (B1 (B2 BZero))))
b5 = B1 (B2 (B2 (B1 (B2 BZero))))
b6 = B2 (B2 (B2 (B1 (B2 BZero))))
b7 = B1 (B1 (B1 (B2 (B2 BZero))))
b8 = B2 (B1 (B1 (B2 (B2 BZero))))
b9 = B1 (B2 (B1 (B2 (B2 BZero))))

bColon, bSemi, bLt, bEq, bGt, bAt :: Binary
bColon = B2 (B2 (B1 (B2 (B2 BZero))))
bSemi = B1 (B1 (B2 (B2 (B2 BZero))))
bLt = B2 (B1 (B2 (B2 (B2 BZero))))
bEq = B1 (B2 (B2 (B2 (B2 BZero))))
bGt = B2 (B2 (B2 (B2 (B2 BZero))))
bAt = B2 (B1 (B1 (B1 (B1 (B1 BZero)))))

bA, bB, bC, bD, bE, bF, bH, bI, bK, bL, bM, bN, bO, bP, bR, bS, bT, bU, bW, bY, bZ :: Binary
bA = B1 (B2 (B1 (B1 (B1 (B1 BZero)))))
bB = B2 (B2 (B1 (B1 (B1 (B1 BZero)))))
bC = B1 (B1 (B2 (B1 (B1 (B1 BZero)))))
bD = B2 (B1 (B2 (B1 (B1 (B1 BZero)))))
bE = B1 (B2 (B2 (B1 (B1 (B1 BZero)))))
bF = B2 (B2 (B2 (B1 (B1 (B1 BZero)))))
bH = B2 (B1 (B1 (B2 (B1 (B1 BZero)))))
bI = B1 (B2 (B1 (B2 (B1 (B1 BZero)))))
bK = B1 (B1 (B2 (B2 (B1 (B1 BZero)))))
bL = B2 (B1 (B2 (B2 (B1 (B1 BZero)))))
bM = B1 (B2 (B2 (B2 (B1 (B1 BZero)))))
bN = B2 (B2 (B2 (B2 (B1 (B1 BZero)))))
bO = B1 (B1 (B1 (B1 (B2 (B1 BZero)))))
bP = B2 (B1 (B1 (B1 (B2 (B1 BZero)))))
bR = B2 (B2 (B1 (B1 (B2 (B1 BZero)))))
bS = B1 (B1 (B2 (B1 (B2 (B1 BZero)))))
bT = B2 (B1 (B2 (B1 (B2 (B1 BZero)))))
bU = B1 (B2 (B2 (B1 (B2 (B1 BZero)))))
bW = B1 (B1 (B1 (B2 (B2 (B1 BZero)))))
bY = B1 (B2 (B1 (B2 (B2 (B1 BZero)))))
bZ = B2 (B2 (B1 (B2 (B2 (B1 BZero)))))

bLBrack, bBSlash, bRBrack, bUnder :: Binary
bLBrack = B1 (B1 (B2 (B2 (B2 (B1 BZero)))))
bBSlash = B2 (B1 (B2 (B2 (B2 (B1 BZero)))))
bRBrack = B1 (B2 (B2 (B2 (B2 (B1 BZero)))))
bUnder = B1 (B1 (B1 (B1 (B1 (B2 BZero)))))

ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, by, bz :: Binary
ba = B1 (B2 (B1 (B1 (B1 (B2 BZero)))))
bb = B2 (B2 (B1 (B1 (B1 (B2 BZero)))))
bc = B1 (B1 (B2 (B1 (B1 (B2 BZero)))))
bd = B2 (B1 (B2 (B1 (B1 (B2 BZero)))))
be = B1 (B2 (B2 (B1 (B1 (B2 BZero)))))
bf = B2 (B2 (B2 (B1 (B1 (B2 BZero)))))
bg = B1 (B1 (B1 (B2 (B1 (B2 BZero)))))
bh = B2 (B1 (B1 (B2 (B1 (B2 BZero)))))
bi = B1 (B2 (B1 (B2 (B1 (B2 BZero)))))
bj = B2 (B2 (B1 (B2 (B1 (B2 BZero)))))
bk = B1 (B1 (B2 (B2 (B1 (B2 BZero)))))
bl = B2 (B1 (B2 (B2 (B1 (B2 BZero)))))
bm = B1 (B2 (B2 (B2 (B1 (B2 BZero)))))
bn = B2 (B2 (B2 (B2 (B1 (B2 BZero)))))
bo = B1 (B1 (B1 (B1 (B2 (B2 BZero)))))
bp = B2 (B1 (B1 (B1 (B2 (B2 BZero)))))
bq = B1 (B2 (B1 (B1 (B2 (B2 BZero)))))
br = B2 (B2 (B1 (B1 (B2 (B2 BZero)))))
bs = B1 (B1 (B2 (B1 (B2 (B2 BZero)))))
bt = B2 (B1 (B2 (B1 (B2 (B2 BZero)))))
bu = B1 (B2 (B2 (B1 (B2 (B2 BZero)))))
bv = B2 (B2 (B2 (B1 (B2 (B2 BZero)))))
bw = B1 (B1 (B1 (B2 (B2 (B2 BZero)))))
bx = B2 (B1 (B1 (B2 (B2 (B2 BZero)))))
by = B1 (B2 (B1 (B2 (B2 (B2 BZero)))))
bz = B2 (B2 (B1 (B2 (B2 (B2 BZero)))))

bLBrace, bPipe, bRBrace, bTilde :: Binary
bLBrace = B1 (B1 (B2 (B2 (B2 (B2 BZero)))))
bPipe = B2 (B1 (B2 (B2 (B2 (B2 BZero)))))
bRBrace = B1 (B2 (B2 (B2 (B2 (B2 BZero)))))
bTilde = B2 (B2 (B2 (B2 (B2 (B2 BZero)))))

isSpaceByte :: Binary -> Bool
isSpaceByte b =
    case sameBin b bSpace of
        True -> True
        False -> case sameBin b bNL of
            True -> True
            False -> case sameBin b bTab of
                True -> True
                False -> sameBin b bCR

isUpperByte :: Binary -> Bool
isUpperByte b = inRangeBin bA bZ b

isLowerByte :: Binary -> Bool
isLowerByte b = case inRangeBin ba bz b of
    True -> True
    False -> sameBin b bUnder

isDigitByte :: Binary -> Bool
isDigitByte b = inRangeBin b0 b9 b

isIdentContByte :: Binary -> Bool
isIdentContByte b = case isUpperByte b of
    True -> True
    False -> case isLowerByte b of
        True -> True
        False -> case isDigitByte b of
            True -> True
            False -> case sameBin b bQuote of
                True -> True
                False -> sameBin b bHash

succBin :: Binary -> Binary
succBin BZero = B1 BZero
succBin (B1 b) = B2 b
succBin (B2 b) = B1 (succBin b)

predBin :: Binary -> Binary
predBin BZero = BZero
predBin (B1 BZero) = BZero
predBin (B1 b) = B2 (predBin b)
predBin (B2 b) = B1 b

addBin :: Binary -> Binary -> Binary
addBin BZero b = b
addBin a BZero = a
addBin (B1 a) (B1 b) = B2 (addBin a b)
addBin (B1 a) (B2 b) = B1 (succBin (addBin a b))
addBin (B2 a) (B1 b) = B1 (succBin (addBin a b))
addBin (B2 a) (B2 b) = B2 (succBin (addBin a b))

mul10Bin :: Binary -> Binary
mul10Bin b =
    let b2 = addBin b b
        b4 = addBin b2 b2
        b8 = addBin b4 b4
     in addBin b8 b2

doubleNatP :: Nat -> Nat
doubleNatP Zero = Zero
doubleNatP (Succ n) = Succ (Succ (doubleNatP n))

binToNat :: Binary -> Nat
binToNat BZero = Zero
binToNat (B1 b) = Succ (doubleNatP (binToNat b))
binToNat (B2 b) = Succ (Succ (doubleNatP (binToNat b)))

digitToBin :: Binary -> Maybe Binary
digitToBin b
    | sameBin b b0 = Just BZero
    | sameBin b b1 = Just (B1 BZero)
    | sameBin b b2 = Just (B2 BZero)
    | sameBin b b3 = Just (B1 (B1 BZero))
    | sameBin b b4 = Just (B2 (B1 BZero))
    | sameBin b b5 = Just (B1 (B2 BZero))
    | sameBin b b6 = Just (B2 (B2 BZero))
    | sameBin b b7 = Just (B1 (B1 (B1 BZero)))
    | sameBin b b8 = Just (B2 (B1 (B1 BZero)))
    | sameBin b b9 = Just (B1 (B2 (B1 BZero)))
    | otherwise = Nothing

--------------------------------------------------------------------------------
-- Tokens and diagnostics
--------------------------------------------------------------------------------

-- | Lexical tokens of the explicit-delimiter @.dhs@ language.
data Token
    = TokLBrace
    | TokRBrace
    | TokLParen
    | TokRParen
    | TokLBrack
    | TokRBrack
    | TokSemi
    | TokComma
    | TokDot
    | TokEq
    | TokColonColon
    | TokArrow
    | TokArrowM
    | TokArrowFlag
    | TokFatArrow
    | TokTilde
    | TokTildeR
    | TokTildeLt
    | TokTildeS
    | TokSizeLt
    | TokSizeLtExt
    | TokSizeLe
    | TokSizeLeExt
    | TokLam
    | TokTyLam
    | TokAt
    | TokPercent
    | TokModeL
    | TokModeP
    | TokQuote
    | TokCast
    | TokCastR
    | TokCastK
    | TokCastSM
    | TokCastSize
    | TokUnder
    | -- | Uppercase identifier (type or data constructor).
      TokUpper Name
    | -- | Lowercase identifier (variable or definition name).
      TokLower Name
    | -- | Nonnegative integer literal stored in compact bijective base two.
      TokNum Binary
    | -- | Unboxed primitive type token (@Int#@, @Char#@, @Word#@, @Float#@, @Double#@, @ByteArray#@).
      TokPrimTy PrimTy
    | -- | Built-in keywords.
      TokKwData
    | TokKwNewtype
    | TokKwFamily
    | TokKwWhere
    | TokKwDef
    | TokKwFun
    | TokKwTransparent
    | TokKwAssume
    | TokKwMain
    | TokKwType
    | TokKwUnboxed
    | TokKwKTy
    | TokKwKCoFun
    | TokKwMatchability
    | TokKwMatchable
    | TokKwUnmatchable
    | TokKwMultiplicity
    | TokKwOne
    | TokKwMany
    | TokKwMultMul
    | TokKwSubMult
    | TokKwForall
    | TokKwForeach
    | TokKwExists
    | TokKwFam
    | TokKwHidden
    | TokKwTCApp
    | TokKwLit
    | TokKwCase
    | TokKwCaseR
    | TokKwCaseRaw
    | TokKwCaseRRaw
    | TokKwCaseMatch
    | TokKwCaseLit
    | TokKwReturning
    | TokKwOf
    | TokKwLet
    | TokKwIn
    | TokKwFix
    | TokKwPack
    | TokKwUnpack
    | TokKwUnpackPack
    | TokKwUnpackCase
    | TokKwUnpackNested
    | TokKwPrivateField
    | TokKwObservedCase
    | TokKwObservedField
    | TokKwAbsurd
    | TokKwCast
    | TokKwCastR
    | TokKwWrap
    | TokKwUnwrap
    deriving (Eq, Show)

-- | Result of parsing a @.dhs@ file that may or may not have a @main@ entry point.
data ParsedFile
    = ParsedModule SModule
    | ParsedProgram SProgram
    | ParsedTargetModule IntWidth SModule
    | ParsedTargetProgram IntWidth SProgram
    deriving (Eq, Show)

-- | Structured lexer or parser diagnostic.
data ParseError
    = ErrLexByte Binary
    | ErrUnexpectedEof
    | ErrUnexpectedTok Token
    | ErrExpectedTok Token
    | ErrBadIntWidth Binary
    | ErrBadConResult Name
    | ErrTrailingTokens
    | ErrParseFuel
    deriving (Eq, Show)

-- | Pure algebraic outcome of lexing or parsing.
data ParseResult a
    = ParseErr ParseError
    | ParseOk a
    deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Lexer (100% total, fuel-indexed on input byte length)
--------------------------------------------------------------------------------

lenBytes :: List Binary -> Nat
lenBytes [] = Zero
lenBytes (_ : bs) = Succ (lenBytes bs)

addNatP :: Nat -> Nat -> Nat
addNatP Zero n = n
addNatP (Succ m) n = Succ (addNatP m n)

skipLineComment :: List Binary -> List Binary
skipLineComment [] = []
skipLineComment (b : rest) = case sameBin b bNL of
    True -> rest
    False -> skipLineComment rest

data SpanIdent = MkSpanIdent (List Binary) (List Binary)

spanIdent :: List Binary -> SpanIdent
spanIdent [] = MkSpanIdent [] []
spanIdent (b : rest) = case isIdentContByte b of
    True -> case spanIdent rest of
        MkSpanIdent xs tailBs -> MkSpanIdent (b : xs) tailBs
    False -> MkSpanIdent [] (b : rest)

data SpanBin = MkSpanBin Binary (List Binary)

spanBinAcc :: Binary -> List Binary -> SpanBin
spanBinAcc acc [] = MkSpanBin acc []
spanBinAcc acc (b : rest) = case digitToBin b of
    Just d -> spanBinAcc (addBin (mul10Bin acc) d) rest
    Nothing -> MkSpanBin acc (b : rest)

classifyLower :: List Binary -> Token
classifyLower chars
    | sameBinList chars (bUnder : []) = TokUnder
    | sameBinList chars (bd : ba : bt : ba : []) = TokKwData
    | sameBinList chars (bn : be : bw : bt : by : bp : be : []) = TokKwNewtype
    | sameBinList chars (bf : ba : bm : bi : bl : by : []) = TokKwFamily
    | sameBinList chars (bw : bh : be : br : be : []) = TokKwWhere
    | sameBinList chars (bd : be : bf : []) = TokKwDef
    | sameBinList chars (bf : bu : bn : []) = TokKwFun
    | sameBinList chars (bt : br : ba : bn : bs : bp : ba : br : be : bn : bt : []) = TokKwTransparent
    | sameBinList chars (ba : bs : bs : bu : bm : be : []) = TokKwAssume
    | sameBinList chars (bm : ba : bi : bn : []) = TokKwMain
    | sameBinList chars (be : bn : bt : br : by : []) = TokKwMain
    | sameBinList chars (bf : bo : br : ba : bl : bl : []) = TokKwForall
    | sameBinList chars (bf : bo : br : be : ba : bc : bh : []) = TokKwForeach
    | sameBinList chars (be : bx : bi : bs : bt : bs : []) = TokKwExists
    | sameBinList chars (bf : ba : bm : []) = TokKwFam
    | sameBinList chars (bh : bi : bd : bd : be : bn : []) = TokKwHidden
    | sameBinList chars (bt : bc : ba : bp : bp : []) = TokKwTCApp
    | sameBinList chars (bl : bi : bt : []) = TokKwLit
    | sameBinList chars (bc : ba : bs : be : []) = TokKwCase
    | sameBinList chars (bc : ba : bs : be : bR : []) = TokKwCaseR
    | sameBinList chars (bc : ba : bs : be : bR : ba : bw : []) = TokKwCaseRaw
    | sameBinList chars (bc : ba : bs : be : bR : bR : ba : bw : []) = TokKwCaseRRaw
    | sameBinList chars (bc : ba : bs : be : bM : ba : bt : bc : bh : []) = TokKwCaseMatch
    | sameBinList chars (bc : ba : bs : be : bL : bi : bt : []) = TokKwCaseLit
    | sameBinList chars (br : be : bt : bu : br : bn : bi : bn : bg : []) = TokKwReturning
    | sameBinList chars (bo : bf : []) = TokKwOf
    | sameBinList chars (bl : be : bt : []) = TokKwLet
    | sameBinList chars (bi : bn : []) = TokKwIn
    | sameBinList chars (bf : bi : bx : []) = TokKwFix
    | sameBinList chars (bp : ba : bc : bk : []) = TokKwPack
    | sameBinList chars (bu : bn : bp : ba : bc : bk : []) = TokKwUnpack
    | sameBinList chars (bu : bn : bp : ba : bc : bk : bP : ba : bc : bk : []) = TokKwUnpackPack
    | sameBinList chars (bu : bn : bp : ba : bc : bk : bC : ba : bs : be : []) = TokKwUnpackCase
    | sameBinList chars (bu : bn : bp : ba : bc : bk : bN : be : bs : bt : be : bd : []) = TokKwUnpackNested
    | sameBinList chars (bp : br : bi : bv : ba : bt : be : bF : bi : be : bl : bd : []) = TokKwPrivateField
    | sameBinList chars (bo : bb : bs : be : br : bv : be : bd : bC : ba : bs : be : []) = TokKwObservedCase
    | sameBinList chars (bo : bb : bs : be : br : bv : be : bd : bF : bi : be : bl : bd : []) = TokKwObservedField
    | sameBinList chars (ba : bb : bs : bu : br : bd : []) = TokKwAbsurd
    | sameBinList chars (bc : ba : bs : bt : []) = TokKwCast
    | sameBinList chars (bc : ba : bs : bt : bR : []) = TokKwCastR
    | sameBinList chars (bs : bu : bb : bm : bu : bl : bt : []) = TokKwSubMult
    | sameBinList chars (bw : br : ba : bp : []) = TokKwWrap
    | sameBinList chars (bu : bn : bw : br : ba : bp : []) = TokKwUnwrap
    | otherwise = TokLower (MkName chars)

classifyUpper :: List Binary -> Token
classifyUpper chars
    | sameBinList chars (bT : by : bp : be : []) = TokKwType
    | sameBinList chars (bU : bn : bb : bo : bx : be : bd : []) = TokKwUnboxed
    | sameBinList chars (bK : bT : by : []) = TokKwKTy
    | sameBinList chars (bK : bC : bo : bF : bu : bn : []) = TokKwKCoFun
    | sameBinList chars (bM : ba : bt : bc : bh : ba : bb : bi : bl : bi : bt : by : []) = TokKwMatchability
    | sameBinList chars (bM : ba : bt : bc : bh : ba : bb : bl : be : []) = TokKwMatchable
    | sameBinList chars (bU : bn : bm : ba : bt : bc : bh : ba : bb : bl : be : []) = TokKwUnmatchable
    | sameBinList chars (bM : bu : bl : bt : bi : bp : bl : bi : bc : bi : bt : by : []) = TokKwMultiplicity
    | sameBinList chars (bO : bn : be : []) = TokKwOne
    | sameBinList chars (bM : ba : bn : by : []) = TokKwMany
    | sameBinList chars (bM : bu : bl : bt : bM : bu : bl : []) = TokKwMultMul
    | sameBinList chars (bI : bn : bt : bHash : []) = TokPrimTy PInt
    | sameBinList chars (bC : bh : ba : br : bHash : []) = TokPrimTy PChar
    | sameBinList chars (bW : bo : br : bd : bHash : []) = TokPrimTy PWord
    | sameBinList chars (bF : bl : bo : ba : bt : bHash : []) = TokPrimTy PFloat
    | sameBinList chars (bD : bo : bu : bb : bl : be : bHash : []) = TokPrimTy PDouble
    | sameBinList chars (bB : by : bt : be : bA : br : br : ba : by : bHash : []) = TokPrimTy PByteArray
    | sameBinList chars (bU : bn : bi : bt : bHash : []) = TokPrimTy PUnit
    | sameBinList chars (bA : bd : bd : br : bHash : []) = TokPrimTy PAddr
    | sameBinList chars (bI : bn : bt : b8 : bHash : []) = TokPrimTy PInt8
    | sameBinList chars (bI : bn : bt : b1 : b6 : bHash : []) = TokPrimTy PInt16
    | sameBinList chars (bI : bn : bt : b3 : b2 : bHash : []) = TokPrimTy PInt32
    | sameBinList chars (bI : bn : bt : b6 : b4 : bHash : []) = TokPrimTy PInt64
    | sameBinList chars (bW : bo : br : bd : b8 : bHash : []) = TokPrimTy PWord8
    | sameBinList chars (bW : bo : br : bd : b1 : b6 : bHash : []) = TokPrimTy PWord16
    | sameBinList chars (bW : bo : br : bd : b3 : b2 : bHash : []) = TokPrimTy PWord32
    | sameBinList chars (bW : bo : br : bd : b6 : b4 : bHash : []) = TokPrimTy PWord64
    | otherwise = TokUpper (MkName chars)

lexStep :: Nat -> List Binary -> ParseResult (List Token)
lexStep Zero _ = ParseErr ErrParseFuel
lexStep (Succ fuel) [] = ParseOk []
lexStep (Succ fuel) (b : rest)
    | isSpaceByte b = lexStep fuel rest
    | sameBin b bLBrace = consTok TokLBrace (lexStep fuel rest)
    | sameBin b bRBrace = consTok TokRBrace (lexStep fuel rest)
    | sameBin b bLParen = consTok TokLParen (lexStep fuel rest)
    | sameBin b bRParen = consTok TokRParen (lexStep fuel rest)
    | sameBin b bLBrack = consTok TokLBrack (lexStep fuel rest)
    | sameBin b bRBrack = consTok TokRBrack (lexStep fuel rest)
    | sameBin b bSemi = consTok TokSemi (lexStep fuel rest)
    | sameBin b bComma = consTok TokComma (lexStep fuel rest)
    | sameBin b bDot = consTok TokDot (lexStep fuel rest)
    | sameBin b bAt = consTok TokAt (lexStep fuel rest)
    | sameBin b bPercent = case rest of
        b2 : rest2 -> case sameBin b2 bL of
            True -> case rest2 of
                b3 : _ | isIdentContByte b3 -> consTok TokPercent (lexStep fuel rest)
                _ -> consTok TokModeL (lexStep fuel rest2)
            False -> case sameBin b2 bP of
                True -> case rest2 of
                    b3 : _ | isIdentContByte b3 -> consTok TokPercent (lexStep fuel rest)
                    _ -> consTok TokModeP (lexStep fuel rest2)
                False -> consTok TokPercent (lexStep fuel rest)
        [] -> consTok TokPercent (lexStep fuel rest)
    | sameBin b bLt = case rest of
        b2 : rest2 -> case sameBin b2 bHash of
            True -> case rest2 of
                b3 : rest3 -> case sameBin b3 bE of
                    True -> case rest3 of
                        b4 : _ | isIdentContByte b4 -> consTok TokSizeLt (lexStep fuel rest2)
                        _ -> consTok TokSizeLtExt (lexStep fuel rest3)
                    False -> consTok TokSizeLt (lexStep fuel rest2)
                [] -> consTok TokSizeLt (lexStep fuel rest2)
            False -> case sameBin b2 bEq of
                True -> case rest2 of
                    b3 : rest3 -> case sameBin b3 bHash of
                        True -> case rest3 of
                            b4 : rest4 -> case sameBin b4 bE of
                                True -> case rest4 of
                                    b5 : _ | isIdentContByte b5 -> consTok TokSizeLe (lexStep fuel rest3)
                                    _ -> consTok TokSizeLeExt (lexStep fuel rest4)
                                False -> consTok TokSizeLe (lexStep fuel rest3)
                            [] -> consTok TokSizeLe (lexStep fuel rest3)
                        False -> ParseErr (ErrLexByte b)
                    [] -> ParseErr (ErrLexByte b)
                False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | sameBin b bQuote = consTok TokQuote (lexStep fuel rest)
    | sameBin b bColon = case rest of
        b2 : rest2 -> case sameBin b2 bColon of
            True -> consTok TokColonColon (lexStep fuel rest2)
            False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | sameBin b bEq = case rest of
        b2 : rest2 -> case sameBin b2 bGt of
            True -> consTok TokFatArrow (lexStep fuel rest2)
            False -> consTok TokEq (lexStep fuel rest)
        [] -> consTok TokEq (lexStep fuel rest)
    | sameBin b bDash = case rest of
        b2 : rest2 -> case sameBin b2 bDash of
            True -> lexStep fuel (skipLineComment rest2)
            False -> case sameBin b2 bGt of
                True -> case rest2 of
                    b3 : rest3 -> case sameBin b3 bM of
                        True -> consTok TokArrowM (lexStep fuel rest3)
                        False -> case sameBin b3 bAt of
                            True -> consTok TokArrowFlag (lexStep fuel rest3)
                            False -> consTok TokArrow (lexStep fuel rest2)
                    [] -> consTok TokArrow (lexStep fuel rest2)
                False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | sameBin b bTilde = case rest of
        b2 : rest2 -> case sameBin b2 bR of
            True -> consTok TokTildeR (lexStep fuel rest2)
            False -> case sameBin b2 bLt of
                True -> consTok TokTildeLt (lexStep fuel rest2)
                False -> case sameBin b2 bS of
                    True -> case rest2 of
                        b3 : _ | isIdentContByte b3 -> consTok TokTilde (lexStep fuel rest)
                        _ -> consTok TokTildeS (lexStep fuel rest2)
                    False -> consTok TokTilde (lexStep fuel rest)
        [] -> consTok TokTilde (lexStep fuel rest)
    | sameBin b bBSlash = case rest of
        b2 : rest2 -> case sameBin b2 bBSlash of
            True -> consTok TokTyLam (lexStep fuel rest2)
            False -> consTok TokLam (lexStep fuel rest)
        [] -> consTok TokLam (lexStep fuel rest)
    | sameBin b bSlash = case rest of
        b2 : rest2 -> case sameBin b2 bBSlash of
            True -> consTok TokTyLam (lexStep fuel rest2)
            False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | sameBin b bPipe = case rest of
        b2 : rest2 -> case sameBin b2 bGt of
            True -> case rest2 of
                b3 : rest3 -> case sameBin b3 bR of
                    True -> consTok TokCastR (lexStep fuel rest3)
                    False -> case sameBin b3 bK of
                        True -> consTok TokCastK (lexStep fuel rest3)
                        False -> case sameBin b3 bM of
                            True -> consTok TokCastSM (lexStep fuel rest3)
                            False -> case sameBin b3 bS of
                                True -> consTok TokCastSize (lexStep fuel rest3)
                                False -> consTok TokCast (lexStep fuel rest2)
                [] -> consTok TokCast (lexStep fuel rest2)
            False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | isUpperByte b = case spanIdent rest of
        MkSpanIdent xs tailBs -> consTok (classifyUpper (b : xs)) (lexStep fuel tailBs)
    | isLowerByte b = case spanIdent rest of
        MkSpanIdent xs tailBs -> consTok (classifyLower (b : xs)) (lexStep fuel tailBs)
    | isDigitByte b = case digitToBin b of
        Just d -> case spanBinAcc d rest of
            MkSpanBin n tailBs -> consTok (TokNum n) (lexStep fuel tailBs)
        Nothing -> ParseErr (ErrLexByte b)
    | otherwise = ParseErr (ErrLexByte b)

consTok :: Token -> ParseResult (List Token) -> ParseResult (List Token)
consTok _ (ParseErr err) = ParseErr err
consTok tok (ParseOk ts) = ParseOk (tok : ts)

-- | Lex raw bytes into a token stream.
lexBytes :: List Binary -> ParseResult (List Token)
lexBytes bs = lexStep (Succ (lenBytes bs)) bs

--------------------------------------------------------------------------------
-- Coercion keyword recognition (contextual inside coercion positions)
--------------------------------------------------------------------------------

isKw :: List Binary -> Name -> Bool
isKw kw (MkName bs) = sameBinList kw bs

kwRefl, kwSym, kwTrans, kwCon, kwPro, kwApp, kwCApp, kwAppL, kwAppR, kwNth, kwStep, kwCall :: List Binary
kwRefl = br : be : bf : bl : []
kwSym = bs : by : bm : []
kwTrans = bt : br : ba : bn : bs : []
kwCon = bc : bo : bn : []
kwPro = bp : br : bo : []
kwApp = ba : bp : bp : []
kwCApp = bc : ba : bp : bp : []
kwAppL = ba : bp : bp : bl : []
kwAppR = ba : bp : bp : br : []
kwNth = bn : bt : bh : []
kwStep = bs : bt : be : bp : []
kwCall = bc : ba : bl : bl : []

-- | The opaque extensionality coercion keyword.
kwFunExt :: List Binary
kwFunExt = bf : bu : bn : be : bx : bt : []

kwUnfold, kwEval, kwDom, kwCod, kwPiDom, kwInst, kwInstR, kwCoInst, kwGRefl :: List Binary
kwUnfold = bu : bn : bf : bo : bl : bd : []
kwEval = be : bv : ba : bl : []
kwDom = bd : bo : bm : []
kwCod = bc : bo : bd : []
kwPiDom = bp : bi : bd : bo : bm : []
kwInst = bi : bn : bs : bt : []
kwInstR = bi : bn : bs : bt : bR : []
kwCoInst = bc : bo : bi : bn : bs : bt : []
kwGRefl = bg : br : be : bf : bl : []

kwArr, kwSub, kwNew, kwNom, kwRep, kwPhant, kwVar :: List Binary
kwArr = ba : br : br : []
kwSub = bs : bu : bb : []
kwNew = bn : be : bw : []
kwNom = bn : bo : bm : []
kwRep = br : be : bp : []
kwPhant = bp : bh : ba : bn : bt : []
kwVar = bv : ba : br : []

kwArrFlag, kwAll, kwAllFlag, kwAllD :: List Binary
kwArrFlag = ba : br : br : bF : bl : ba : bg : []
kwAll = ba : bl : bl : []
kwAllFlag = ba : bl : bl : bF : bl : ba : bg : []
kwAllD = ba : bl : bl : bD : []

kwKRefl, kwKSym, kwKTrans, kwKTy, kwKFun, kwKCoFun, kwKAllDom, kwKKind :: List Binary
kwKRefl = bk : br : be : bf : bl : []
kwKSym = bk : bs : by : bm : []
kwKTrans = bk : bt : br : ba : bn : bs : []
kwKTy = bk : bt : by : []
kwKFun = bk : bf : bu : bn : []
kwKCoFun = bk : bc : bo : bF : bu : bn : []
kwKAllDom = bk : ba : bl : bl : bD : bo : bm : []
kwKKind = bk : bk : bi : bn : bd : []

kwPi, kwPiD, kwFamilyCong, kwCaseCo, kwCaseRCo, kwFieldR, kwField :: List Binary
kwPi = bp : bi : []
kwPiD = bp : bi : bD : []
kwFamilyCong = bf : ba : bm : bi : bl : by : bC : bo : bn : bg : []
kwCaseCo = bc : ba : bs : be : bC : bo : []
kwCaseRCo = bc : ba : bs : be : bR : bC : bo : []
kwFieldR = bf : bi : be : bl : bd : bR : []
kwField = bf : bi : be : bl : bd : []

kwCoArr, kwCoArrL, kwCoArrR, kwKindDom, kwGReflFun :: List Binary
kwCoArr = bc : bo : bA : br : br : []
kwCoArrL = bc : bo : bA : br : br : bL : []
kwCoArrR = bc : bo : bA : br : br : bR : []
kwKindDom = bk : bi : bn : bd : bD : bo : bm : []
kwGReflFun = bg : br : be : bf : bl : bF : bu : bn : []

kwLamCo, kwLamRCo, kwTLamCo, kwCoLamCo, kwFixCo, kwLetCo, kwAbsurdCo :: List Binary
kwLamCo = bl : ba : bm : bC : bo : []
kwLamRCo = bl : ba : bm : bR : bC : bo : []
kwTLamCo = bt : bl : ba : bm : bC : bo : []
kwCoLamCo = bc : bo : bL : ba : bm : bC : bo : []
kwFixCo = bf : bi : bx : bC : bo : []
kwLetCo = bl : be : bt : bC : bo : []
kwAbsurdCo = ba : bb : bs : bu : br : bd : bC : bo : []

kwPackPush, kwReplay, kwInstK, kwInstArr, kwFunDom, kwFunInst :: List Binary
kwPackPush = bp : ba : bc : bk : bP : bu : bs : bh : []
kwReplay = br : be : bp : bl : ba : by : []
kwInstK = bi : bn : bs : bt : bK : []
kwInstArr = bi : bn : bs : bt : bA : br : br : []
kwFunDom = bf : bu : bn : bD : bo : bm : []
kwFunInst = bf : bu : bn : bI : bn : bs : bt : []

kwRCoArrL, kwRCoArrR, kwRCoInst :: List Binary
kwRCoArrL = br : bc : bo : bA : br : br : bL : []
kwRCoArrR = br : bc : bo : bA : br : br : bR : []
kwRCoInst = br : bc : bo : bI : bn : bs : bt : []

kwMultMul, kwSelMult, kwSelMultR, kwArrMult, kwArrFlagMult :: List Binary
kwMultMul = bm : bu : bl : bt : bM : bu : bl : []
kwSelMult = bs : be : bl : bM : bu : bl : bt : []
kwSelMultR = bs : be : bl : bM : bu : bl : bt : bR : []
kwArrMult = ba : br : br : bM : bu : bl : bt : []
kwArrFlagMult = ba : br : br : bF : bl : ba : bg : bM : bu : bl : bt : []

kwPiMult, kwPiDMult, kwCaseMultCo, kwCaseRMultCo :: List Binary
kwPiMult = bp : bi : bM : bu : bl : bt : []
kwPiDMult = bp : bi : bD : bM : bu : bl : bt : []
kwCaseMultCo = bc : ba : bs : be : bM : bu : bl : bt : bC : bo : []
kwCaseRMultCo = bc : ba : bs : be : bR : bM : bu : bl : bt : bC : bo : []

kwLamMultCo, kwLamRMultCo, kwLetMultCo :: List Binary
kwLamMultCo = bl : ba : bm : bM : bu : bl : bt : bC : bo : []
kwLamRMultCo = bl : ba : bm : bR : bM : bu : bl : bt : bC : bo : []
kwLetMultCo = bl : be : bt : bM : bu : bl : bt : bC : bo : []

kwSMRefl, kwSMOne, kwSMArr, kwSMOneHead, kwSMArrHead, kwSMAll, kwSMPi, kwSMTrans :: List Binary
kwSMRefl = bs : bm : bR : be : bf : bl : []
kwSMOne = bs : bm : bO : bn : be : []
kwSMArr = bs : bm : bA : br : br : []
kwSMOneHead = bs : bm : bO : bn : be : bH : be : ba : bd : []
kwSMArrHead = bs : bm : bA : br : br : bH : be : ba : bd : []
kwSMAll = bs : bm : bA : bl : bl : []
kwSMPi = bs : bm : bP : bi : []
kwSMTrans = bs : bm : bT : br : ba : bn : bs : []

kwOpen, kwClosed, kwExplicit, kwImplicit :: List Binary
kwOpen = bo : bp : be : bn : []
kwClosed = bc : bl : bo : bs : be : bd : []
kwExplicit = be : bx : bp : bl : bi : bc : bi : bt : []
kwImplicit = bi : bm : bp : bl : bi : bc : bi : bt : []

kwReq, kwSpec, kwInf, kwInferred, kwDict :: List Binary
kwReq = br : be : bq : []
kwSpec = bs : bp : be : bc : []
kwInf = bi : bn : bf : []
kwInferred = bi : bn : bf : be : br : br : be : bd : []
kwDict = bd : bi : bc : bt : []

kwTarget, kwIntAdd, kwSolo, kwSoloTy, kwCaseSolo, kwSoloField, kwLiftedSoloRep :: List Binary
kwSolo = bs : bo : bl : bo : []
kwSoloTy = bS : bo : bl : bo : bHash : []
kwCaseSolo = bc : ba : bs : be : bS : bo : bl : bo : []
kwSoloField = bs : bo : bl : bo : bF : bi : be : bl : bd : []
kwLiftedSoloRep = bL : bi : bf : bt : be : bd : bS : bo : bl : bo : bR : be : bp : []
kwTarget = bt : ba : br : bg : be : bt : []
kwIntAdd = bi : bn : bt : bA : bd : bd : []

kwLitInt, kwLitNeg, kwLitChar, kwLitWord, kwLitFloat, kwLitDouble, kwLitBigNat, kwLitUnit :: List Binary
kwLitInt = bi : bn : bt : []
kwLitNeg = bn : be : bg : []
kwLitChar = bc : bh : ba : br : []
kwLitWord = bw : bo : br : bd : []
kwLitFloat = bf : bl : bo : ba : bt : []
kwLitDouble = bd : bo : bu : bb : bl : be : []
kwLitBigNat = bb : bi : bg : bn : ba : bt : []
kwLitUnit = bu : bn : bi : bt : []

kwLitAddr, kwLitInt8, kwLitNeg8, kwLitInt16, kwLitNeg16, kwLitInt32, kwLitNeg32, kwLitInt64, kwLitNeg64 :: List Binary
kwLitAddr = ba : bd : bd : br : []
kwLitInt8 = bi : bn : bt : b8 : []
kwLitNeg8 = bn : be : bg : b8 : []
kwLitInt16 = bi : bn : bt : b1 : b6 : []
kwLitNeg16 = bn : be : bg : b1 : b6 : []
kwLitInt32 = bi : bn : bt : b3 : b2 : []
kwLitNeg32 = bn : be : bg : b3 : b2 : []
kwLitInt64 = bi : bn : bt : b6 : b4 : []
kwLitNeg64 = bn : be : bg : b6 : b4 : []

kwLitWord8, kwLitWord16, kwLitWord32, kwLitWord64 :: List Binary
kwLitWord8 = bw : bo : br : bd : b8 : []
kwLitWord16 = bw : bo : br : bd : b1 : b6 : []
kwLitWord32 = bw : bo : br : bd : b3 : b2 : []
kwLitWord64 = bw : bo : br : bd : b6 : b4 : []

kwIntRep, kwWordRep, kwFloatRep, kwDoubleRep, kwBoxedUnliftedRep, kwZeroBitRep, kwAddrRep :: List Binary
kwIntRep = bI : bn : bt : bR : be : bp : []
kwWordRep = bW : bo : br : bd : bR : be : bp : []
kwFloatRep = bF : bl : bo : ba : bt : bR : be : bp : []
kwDoubleRep = bD : bo : bu : bb : bl : be : bR : be : bp : []
kwBoxedUnliftedRep = bB : bo : bx : be : bd : bU : bn : bl : bi : bf : bt : be : bd : bR : be : bp : []
kwZeroBitRep = bZ : be : br : bo : bB : bi : bt : bR : be : bp : []
kwAddrRep = bA : bd : bd : br : bR : be : bp : []

kwInt8Rep, kwInt16Rep, kwInt32Rep, kwInt64Rep, kwWord8Rep, kwWord16Rep, kwWord32Rep, kwWord64Rep :: List Binary
kwInt8Rep = bI : bn : bt : b8 : bR : be : bp : []
kwInt16Rep = bI : bn : bt : b1 : b6 : bR : be : bp : []
kwInt32Rep = bI : bn : bt : b3 : b2 : bR : be : bp : []
kwInt64Rep = bI : bn : bt : b6 : b4 : bR : be : bp : []
kwWord8Rep = bW : bo : br : bd : b8 : bR : be : bp : []
kwWord16Rep = bW : bo : br : bd : b1 : b6 : bR : be : bp : []
kwWord32Rep = bW : bo : br : bd : b3 : b2 : bR : be : bp : []
kwWord64Rep = bW : bo : br : bd : b6 : b4 : bR : be : bp : []

kwSORT, kwTYPE, kwCONSTRAINT, kwKSort, kwKTyHead, kwLevity, kwLifted, kwUnlifted :: List Binary
kwSORT = bS : bO : bR : bT : []
kwTYPE = bT : bY : bP : bE : []
kwCONSTRAINT = bC : bO : bN : bS : bT : bR : bA : bI : bN : bT : []
kwKSort = bK : bS : bo : br : bt : []
kwKTyHead = bK : bT : by : bH : be : ba : bd : []
kwLevity = bL : be : bv : bi : bt : by : []
kwLifted = bL : bi : bf : bt : be : bd : []
kwUnlifted = bU : bn : bl : bi : bf : bt : be : bd : []

kwRuntimeRep, kwBoxedRep, kwTupleRep, kwSumRep, kwStateHash, kwUTupleHash, kwUSumHash, kwArrHead :: List Binary
kwRuntimeRep = bR : bu : bn : bt : bi : bm : be : bR : be : bp : []
kwBoxedRep = bB : bo : bx : be : bd : bR : be : bp : []
kwTupleRep = bT : bu : bp : bl : be : bR : be : bp : []
kwSumRep = bS : bu : bm : bR : be : bp : []
kwStateHash = bS : bt : ba : bt : be : bHash : []
kwUTupleHash = bU : bT : bu : bp : bl : be : bHash : []
kwUSumHash = bU : bS : bu : bm : bHash : []
kwArrHead = bA : br : br : bH : be : ba : bd : []

kwTypeHeadCo, kwConstraintHeadCo, kwTypeHeadRepCo, kwRepBoxedCo, kwRepBoxedLevCo :: List Binary
kwTypeHeadCo = bt : by : bp : be : bH : be : ba : bd : []
kwConstraintHeadCo = bc : bo : bn : bs : bt : br : ba : bi : bn : bt : bH : be : ba : bd : []
kwTypeHeadRepCo = bt : by : bp : be : bH : be : ba : bd : bR : be : bp : []
kwRepBoxedCo = br : be : bp : bB : bo : bx : be : bd : []
kwRepBoxedLevCo = br : be : bp : bB : bo : bx : be : bd : bL : be : bv : []

kwRepTupleCo, kwRepTupleNthCo, kwRepSumCo, kwRepSumNthCo, kwStatePrimCo, kwStatePrimDomCo :: List Binary
kwRepTupleCo = br : be : bp : bT : bu : bp : bl : be : []
kwRepTupleNthCo = br : be : bp : bT : bu : bp : bl : be : bN : bt : bh : []
kwRepSumCo = br : be : bp : bS : bu : bm : []
kwRepSumNthCo = br : be : bp : bS : bu : bm : bN : bt : bh : []
kwStatePrimCo = bs : bt : ba : bt : be : bP : br : bi : bm : []
kwStatePrimDomCo = bs : bt : ba : bt : be : bP : br : bi : bm : bD : bo : bm : []

kwUTupleCo, kwUTupleRepNthCo, kwUTupleElemNthCo, kwUSumCo, kwUSumRepNthCo, kwUSumElemNthCo :: List Binary
kwUTupleCo = bu : bt : bu : bp : bl : be : bC : bo : []
kwUTupleRepNthCo = bu : bt : bu : bp : bl : be : bR : be : bp : bN : bt : bh : []
kwUTupleElemNthCo = bu : bt : bu : bp : bl : be : bE : bl : be : bm : bN : bt : bh : []
kwUSumCo = bu : bs : bu : bm : bC : bo : []
kwUSumRepNthCo = bu : bs : bu : bm : bR : be : bp : bN : bt : bh : []
kwUSumElemNthCo = bu : bs : bu : bm : bE : bl : be : bm : bN : bt : bh : []

kwUTupleRCo, kwUTupleElemRCo, kwUSumRCo, kwUSumElemRCo :: List Binary
kwUTupleRCo = bu : bt : bu : bp : bl : be : bR : bC : bo : []
kwUTupleElemRCo = bu : bt : bu : bp : bl : be : bE : bl : be : bm : bR : bC : bo : []
kwUSumRCo = bu : bs : bu : bm : bR : bC : bo : []
kwUSumElemRCo = bu : bs : bu : bm : bE : bl : be : bm : bR : bC : bo : []

kwPrimOp1, kwPrimOp2, kwUTuple, kwCaseUTuple, kwUSum, kwCaseUSum :: List Binary
kwPrimOp1 = bp : br : bi : bm : bo : bp : b1 : []
kwPrimOp2 = bp : br : bi : bm : bo : bp : b2 : []
kwUTuple = bu : bt : bu : bp : bl : be : []
kwCaseUTuple = bc : ba : bs : be : bU : bT : bu : bp : bl : be : []
kwUSum = bu : bs : bu : bm : []
kwCaseUSum = bc : ba : bs : be : bU : bS : bu : bm : []

kwOpAdd, kwOpSub, kwOpMul, kwOpAnd, kwOpOr, kwOpXor :: List Binary
kwOpAdd = ba : bd : bd : []
kwOpSub = bs : bu : bb : []
kwOpMul = bm : bu : bl : []
kwOpAnd = ba : bn : bd : []
kwOpOr = bo : br : []
kwOpXor = bx : bo : br : []

kwOpEq, kwOpNe, kwOpLt, kwOpLe, kwOpGt, kwOpGe :: List Binary
kwOpEq = be : bq : []
kwOpNe = bn : be : []
kwOpLt = bl : bt : []
kwOpLe = bl : be : []
kwOpGt = bg : bt : []
kwOpGe = bg : be : []

kwOpIntNeg, kwOpWordNot, kwOpInt2Word, kwOpWord2Int, kwOpOrd :: List Binary
kwOpIntNeg = bi : bn : bt : bN : be : bg : []
kwOpWordNot = bw : bo : br : bd : bN : bo : bt : []
kwOpInt2Word = bi : bn : bt : b2 : bW : bo : br : bd : []
kwOpWord2Int = bw : bo : br : bd : b2 : bI : bn : bt : []
kwOpOrd = bo : br : bd : []

kwOpIntSNeg, kwOpIntToIntS, kwOpIntSToInt, kwOpIntSToWordS :: List Binary
kwOpIntSNeg = bi : bn : bt : bS : bN : be : bg : []
kwOpIntToIntS = bi : bn : bt : bT : bo : bI : bn : bt : bS : []
kwOpIntSToInt = bi : bn : bt : bS : bT : bo : bI : bn : bt : []
kwOpIntSToWordS = bi : bn : bt : bS : bT : bo : bW : bo : br : bd : bS : []

kwOpWordSNot, kwOpWordToWordS, kwOpWordSToWord, kwOpWordSToIntS :: List Binary
kwOpWordSNot = bw : bo : br : bd : bS : bN : bo : bt : []
kwOpWordToWordS = bw : bo : br : bd : bT : bo : bW : bo : br : bd : bS : []
kwOpWordSToWord = bw : bo : br : bd : bS : bT : bo : bW : bo : br : bd : []
kwOpWordSToIntS = bw : bo : br : bd : bS : bT : bo : bI : bn : bt : bS : []

kwOpFloatToWord32, kwOpWord32ToFloat, kwOpDoubleToWord64, kwOpWord64ToDouble :: List Binary
kwOpFloatToWord32 = bf : bl : bo : ba : bt : bT : bo : bW : bo : br : bd : b3 : b2 : []
kwOpWord32ToFloat = bw : bo : br : bd : b3 : b2 : bT : bo : bF : bl : bo : ba : bt : []
kwOpDoubleToWord64 = bd : bo : bu : bb : bl : be : bT : bo : bW : bo : br : bd : b6 : b4 : []
kwOpWord64ToDouble = bw : bo : br : bd : b6 : b4 : bT : bo : bD : bo : bu : bb : bl : be : []

kwOpIntArith, kwOpIntCmp, kwOpWordArith, kwOpWordBit, kwOpWordCmp :: List Binary
kwOpIntArith = bi : bn : bt : bA : br : bi : bt : bh : []
kwOpIntCmp = bi : bn : bt : bC : bm : bp : []
kwOpWordArith = bw : bo : br : bd : bA : br : bi : bt : bh : []
kwOpWordBit = bw : bo : br : bd : bB : bi : bt : []
kwOpWordCmp = bw : bo : br : bd : bC : bm : bp : []

kwOpIntSArith, kwOpIntSCmp, kwOpWordSArith, kwOpWordSBit, kwOpWordSCmp :: List Binary
kwOpIntSArith = bi : bn : bt : bS : bA : br : bi : bt : bh : []
kwOpIntSCmp = bi : bn : bt : bS : bC : bm : bp : []
kwOpWordSArith = bw : bo : br : bd : bS : bA : br : bi : bt : bh : []
kwOpWordSBit = bw : bo : br : bd : bS : bB : bi : bt : []
kwOpWordSCmp = bw : bo : br : bd : bS : bC : bm : bp : []

kwOpCharCmp, kwOpAddrPlus, kwOpAddrMinus, kwOpAddrCmp, kwOpFloatCmp, kwOpDoubleCmp :: List Binary
kwOpCharCmp = bc : bh : ba : br : bC : bm : bp : []
kwOpAddrPlus = ba : bd : bd : br : bP : bl : bu : bs : []
kwOpAddrMinus = ba : bd : bd : br : bM : bi : bn : bu : bs : []
kwOpAddrCmp = ba : bd : bd : br : bC : bm : bp : []
kwOpFloatCmp = bf : bl : bo : ba : bt : bC : bm : bp : []
kwOpDoubleCmp = bd : bo : bu : bb : bl : be : bC : bm : bp : []

kwCodata :: List Binary
kwCodata = bc : bo : bd : ba : bt : ba : []

kwSize, kwExtSize, kwSize0, kwSizeUp, kwSizeMax, kwFin, kwInfty, kwSizeSubTy, kwDelayed, kwExtDelayed :: List Binary
kwSize = bS : bi : bz : be : []
kwExtSize = bE : bx : bt : bS : bi : bz : be : []
kwSize0 = bS : bi : bz : be : b0 : []
kwSizeUp = bS : bi : bz : be : bU : bp : []
kwSizeMax = bS : bi : bz : be : bM : ba : bx : []
kwFin = bF : bi : bn : []
kwInfty = bI : bn : bf : bt : by : []
kwSizeSubTy = bS : bi : bz : be : bS : bu : bb : bHash : []
kwDelayed = bD : be : bl : ba : by : be : bd : []
kwExtDelayed = bE : bx : bt : bD : be : bl : ba : by : be : bd : []

kwDelayHash, kwDelayExtHash, kwForceHash, kwCoerceSizeHash, kwCloseCoHash :: List Binary
kwDelayHash = bd : be : bl : ba : by : bHash : []
kwDelayExtHash = bd : be : bl : ba : by : bE : bx : bt : bHash : []
kwForceHash = bf : bo : br : bc : be : bHash : []
kwCoerceSizeHash = bc : bo : be : br : bc : be : bS : bi : bz : be : bHash : []
kwCloseCoHash = bc : bl : bo : bs : be : bC : bo : bHash : []

kwSizeUpCo, kwSizeUpDomCo, kwSizeMaxCo, kwSizeFinCo, kwSizeFinDomCo :: List Binary
kwSizeUpCo = bs : bi : bz : be : bU : bp : bC : bo : []
kwSizeUpDomCo = bs : bi : bz : be : bU : bp : bD : bo : bm : bC : bo : []
kwSizeMaxCo = bs : bi : bz : be : bM : ba : bx : bC : bo : []
kwSizeFinCo = bs : bi : bz : be : bF : bi : bn : bC : bo : []
kwSizeFinDomCo = bs : bi : bz : be : bF : bi : bn : bD : bo : bm : bC : bo : []

kwSizeLtCo, kwSizeExtLtCo, kwSizeLeCo, kwSizeExtLeCo, kwSizeOrdLCo, kwSizeOrdRCo :: List Binary
kwSizeLtCo = bs : bi : bz : be : bL : bt : bC : bo : []
kwSizeExtLtCo = bs : bi : bz : be : bE : bx : bt : bL : bt : bC : bo : []
kwSizeLeCo = bs : bi : bz : be : bL : be : bC : bo : []
kwSizeExtLeCo = bs : bi : bz : be : bE : bx : bt : bL : be : bC : bo : []
kwSizeOrdLCo = bs : bi : bz : be : bO : br : bd : bL : bC : bo : []
kwSizeOrdRCo = bs : bi : bz : be : bO : br : bd : bR : bC : bo : []

kwSizeSubCo, kwSizeSubLCo, kwSizeSubRCo, kwDelayedCo, kwExtDelayedCo, kwDelayedSizeCo, kwDelayedFnCo :: List Binary
kwSizeSubCo = bs : bi : bz : be : bS : bu : bb : bC : bo : []
kwSizeSubLCo = bs : bi : bz : be : bS : bu : bb : bL : bC : bo : []
kwSizeSubRCo = bs : bi : bz : be : bS : bu : bb : bR : bC : bo : []
kwDelayedCo = bd : be : bl : ba : by : be : bd : bC : bo : []
kwExtDelayedCo = be : bx : bt : bD : be : bl : ba : by : be : bd : bC : bo : []
kwDelayedSizeCo = bd : be : bl : ba : by : be : bd : bS : bi : bz : be : bC : bo : []
kwDelayedFnCo = bd : be : bl : ba : by : be : bd : bF : bn : bC : bo : []

kwSizeArrCo, kwSizeArrDomCo, kwSizeArrCodCo, kwSizeArr, kwSizeArrCod, kwSizeOrd, kwSizeSub :: List Binary
kwSizeArrCo = bs : bi : bz : be : bA : br : br : bC : bo : []
kwSizeArrDomCo = bs : bi : bz : be : bA : br : br : bD : bo : bm : bC : bo : []
kwSizeArrCodCo = bs : bi : bz : be : bA : br : br : bC : bo : bd : bC : bo : []
kwSizeArr = bs : bi : bz : be : bA : br : br : []
kwSizeArrCod = bs : bi : bz : be : bA : br : br : bC : bo : bd : []
kwSizeOrd = bs : bi : bz : be : bO : br : bd : []
kwSizeSub = bs : bi : bz : be : bS : bu : bb : []

kwOrdCast, kwReflLe, kwExtReflLe, kwZeroLe, kwUpLt, kwTransLe, kwExtTransLe, kwTransLt, kwExtTransLt :: List Binary
kwOrdCast = bo : br : bd : bC : ba : bs : bt : []
kwReflLe = br : be : bf : bl : bL : be : []
kwExtReflLe = be : bx : bt : bR : be : bf : bl : bL : be : []
kwZeroLe = bz : be : br : bo : bL : be : []
kwUpLt = bu : bp : bL : bt : []
kwTransLe = bt : br : ba : bn : bs : bL : be : []
kwExtTransLe = be : bx : bt : bT : br : ba : bn : bs : bL : be : []
kwTransLt = bt : br : ba : bn : bs : bL : bt : []
kwExtTransLt = be : bx : bt : bT : br : ba : bn : bs : bL : bt : []

kwTransLtLe, kwExtTransLtLe, kwTransLeLt, kwExtTransLeLt, kwLtToLe, kwUpMonoLe, kwUpMonoLt, kwLtUp, kwUpLe :: List Binary
kwTransLtLe = bt : br : ba : bn : bs : bL : bt : bL : be : []
kwExtTransLtLe = be : bx : bt : bT : br : ba : bn : bs : bL : bt : bL : be : []
kwTransLeLt = bt : br : ba : bn : bs : bL : be : bL : bt : []
kwExtTransLeLt = be : bx : bt : bT : br : ba : bn : bs : bL : be : bL : bt : []
kwLtToLe = bl : bt : bT : bo : bL : be : []
kwUpMonoLe = bu : bp : bM : bo : bn : bo : bL : be : []
kwUpMonoLt = bu : bp : bM : bo : bn : bo : bL : bt : []
kwLtUp = bl : bt : bU : bp : []
kwUpLe = bu : bp : bL : be : []

kwMaxL, kwMaxR, kwMaxLubLe, kwMaxLubLt, kwExtMaxLubLt, kwFinInf, kwLeInf, kwExtZeroLe :: List Binary
kwMaxL = bm : ba : bx : bL : []
kwMaxR = bm : ba : bx : bR : []
kwMaxLubLe = bm : ba : bx : bL : bu : bb : bL : be : []
kwMaxLubLt = bm : ba : bx : bL : bu : bb : bL : bt : []
kwExtMaxLubLt = be : bx : bt : bM : ba : bx : bL : bu : bb : bL : bt : []
kwFinInf = bf : bi : bn : bI : bn : bf : []
kwLeInf = bl : be : bI : bn : bf : []
kwExtZeroLe = be : bx : bt : bZ : be : br : bo : bL : be : []

kwFinMonoLe, kwFinUnpackLe, kwFinLt, kwFinUnpackLt, kwExtLtToLe, kwExtUpLe, kwExtLtToUpLe, kwExtMaxLubLe :: List Binary
kwFinMonoLe = bf : bi : bn : bM : bo : bn : bo : bL : be : []
kwFinUnpackLe = bf : bi : bn : bU : bn : bp : ba : bc : bk : bL : be : []
kwFinLt = bf : bi : bn : bL : bt : []
kwFinUnpackLt = bf : bi : bn : bU : bn : bp : ba : bc : bk : bL : bt : []
kwExtLtToLe = be : bx : bt : bL : bt : bT : bo : bL : be : []
kwExtUpLe = be : bx : bt : bU : bp : bL : be : []
kwExtLtToUpLe = be : bx : bt : bL : bt : bT : bo : bU : bp : bL : be : []
kwExtMaxLubLe = be : bx : bt : bM : ba : bx : bL : bu : bb : bL : be : []

kwSubCast, kwSubRefl, kwSubTrans, kwSubFun, kwSubDelay, kwSubDelayExt, kwSubCov, kwSubCovExt, kwSubContra, kwSubContraExt :: List Binary
kwSubCast = bs : bu : bb : bC : ba : bs : bt : []
kwSubRefl = bs : bu : bb : bR : be : bf : bl : []
kwSubTrans = bs : bu : bb : bT : br : ba : bn : bs : []
kwSubFun = bs : bu : bb : bF : bu : bn : []
kwSubDelay = bs : bu : bb : bD : be : bl : ba : by : []
kwSubDelayExt = bs : bu : bb : bD : be : bl : ba : by : bE : bx : bt : []
kwSubCov = bs : bu : bb : bC : bo : bv : []
kwSubCovExt = bs : bu : bb : bC : bo : bv : bE : bx : bt : []
kwSubContra = bs : bu : bb : bC : bo : bn : bt : br : ba : []
kwSubContraExt = bs : bu : bb : bC : bo : bn : bt : br : ba : bE : bx : bt : []

kwFresh, kwClose, kwCctCon, kwCctDelay, kwCctArr :: List Binary
kwFresh = bf : br : be : bs : bh : []
kwClose = bc : bl : bo : bs : be : []
kwCctCon = bc : bc : bt : bC : bo : bn : []
kwCctDelay = bc : bc : bt : bD : be : bl : ba : by : []
kwCctArr = bc : bc : bt : bA : br : br : []

-- | Default nominal equation name @eq_<name>@ when @[eq]@ is omitted on @fun@ / @transparent@.
defaultEqName :: Name -> Name
defaultEqName (MkName bs) = MkName (be : bq : bUnder : bs)

--------------------------------------------------------------------------------
-- Fuel-indexed recursive-descent parser (100% total, single fuel-decreasing SCC)
--------------------------------------------------------------------------------

-- | Successful parse of a value together with the remaining token stream.
data Step a = MkStep a (List Token)

lenTokens :: List Token -> Nat
lenTokens [] = Zero
lenTokens (_ : ts) = Succ (lenTokens ts)

mul8 :: Nat -> Nat
mul8 n =
    let n2 = addNatP n n
        n4 = addNatP n2 n2
     in addNatP n4 n4

expectTok :: Token -> List Token -> ParseResult (List Token)
expectTok want [] = ParseErr ErrUnexpectedEof
expectTok want (t : ts) = case sameTok want t of
    True -> ParseOk ts
    False -> ParseErr (ErrExpectedTok want)

sameTok :: Token -> Token -> Bool
sameTok TokLBrace TokLBrace = True
sameTok TokRBrace TokRBrace = True
sameTok TokLParen TokLParen = True
sameTok TokRParen TokRParen = True
sameTok TokLBrack TokLBrack = True
sameTok TokRBrack TokRBrack = True
sameTok TokSemi TokSemi = True
sameTok TokComma TokComma = True
sameTok TokDot TokDot = True
sameTok TokEq TokEq = True
sameTok TokColonColon TokColonColon = True
sameTok TokArrow TokArrow = True
sameTok TokArrowM TokArrowM = True
sameTok TokArrowFlag TokArrowFlag = True
sameTok TokFatArrow TokFatArrow = True
sameTok TokTilde TokTilde = True
sameTok TokTildeR TokTildeR = True
sameTok TokTildeLt TokTildeLt = True
sameTok TokTildeS TokTildeS = True
sameTok TokSizeLt TokSizeLt = True
sameTok TokSizeLtExt TokSizeLtExt = True
sameTok TokSizeLe TokSizeLe = True
sameTok TokSizeLeExt TokSizeLeExt = True
sameTok TokLam TokLam = True
sameTok TokTyLam TokTyLam = True
sameTok TokAt TokAt = True
sameTok TokPercent TokPercent = True
sameTok TokModeL TokModeL = True
sameTok TokModeP TokModeP = True
sameTok TokQuote TokQuote = True
sameTok TokCast TokCast = True
sameTok TokCastR TokCastR = True
sameTok TokCastK TokCastK = True
sameTok TokCastSM TokCastSM = True
sameTok TokCastSize TokCastSize = True
sameTok TokUnder TokUnder = True
sameTok TokKwData TokKwData = True
sameTok TokKwNewtype TokKwNewtype = True
sameTok TokKwFamily TokKwFamily = True
sameTok TokKwWhere TokKwWhere = True
sameTok TokKwDef TokKwDef = True
sameTok TokKwFun TokKwFun = True
sameTok TokKwTransparent TokKwTransparent = True
sameTok TokKwAssume TokKwAssume = True
sameTok TokKwMain TokKwMain = True
sameTok TokKwType TokKwType = True
sameTok TokKwUnboxed TokKwUnboxed = True
sameTok TokKwKTy TokKwKTy = True
sameTok TokKwKCoFun TokKwKCoFun = True
sameTok TokKwMatchability TokKwMatchability = True
sameTok TokKwMatchable TokKwMatchable = True
sameTok TokKwUnmatchable TokKwUnmatchable = True
sameTok TokKwMultiplicity TokKwMultiplicity = True
sameTok TokKwOne TokKwOne = True
sameTok TokKwMany TokKwMany = True
sameTok TokKwMultMul TokKwMultMul = True
sameTok TokKwSubMult TokKwSubMult = True
sameTok TokKwForall TokKwForall = True
sameTok TokKwForeach TokKwForeach = True
sameTok TokKwExists TokKwExists = True
sameTok TokKwFam TokKwFam = True
sameTok TokKwHidden TokKwHidden = True
sameTok TokKwTCApp TokKwTCApp = True
sameTok TokKwLit TokKwLit = True
sameTok TokKwCase TokKwCase = True
sameTok TokKwCaseR TokKwCaseR = True
sameTok TokKwCaseRaw TokKwCaseRaw = True
sameTok TokKwCaseRRaw TokKwCaseRRaw = True
sameTok TokKwCaseMatch TokKwCaseMatch = True
sameTok TokKwCaseLit TokKwCaseLit = True
sameTok TokKwReturning TokKwReturning = True
sameTok TokKwOf TokKwOf = True
sameTok TokKwLet TokKwLet = True
sameTok TokKwIn TokKwIn = True
sameTok TokKwFix TokKwFix = True
sameTok TokKwPack TokKwPack = True
sameTok TokKwUnpack TokKwUnpack = True
sameTok TokKwUnpackPack TokKwUnpackPack = True
sameTok TokKwUnpackCase TokKwUnpackCase = True
sameTok TokKwUnpackNested TokKwUnpackNested = True
sameTok TokKwPrivateField TokKwPrivateField = True
sameTok TokKwObservedCase TokKwObservedCase = True
sameTok TokKwObservedField TokKwObservedField = True
sameTok TokKwAbsurd TokKwAbsurd = True
sameTok TokKwCast TokKwCast = True
sameTok TokKwCastR TokKwCastR = True
sameTok TokKwWrap TokKwWrap = True
sameTok TokKwUnwrap TokKwUnwrap = True
sameTok (TokUpper a) (TokUpper b) = sameName a b
sameTok (TokLower a) (TokLower b) = sameName a b
sameTok (TokNum a) (TokNum b) = sameBin a b
sameTok (TokPrimTy a) (TokPrimTy b) = samePrimTy a b
sameTok _ _ = False

samePrimTy :: PrimTy -> PrimTy -> Bool
samePrimTy PInt PInt = True
samePrimTy PChar PChar = True
samePrimTy PWord PWord = True
samePrimTy PFloat PFloat = True
samePrimTy PDouble PDouble = True
samePrimTy PByteArray PByteArray = True
samePrimTy PUnit PUnit = True
samePrimTy PAddr PAddr = True
samePrimTy PInt8 PInt8 = True
samePrimTy PInt16 PInt16 = True
samePrimTy PInt32 PInt32 = True
samePrimTy PInt64 PInt64 = True
samePrimTy PWord8 PWord8 = True
samePrimTy PWord16 PWord16 = True
samePrimTy PWord32 PWord32 = True
samePrimTy PWord64 PWord64 = True
samePrimTy _ _ = False

eatOptionalSemi :: List Token -> List Token
eatOptionalSemi (TokSemi : ts) = ts
eatOptionalSemi ts = ts

parseLowerName :: List Token -> ParseResult (Step Name)
parseLowerName (TokLower nm : ts) = ParseOk (MkStep nm ts)
parseLowerName (t : _) = ParseErr (ErrUnexpectedTok t)
parseLowerName [] = ParseErr ErrUnexpectedEof

parseBinderName :: List Token -> ParseResult (Step Name)
parseBinderName (TokLower nm : ts) = ParseOk (MkStep nm ts)
parseBinderName (TokUnder : ts) = ParseOk (MkStep (MkName (bUnder : [])) ts)
parseBinderName (t : _) = ParseErr (ErrUnexpectedTok t)
parseBinderName [] = ParseErr ErrUnexpectedEof

parseMaybeBinder :: List Token -> ParseResult (Step (Maybe Name))
parseMaybeBinder (TokLower nm : ts) = ParseOk (MkStep (Just nm) ts)
parseMaybeBinder (TokUnder : ts) = ParseOk (MkStep Nothing ts)
parseMaybeBinder (t : _) = ParseErr (ErrUnexpectedTok t)
parseMaybeBinder [] = ParseErr ErrUnexpectedEof

parseUpperName :: List Token -> ParseResult (Step Name)
parseUpperName (TokUpper nm : ts) = ParseOk (MkStep nm ts)
parseUpperName (t : _) = ParseErr (ErrUnexpectedTok t)
parseUpperName [] = ParseErr ErrUnexpectedEof

parseUnliftedRep :: List Token -> ParseResult (Step UnliftedRep)
parseUnliftedRep (TokUpper nm : ts)
    | isKw kwIntRep nm = ParseOk (MkStep IntRep ts)
    | isKw kwWordRep nm = ParseOk (MkStep WordRep ts)
    | isKw kwFloatRep nm = ParseOk (MkStep FloatRep ts)
    | isKw kwDoubleRep nm = ParseOk (MkStep DoubleRep ts)
    | isKw kwBoxedUnliftedRep nm = ParseOk (MkStep BoxedUnliftedRep ts)
    | isKw kwZeroBitRep nm = ParseOk (MkStep ZeroBitRep ts)
    | isKw kwLiftedSoloRep nm = ParseOk (MkStep LiftedSoloRep ts)
    | isKw kwAddrRep nm = ParseOk (MkStep AddrRep ts)
    | isKw kwInt8Rep nm = ParseOk (MkStep Int8Rep ts)
    | isKw kwInt16Rep nm = ParseOk (MkStep Int16Rep ts)
    | isKw kwInt32Rep nm = ParseOk (MkStep Int32Rep ts)
    | isKw kwInt64Rep nm = ParseOk (MkStep Int64Rep ts)
    | isKw kwWord8Rep nm = ParseOk (MkStep Word8Rep ts)
    | isKw kwWord16Rep nm = ParseOk (MkStep Word16Rep ts)
    | isKw kwWord32Rep nm = ParseOk (MkStep Word32Rep ts)
    | isKw kwWord64Rep nm = ParseOk (MkStep Word64Rep ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokUpper nm))
parseUnliftedRep (t : _) = ParseErr (ErrUnexpectedTok t)
parseUnliftedRep [] = ParseErr ErrUnexpectedEof

parseRetVis :: List Token -> ParseResult (Step RetVis)
parseRetVis (TokLower nm : ts)
    | isKw kwReq nm = ParseOk (MkStep Required ts)
    | isKw kwSpec nm = ParseOk (MkStep Specified ts)
    | isKw kwInf nm = ParseOk (MkStep Inferred ts)
    | isKw kwInferred nm = ParseOk (MkStep Inferred ts)
    | isKw kwDict nm = ParseOk (MkStep Dictionary ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseRetVis (t : _) = ParseErr (ErrUnexpectedTok t)
parseRetVis [] = ParseErr ErrUnexpectedEof

parseExistsFlag :: List Token -> ParseResult (Step ExistsFlag)
parseExistsFlag (TokLower nm : ts)
    | isKw kwExplicit nm = ParseOk (MkStep ExplicitExists ts)
    | isKw kwImplicit nm = ParseOk (MkStep ImplicitExists ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseExistsFlag (t : _) = ParseErr (ErrUnexpectedTok t)
parseExistsFlag [] = ParseErr ErrUnexpectedEof

parseFamilyMode :: List Token -> ParseResult (Step FamilyMode)
parseFamilyMode (TokLower nm : ts)
    | isKw kwOpen nm = ParseOk (MkStep OpenEquations ts)
    | isKw kwClosed nm = ParseOk (MkStep ClosedEquations ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseFamilyMode (t : _) = ParseErr (ErrUnexpectedTok t)
parseFamilyMode [] = ParseErr ErrUnexpectedEof

-- | Read a machine width from the contextual target or operation syntax.
parseIntWidth :: List Token -> ParseResult (Step IntWidth)
parseIntWidth (TokNum n : ts) = case n of
    B2 (B1 (B1 (B1 (B1 BZero)))) -> ParseOk (MkStep Int32Bits ts)
    B2 (B1 (B1 (B1 (B1 (B1 BZero))))) -> ParseOk (MkStep Int64Bits ts)
    _ -> ParseErr (ErrBadIntWidth n)
parseIntWidth (t : _) = ParseErr (ErrUnexpectedTok t)
parseIntWidth [] = ParseErr ErrUnexpectedEof

-- | Read a fixed primitive bit width (8, 16, 32, or 64).
parseBitWidth :: List Token -> ParseResult (Step BitWidth)
parseBitWidth (TokNum n : ts) = case n of
    B2 (B1 (B1 BZero)) -> ParseOk (MkStep W8 ts)
    B2 (B1 (B1 (B1 BZero))) -> ParseOk (MkStep W16 ts)
    B2 (B1 (B1 (B1 (B1 BZero)))) -> ParseOk (MkStep W32 ts)
    B2 (B1 (B1 (B1 (B1 (B1 BZero))))) -> ParseOk (MkStep W64 ts)
    _ -> ParseErr (ErrBadIntWidth n)
parseBitWidth (t : _) = ParseErr (ErrUnexpectedTok t)
parseBitWidth [] = ParseErr ErrUnexpectedEof

parseArithOp :: List Token -> ParseResult (Step ArithOp)
parseArithOp (TokLower nm : ts)
    | isKw kwOpAdd nm = ParseOk (MkStep ArithAdd ts)
    | isKw kwOpSub nm = ParseOk (MkStep ArithSub ts)
    | isKw kwOpMul nm = ParseOk (MkStep ArithMul ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseArithOp (t : _) = ParseErr (ErrUnexpectedTok t)
parseArithOp [] = ParseErr ErrUnexpectedEof

parseBitOp :: List Token -> ParseResult (Step BitOp)
parseBitOp (TokLower nm : ts)
    | isKw kwOpAnd nm = ParseOk (MkStep BitAnd ts)
    | isKw kwOpOr nm = ParseOk (MkStep BitOr ts)
    | isKw kwOpXor nm = ParseOk (MkStep BitXor ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseBitOp (t : _) = ParseErr (ErrUnexpectedTok t)
parseBitOp [] = ParseErr ErrUnexpectedEof

parseCmpOp :: List Token -> ParseResult (Step CmpOp)
parseCmpOp (TokLower nm : ts)
    | isKw kwOpEq nm = ParseOk (MkStep CmpEq ts)
    | isKw kwOpNe nm = ParseOk (MkStep CmpNe ts)
    | isKw kwOpLt nm = ParseOk (MkStep CmpLt ts)
    | isKw kwOpLe nm = ParseOk (MkStep CmpLe ts)
    | isKw kwOpGt nm = ParseOk (MkStep CmpGt ts)
    | isKw kwOpGe nm = ParseOk (MkStep CmpGe ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseCmpOp (t : _) = ParseErr (ErrUnexpectedTok t)
parseCmpOp [] = ParseErr ErrUnexpectedEof

parsePrimOp1 :: List Token -> ParseResult (Step PrimOp1)
parsePrimOp1 (TokLower nm : ts)
    | isKw kwOpIntNeg nm = ParseOk (MkStep OpIntNeg ts)
    | isKw kwOpWordNot nm = ParseOk (MkStep OpWordNot ts)
    | isKw kwOpInt2Word nm = ParseOk (MkStep OpInt2Word ts)
    | isKw kwOpWord2Int nm = ParseOk (MkStep OpWord2Int ts)
    | isKw kwOpOrd nm = ParseOk (MkStep OpOrd ts)
    | isKw kwOpIntSNeg nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpIntSNeg w) ts1)
    | isKw kwOpIntToIntS nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpIntToIntS w) ts1)
    | isKw kwOpIntSToInt nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpIntSToInt w) ts1)
    | isKw kwOpIntSToWordS nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpIntSToWordS w) ts1)
    | isKw kwOpWordSNot nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpWordSNot w) ts1)
    | isKw kwOpWordToWordS nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpWordToWordS w) ts1)
    | isKw kwOpWordSToWord nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpWordSToWord w) ts1)
    | isKw kwOpWordSToIntS nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> ParseOk (MkStep (OpWordSToIntS w) ts1)
    | isKw kwOpFloatToWord32 nm = ParseOk (MkStep OpFloatToWord32 ts)
    | isKw kwOpWord32ToFloat nm = ParseOk (MkStep OpWord32ToFloat ts)
    | isKw kwOpDoubleToWord64 nm = ParseOk (MkStep OpDoubleToWord64 ts)
    | isKw kwOpWord64ToDouble nm = ParseOk (MkStep OpWord64ToDouble ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parsePrimOp1 (t : _) = ParseErr (ErrUnexpectedTok t)
parsePrimOp1 [] = ParseErr ErrUnexpectedEof

parsePrimOp2 :: List Token -> ParseResult (Step PrimOp2)
parsePrimOp2 (TokLower nm : ts)
    | isKw kwOpIntArith nm = case parseArithOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpIntArith o) ts1)
    | isKw kwOpIntCmp nm = case parseCmpOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpIntCmp o) ts1)
    | isKw kwOpWordArith nm = case parseArithOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpWordArith o) ts1)
    | isKw kwOpWordBit nm = case parseBitOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpWordBit o) ts1)
    | isKw kwOpWordCmp nm = case parseCmpOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpWordCmp o) ts1)
    | isKw kwOpIntSArith nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> case parseArithOp ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep o ts2) -> ParseOk (MkStep (OpIntSArith w o) ts2)
    | isKw kwOpIntSCmp nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> case parseCmpOp ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep o ts2) -> ParseOk (MkStep (OpIntSCmp w o) ts2)
    | isKw kwOpWordSArith nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> case parseArithOp ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep o ts2) -> ParseOk (MkStep (OpWordSArith w o) ts2)
    | isKw kwOpWordSBit nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> case parseBitOp ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep o ts2) -> ParseOk (MkStep (OpWordSBit w o) ts2)
    | isKw kwOpWordSCmp nm = case parseBitWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w ts1) -> case parseCmpOp ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep o ts2) -> ParseOk (MkStep (OpWordSCmp w o) ts2)
    | isKw kwOpCharCmp nm = case parseCmpOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpCharCmp o) ts1)
    | isKw kwOpAddrPlus nm = ParseOk (MkStep OpAddrPlus ts)
    | isKw kwOpAddrMinus nm = ParseOk (MkStep OpAddrMinus ts)
    | isKw kwOpAddrCmp nm = case parseCmpOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpAddrCmp o) ts1)
    | isKw kwOpFloatCmp nm = case parseCmpOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpFloatCmp o) ts1)
    | isKw kwOpDoubleCmp nm = case parseCmpOp ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep o ts1) -> ParseOk (MkStep (OpDoubleCmp o) ts1)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parsePrimOp2 (t : _) = ParseErr (ErrUnexpectedTok t)
parsePrimOp2 [] = ParseErr ErrUnexpectedEof

parsePrimLit :: List Token -> ParseResult (Step PrimLit)
parsePrimLit (TokKwLit : TokLower nm : ts)
    | isKw kwLitUnit nm = ParseOk (MkStep LUnit ts)
parsePrimLit (TokKwLit : TokLower nm : TokNum n : ts)
    | isKw kwLitInt nm = ParseOk (MkStep (LInt (Nonnegative n)) ts)
    | isKw kwLitNeg nm = case n of
        BZero -> ParseErr (ErrUnexpectedTok (TokNum BZero))
        _ -> ParseOk (MkStep (LInt (Negative (predBin n))) ts)
    | isKw kwLitChar nm = ParseOk (MkStep (LChar (CodePoint n)) ts)
    | isKw kwLitWord nm = ParseOk (MkStep (LWord n) ts)
    | isKw kwLitFloat nm = ParseOk (MkStep (LFloat (Bits32 n)) ts)
    | isKw kwLitDouble nm = ParseOk (MkStep (LDouble (Bits64 n)) ts)
    | isKw kwLitBigNat nm = ParseOk (MkStep (LBigNat n) ts)
    | isKw kwLitAddr nm = ParseOk (MkStep (LAddr n) ts)
    | isKw kwLitInt8 nm = ParseOk (MkStep (LInt8 (Nonnegative n)) ts)
    | isKw kwLitNeg8 nm = case n of
        BZero -> ParseErr (ErrUnexpectedTok (TokNum BZero))
        _ -> ParseOk (MkStep (LInt8 (Negative (predBin n))) ts)
    | isKw kwLitInt16 nm = ParseOk (MkStep (LInt16 (Nonnegative n)) ts)
    | isKw kwLitNeg16 nm = case n of
        BZero -> ParseErr (ErrUnexpectedTok (TokNum BZero))
        _ -> ParseOk (MkStep (LInt16 (Negative (predBin n))) ts)
    | isKw kwLitInt32 nm = ParseOk (MkStep (LInt32 (Nonnegative n)) ts)
    | isKw kwLitNeg32 nm = case n of
        BZero -> ParseErr (ErrUnexpectedTok (TokNum BZero))
        _ -> ParseOk (MkStep (LInt32 (Negative (predBin n))) ts)
    | isKw kwLitInt64 nm = ParseOk (MkStep (LInt64 (Nonnegative n)) ts)
    | isKw kwLitNeg64 nm = case n of
        BZero -> ParseErr (ErrUnexpectedTok (TokNum BZero))
        _ -> ParseOk (MkStep (LInt64 (Negative (predBin n))) ts)
    | isKw kwLitWord8 nm = ParseOk (MkStep (LWord8 n) ts)
    | isKw kwLitWord16 nm = ParseOk (MkStep (LWord16 n) ts)
    | isKw kwLitWord32 nm = ParseOk (MkStep (LWord32 n) ts)
    | isKw kwLitWord64 nm = ParseOk (MkStep (LWord64 n) ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parsePrimLit (t : _) = ParseErr (ErrUnexpectedTok t)
parsePrimLit [] = ParseErr ErrUnexpectedEof

-- | Check the head constructor name of a GADT constructor return type.
tyHeadCon :: STy -> Maybe Name
tyHeadCon (STCon nm) = Just nm
tyHeadCon (STApp f _) = tyHeadCon f
tyHeadCon _ = Nothing

-- | Test whether parenthesized tokens inside a kind begin with a kind-only form.
isKindParenPrefix :: List Token -> Bool
isKindParenPrefix (TokKwType : _) = True
isKindParenPrefix (TokKwUnboxed : _) = True
isKindParenPrefix (TokKwKTy : _) = True
isKindParenPrefix (TokKwKCoFun : _) = True
isKindParenPrefix (TokKwForeach : _) = True
isKindParenPrefix (TokUpper nm : _)
    | isKw kwTYPE nm = True
    | isKw kwCONSTRAINT nm = True
    | isKw kwKSort nm = True
    | isKw kwKTyHead nm = True
    | otherwise = False
isKindParenPrefix (TokLParen : ts) = isKindParenPrefix ts
isKindParenPrefix _ = False

-- | Test whether the next token can start an atomic type.
startsTyAtom :: List Token -> Bool
startsTyAtom (TokLower _ : _) = True
startsTyAtom (TokUpper _ : _) = True
startsTyAtom (TokPrimTy _ : _) = True
startsTyAtom (TokKwMatchability : _) = True
startsTyAtom (TokKwMultiplicity : _) = True
startsTyAtom (TokKwOne : _) = True
startsTyAtom (TokKwMany : _) = True
startsTyAtom (TokKwFam : _) = True
startsTyAtom (TokKwHidden : _) = True
startsTyAtom (TokKwTCApp : _) = True
startsTyAtom (TokQuote : _) = True
startsTyAtom (TokLBrack : _) = True
startsTyAtom (TokLParen : _) = True
startsTyAtom _ = False

-- | Test whether the next token can start an atomic expression.
startsExprAtom :: List Token -> Bool
startsExprAtom (TokLower _ : _) = True
startsExprAtom (TokUpper _ : _) = True
startsExprAtom (TokKwMatchable : _) = True
startsExprAtom (TokKwUnmatchable : _) = True
startsExprAtom (TokKwOne : _) = True
startsExprAtom (TokKwMany : _) = True
startsExprAtom (TokKwLit : _) = True
startsExprAtom (TokLParen : _) = True
startsExprAtom _ = False

-- | Test whether the next token can start an atomic coercion.
startsCoAtom :: List Token -> Bool
startsCoAtom (TokLower _ : _) = True
startsCoAtom (TokLParen : _) = True
startsCoAtom _ = False

--------------------------------------------------------------------------------
-- Mutual parser SCC (every recursive call strictly decrements fuel :: Nat)
--------------------------------------------------------------------------------

parseKind :: Nat -> List Token -> ParseResult (Step SKind)
parseKind Zero _ = ParseErr ErrParseFuel
parseKind (Succ f) (TokKwKCoFun : TokLParen : ts) =
    case parseMaybeBinder ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mnm ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep l ts3) -> case expectTok TokTilde ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep r ts5) -> case expectTok TokRParen ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokFatArrow ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseKind f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep k ts8) -> ParseOk (MkStep (SKCoFun mnm l r k) ts8)
parseKind (Succ f) (TokKwForeach : TokLBrack : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mf ts1) -> case expectTok TokRBrack ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokLParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseBinderName ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm ts4) -> case expectTok TokColonColon ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseKind f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k1 ts6) -> case expectTok TokRParen ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case expectTok TokArrow ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts8 -> case parseKind f ts8 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep k2 ts9) -> ParseOk (MkStep (SKFunTy mf nm k1 k2) ts9)
parseKind (Succ f) (TokKwForeach : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k1 ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokArrow ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseKind f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k2 ts5) -> ParseOk (MkStep (SKFun Matchable nm k1 k2) ts5)
parseKind (Succ f) (TokKwType : ts) = case ts of
    TokArrow : ts1 -> case parseKind f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k2 ts2) -> ParseOk (MkStep (sKArr SKType k2) ts2)
    _ -> ParseOk (MkStep SKType ts)
parseKind (Succ f) (TokKwUnboxed : ts) = case parseUnliftedRep ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep rep ts1) -> case ts1 of
        TokArrow : ts2 -> case parseKind f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKUnboxed rep) k2) ts3)
        _ -> ParseOk (MkStep (SKUnboxed rep) ts1)
parseKind (Succ f) (TokKwKTy : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case ts1 of
        TokArrow : ts2 -> case parseKind f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKTy t) k2) ts3)
        _ -> ParseOk (MkStep (SKTy t) ts1)
parseKind (Succ f) (TokUpper nm : ts)
    | isKw kwTYPE nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case ts1 of
            TokArrow : ts2 -> case parseKind f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKTypeHead SortType r) k2) ts3)
            _ -> ParseOk (MkStep (SKTypeHead SortType r) ts1)
    | isKw kwCONSTRAINT nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case ts1 of
            TokArrow : ts2 -> case parseKind f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKTypeHead SortConstraint r) k2) ts3)
            _ -> ParseOk (MkStep (SKTypeHead SortConstraint r) ts1)
    | isKw kwKSort nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep h ts1) -> case ts1 of
            TokArrow : ts2 -> case parseKind f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKSort h) k2) ts3)
            _ -> ParseOk (MkStep (SKSort h) ts1)
    | isKw kwKTyHead nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep h ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep a ts2) -> case ts2 of
                TokArrow : ts3 -> case parseKind f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep k2 ts4) -> ParseOk (MkStep (sKArr (SKTyHead h a) k2) ts4)
                _ -> ParseOk (MkStep (SKTyHead h a) ts2)
parseKind (Succ f) (TokLParen : ts) = case isKindParenPrefix ts of
    True -> case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k1 ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk (TokArrow : ts2) -> case parseKind f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr k1 k2) ts3)
            ParseOk ts2 -> ParseOk (MkStep k1 ts2)
    False -> case parseTyApp f (TokLParen : ts) of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> case ts1 of
            TokArrow : ts2 -> case parseKind f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKTy t) k2) ts3)
            _ -> ParseOk (MkStep (SKTy t) ts1)
parseKind (Succ f) ts = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case ts1 of
        TokArrow : ts2 -> case parseKind f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKTy t) k2) ts3)
        _ -> ParseOk (MkStep (SKTy t) ts1)

parseKindAtom :: Nat -> List Token -> ParseResult (Step SKind)
parseKindAtom Zero _ = ParseErr ErrParseFuel
parseKindAtom _ (TokKwType : ts) = ParseOk (MkStep SKType ts)
parseKindAtom _ (TokKwUnboxed : ts) = case parseUnliftedRep ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep rep ts1) -> ParseOk (MkStep (SKUnboxed rep) ts1)
parseKindAtom (Succ f) (TokKwKTy : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> ParseOk (MkStep (SKTy t) ts1)
parseKindAtom (Succ f) (TokUpper nm : ts)
    | isKw kwTYPE nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SKTypeHead SortType r) ts1)
    | isKw kwCONSTRAINT nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SKTypeHead SortConstraint r) ts1)
    | isKw kwKSort nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep h ts1) -> ParseOk (MkStep (SKSort h) ts1)
    | isKw kwKTyHead nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep h ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep a ts2) -> ParseOk (MkStep (SKTyHead h a) ts2)
parseKindAtom (Succ f) (TokLParen : ts) = case parseKind f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep k ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep k ts2)
parseKindAtom (Succ f) ts = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> ParseOk (MkStep (SKTy t) ts1)

parseMultAtom :: Nat -> List Token -> ParseResult (Step STy)
parseMultAtom Zero _ = ParseErr ErrParseFuel
parseMultAtom _ (TokNum (B1 BZero) : ts) = ParseOk (MkStep STMultOne ts)
parseMultAtom (Succ f) ts = parseTyAtom f ts

parseOptMult :: Nat -> List Token -> ParseResult (Step STy)
parseOptMult Zero _ = ParseErr ErrParseFuel
parseOptMult (Succ f) (TokPercent : ts) = parseMultAtom f ts
parseOptMult _ ts = ParseOk (MkStep STMultMany ts)

data EqKinds = MkEqKinds SKind SKind

parseOptEqKinds :: Nat -> List Token -> ParseResult (Step EqKinds)
parseOptEqKinds Zero _ = ParseErr ErrParseFuel
parseOptEqKinds (Succ f) (TokAt : ts) = case parseKindAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep k1 ts1) -> case expectTok TokAt ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseKindAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (MkEqKinds k1 k2) ts3)
parseOptEqKinds _ ts = ParseOk (MkStep (MkEqKinds SKType SKType) ts)

parseOptDelayFlag :: Nat -> List Token -> ParseResult (Step STy)
parseOptDelayFlag Zero _ = ParseErr ErrParseFuel
parseOptDelayFlag (Succ f) (TokAt : ts) = parseTyAtom f ts
parseOptDelayFlag _ ts = ParseOk (MkStep (STTm (SEMatch Matchable)) ts)

data OptMode
    = OptModeNone
    | OptModeSome TermMode

parseOptMode :: List Token -> Step OptMode
parseOptMode (TokModeL : ts) = MkStep (OptModeSome ModeL) ts
parseOptMode (TokModeP : ts) = MkStep (OptModeSome ModeP) ts
parseOptMode ts = MkStep OptModeNone ts

parseModeDefaultP :: List Token -> Step TermMode
parseModeDefaultP (TokModeL : ts) = MkStep ModeL ts
parseModeDefaultP (TokModeP : ts) = MkStep ModeP ts
parseModeDefaultP ts = MkStep ModeP ts

parseTy :: Nat -> List Token -> ParseResult (Step STy)
parseTy Zero _ = ParseErr ErrParseFuel
parseTy (Succ f) (TokKwForall : TokModeL : ts) = parseAllMode f ModeL ts
parseTy (Succ f) (TokKwForall : TokModeP : ts) = parseAllMode f ModeP ts
parseTy (Succ f) (TokKwForall : TokLBrack : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mf ts1) -> case expectTok TokRBrack ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokLParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseBinderName ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm ts4) -> case expectTok TokColonColon ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseKind f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k ts6) -> case expectTok TokRParen ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case expectTok TokDot ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts8 -> case parseTy f ts8 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep b ts9) -> ParseOk (MkStep (STAllFlag mf nm k b) ts9)
parseTy (Succ f) (TokKwForall : ts) = parseForallTy f ts
parseTy (Succ f) (TokKwForeach : TokModeL : ts) = parsePiMode f ModeL ts
parseTy (Succ f) (TokKwForeach : TokModeP : ts) = parsePiMode f ModeP ts
parseTy (Succ f) (TokKwForeach : TokLBrack : ts) =
    case parseRetVis ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vis ts0) -> case expectTok TokRBrack ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case expectTok TokLParen ts1 of
                ParseErr err -> ParseErr err
                ParseOk ts2 -> case parseBinderName ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm (TokPercent : ts3a)) -> case parseMultAtom f ts3a of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep mp ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case expectTok TokArrow ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts7 -> case parseTy f ts7 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep b ts8) -> ParseOk (MkStep (STPiMult vis mp nm a b) ts8)
                    ParseOk (MkStep nm ts3) -> case expectTok TokColonColon ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseTy f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk ts6 -> case expectTok TokArrow ts6 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts7 -> case parseTy f ts7 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep b ts8) -> ParseOk (MkStep (STPi vis nm a b) ts8)
parseTy (Succ f) (TokKwForeach : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm (TokPercent : ts0a)) -> case parseMultAtom f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (STPiMult Required mp nm a b) ts5)
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseTy f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokArrow ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseTy f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep b ts5) -> ParseOk (MkStep (STPi Required nm a b) ts5)
parseTy (Succ f) (TokKwForeach : TokLBrace : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm (TokPercent : ts0a)) -> case parseMultAtom f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRBrace ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (STPiMult Specified mp nm a b) ts5)
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseTy f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep a ts2) -> case expectTok TokRBrace ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokArrow ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseTy f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep b ts5) -> ParseOk (MkStep (STPi Specified nm a b) ts5)
parseTy (Succ f) (TokKwExists : TokLBrack : ts) =
    case parseExistsFlag ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep fl ts0) -> case expectTok TokRBrack ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case expectTok TokLParen ts1 of
                ParseErr err -> ParseErr err
                ParseOk ts2 -> case parseBinderName ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm ts3) -> case expectTok TokColonColon ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseKind f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k ts5) -> case expectTok TokRParen ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk ts6 -> case expectTok TokDot ts6 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts7 -> case parseTy f ts7 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep b ts8) -> ParseOk (MkStep (STExists fl nm k b) ts8)
parseTy (Succ f) (TokKwExists : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokDot ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseTy f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep b ts5) -> ParseOk (MkStep (STExists ExplicitExists nm k b) ts5)
parseTy (Succ f) (TokLParen : TokLower c : TokColonColon : ts) =
    parseCoArrAfterBinder f (Just c) ts
parseTy (Succ f) (TokLParen : TokUnder : TokColonColon : ts) =
    parseCoArrAfterBinder f Nothing ts
parseTy (Succ f) (TokLParen : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t1 (TokTilde : ts1)) -> case parseOptEqKinds f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep (MkEqKinds k1 k2) ts1a) -> case parseTy f ts1a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArr Nothing k1 k2 t1 t2 b) ts5)
    ParseOk (MkStep t1 (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArrR Nothing t1 t2 b) ts5)
    ParseOk (MkStep t1 (TokRParen : TokFatArrow : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep b ts2) -> ParseOk (MkStep (STSizeArr t1 b) ts2)
    ParseOk (MkStep t1 ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTyAppLoop f t1 ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tFull ts3) -> parseTyArrowTail f tFull ts3
parseTy (Succ f) ts = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> parseTyArrowTail f t ts1

parseAllMode :: Nat -> TermMode -> List Token -> ParseResult (Step STy)
parseAllMode Zero _ _ = ParseErr ErrParseFuel
parseAllMode (Succ f) tm (TokLBrack : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mf ts1) -> case expectTok TokRBrack ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokLParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseBinderName ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm ts4) -> case expectTok TokColonColon ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseKind f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k ts6) -> case expectTok TokRParen ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case expectTok TokDot ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts8 -> case parseTy f ts8 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep b ts9) -> ParseOk (MkStep (STAllMode tm mf nm k b) ts9)
parseAllMode (Succ f) tm ts = parseForallTyMode f tm ts

parseForallTyMode :: Nat -> TermMode -> List Token -> ParseResult (Step STy)
parseForallTyMode Zero _ _ = ParseErr ErrParseFuel
parseForallTyMode (Succ f) tm (TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (TokDot : ts3) -> case parseTy f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts4) -> ParseOk (MkStep (STAllMode tm (STTm (SEMatch Unmatchable)) nm k b) ts4)
                    ParseOk ts3 -> case parseForallTyMode f tm ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts4) -> ParseOk (MkStep (STAllMode tm (STTm (SEMatch Unmatchable)) nm k b) ts4)
parseForallTyMode _ _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseForallTyMode _ _ [] = ParseErr ErrUnexpectedEof

parsePiMode :: Nat -> TermMode -> List Token -> ParseResult (Step STy)
parsePiMode Zero _ _ = ParseErr ErrParseFuel
parsePiMode (Succ f) tm (TokLBrack : ts) =
    case parseRetVis ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vis ts0) -> case expectTok TokRBrack ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case expectTok TokLParen ts1 of
                ParseErr err -> ParseErr err
                ParseOk ts2 -> case parseBinderName ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm ts2b) -> case parseOptMult f ts2b of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep mp ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case expectTok TokArrow ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts7 -> case parseTy f ts7 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep b ts8) -> ParseOk (MkStep (STPiMode tm vis mp nm a b) ts8)
parsePiMode (Succ f) tm (TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (STPiMode tm Required mp nm a b) ts5)
parsePiMode (Succ f) tm (TokLBrace : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRBrace ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (STPiMode tm Specified mp nm a b) ts5)
parsePiMode _ _ (t : _) = ParseErr (ErrUnexpectedTok t)
parsePiMode _ _ [] = ParseErr ErrUnexpectedEof

parseForallTy :: Nat -> List Token -> ParseResult (Step STy)
parseForallTy Zero _ = ParseErr ErrParseFuel
parseForallTy (Succ f) (TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (TokDot : ts3) -> case parseTy f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts4) -> ParseOk (MkStep (STAll nm k b) ts4)
                    ParseOk ts3 -> case parseForallTy f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts4) -> ParseOk (MkStep (STAll nm k b) ts4)
parseForallTy _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseForallTy _ [] = ParseErr ErrUnexpectedEof

parseCoArrAfterBinder :: Nat -> Maybe Name -> List Token -> ParseResult (Step STy)
parseCoArrAfterBinder Zero _ _ = ParseErr ErrParseFuel
parseCoArrAfterBinder (Succ f) mnm ts = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep l (TokTilde : ts1)) -> case parseOptEqKinds f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep (MkEqKinds k1 k2) ts1a) -> case parseTy f ts1a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArr mnm k1 k2 l r b) ts5)
    ParseOk (MkStep l (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArrR mnm l r b) ts5)
    ParseOk (MkStep p (TokRParen : TokFatArrow : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep b ts2) -> ParseOk (MkStep (STSizeArr p b) ts2)
    ParseOk (MkStep _ (t : _)) -> ParseErr (ErrUnexpectedTok t)
    ParseOk (MkStep _ []) -> ParseErr ErrUnexpectedEof

parseModeArrowTail :: Nat -> TermMode -> STy -> STy -> List Token -> ParseResult (Step STy)
parseModeArrowTail Zero _ _ _ _ = ParseErr ErrParseFuel
parseModeArrowTail (Succ f) tm mp t (TokArrow : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep b ts1) -> ParseOk (MkStep (STArrMode tm (STTm (SEMatch Unmatchable)) mp t b) ts1)
parseModeArrowTail (Succ f) tm mp t (TokArrowM : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep b ts1) -> ParseOk (MkStep (STArrMode tm (STTm (SEMatch Matchable)) mp t b) ts1)
parseModeArrowTail (Succ f) tm mp t (TokArrowFlag : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep mf ts1) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep b ts2) -> ParseOk (MkStep (STArrMode tm mf mp t b) ts2)
parseModeArrowTail _ _ _ _ _ = ParseErr (ErrExpectedTok TokArrow)

parseTyArrowTail :: Nat -> STy -> List Token -> ParseResult (Step STy)
parseTyArrowTail Zero _ _ = ParseErr ErrParseFuel
parseTyArrowTail (Succ f) t (TokCastK : ts) = case parseKCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep kco ts1) -> parseTyArrowTail f (STCast t kco) ts1
parseTyArrowTail (Succ f) t (TokSizeLt : ts) = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> ParseOk (MkStep (STSizeLt SortSize t r) ts1)
parseTyArrowTail (Succ f) t (TokSizeLtExt : ts) = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> ParseOk (MkStep (STSizeLt SortExtSize t r) ts1)
parseTyArrowTail (Succ f) t (TokSizeLe : ts) = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> ParseOk (MkStep (STSizeLe SortSize t r) ts1)
parseTyArrowTail (Succ f) t (TokSizeLeExt : ts) = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> ParseOk (MkStep (STSizeLe SortExtSize t r) ts1)
parseTyArrowTail (Succ f) t (TokModeL : ts) = parseModeArrowTail f ModeL STMultMany t ts
parseTyArrowTail (Succ f) t (TokModeP : ts) = parseModeArrowTail f ModeP STMultMany t ts
parseTyArrowTail (Succ f) t (TokArrow : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep b ts1) -> ParseOk (MkStep (STArr t b) ts1)
parseTyArrowTail (Succ f) t (TokArrowM : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep b ts1) -> ParseOk (MkStep (STArrM t b) ts1)
parseTyArrowTail (Succ f) t (TokArrowFlag : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep mf ts1) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep b ts2) -> ParseOk (MkStep (STArrFlag mf t b) ts2)
parseTyArrowTail (Succ f) t (TokPercent : ts) = case parseMultAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep mp ts1) -> case ts1 of
        TokModeL : ts2 -> parseModeArrowTail f ModeL mp t ts2
        TokModeP : ts2 -> parseModeArrowTail f ModeP mp t ts2
        TokArrow : ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep b ts3) -> ParseOk (MkStep (STArrMult mp t b) ts3)
        TokArrowM : ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep b ts3) -> ParseOk (MkStep (STArrMode ModeP (STTm (SEMatch Matchable)) mp t b) ts3)
        TokArrowFlag : ts2 -> case parseTyAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts3) -> case parseTy f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep b ts4) -> ParseOk (MkStep (STArrFlagMult mf mp t b) ts4)
        _ -> ParseErr (ErrExpectedTok TokArrow)
parseTyArrowTail _ t ts = ParseOk (MkStep t ts)

parseTyApp :: Nat -> List Token -> ParseResult (Step STy)
parseTyApp Zero _ = ParseErr ErrParseFuel
parseTyApp (Succ f) (TokKwMultMul : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep p ts1) -> case parseTyAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep q ts2) -> ParseOk (MkStep (STMultMul p q) ts2)
parseTyApp (Succ f) (TokUpper nm : ts)
    | isKw kwSizeUp nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep i ts1) -> ParseOk (MkStep (STSizeUp i) ts1)
    | isKw kwSizeMax nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep i ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep j ts2) -> ParseOk (MkStep (STSizeMax i j) ts2)
    | isKw kwFin nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep i ts1) -> ParseOk (MkStep (STSizeFin i) ts1)
    | isKw kwSizeSubTy nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep b ts2) -> ParseOk (MkStep (STSizeSub a b) ts2)
    | isKw kwDelayed nm = case parseOptDelayFlag f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mf ts0) -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep i ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep fn ts2) -> ParseOk (MkStep (STDelayed SortSize mf i fn) ts2)
    | isKw kwExtDelayed nm = case parseOptDelayFlag f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mf ts0) -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep i ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep fn ts2) -> ParseOk (MkStep (STDelayed SortExtSize mf i fn) ts2)
    | isKw kwTYPE nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (STTypeHead SortType r) ts1)
    | isKw kwCONSTRAINT nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (STTypeHead SortConstraint r) ts1)
    | isKw kwBoxedRep nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep l ts1) -> ParseOk (MkStep (STRepBoxed l) ts1)
    | isKw kwTupleRep nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> ParseOk (MkStep (STRepTuple rs) ts1)
    | isKw kwSumRep nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> ParseOk (MkStep (STRepSum rs) ts1)
    | isKw kwStateHash nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep s ts1) -> ParseOk (MkStep (STStatePrim s) ts1)
    | isKw kwUTupleHash nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> case parseBraceTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep as ts2) -> ParseOk (MkStep (STUnboxedTuple rs as) ts2)
    | isKw kwUSumHash nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> case parseBraceTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep as ts2) -> ParseOk (MkStep (STUnboxedSum rs as) ts2)
    | isKw kwArrHead nm = case parseModeDefaultP ts of
        MkStep tm ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep mp ts2) -> case parseTyAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep h1 ts3) -> case parseTyAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep h2 ts4) -> case parseTyAtom f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep a ts5) -> case parseTyAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts6) -> ParseOk (MkStep (STArrHead tm mf mp h1 h2 a b) ts6)
parseTyApp (Succ f) (TokQuote : TokUpper cname : ts) =
    case parseLeadingAtTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tys ts1) -> case parseTyAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep fields ts2) -> ParseOk (MkStep (STPro cname tys fields) ts2)
parseTyApp (Succ f) (TokKwFam : TokUpper fname : ts) =
    case parseTyAtoms f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep args ts1) -> ParseOk (MkStep (STFam fname args) ts1)
parseTyApp (Succ f) ts = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep hd ts1) -> parseTyAppLoop f hd ts1

parseTyAppLoop :: Nat -> STy -> List Token -> ParseResult (Step STy)
parseTyAppLoop Zero _ _ = ParseErr ErrParseFuel
parseTyAppLoop (Succ f) acc ts = case startsTyAtom ts of
    False -> ParseOk (MkStep acc ts)
    True -> case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep arg ts1) -> parseTyAppLoop f (STApp acc arg) ts1

parseTyAtom :: Nat -> List Token -> ParseResult (Step STy)
parseTyAtom Zero _ = ParseErr ErrParseFuel
parseTyAtom _ (TokLower nm : ts) = ParseOk (MkStep (STVar nm) ts)
parseTyAtom (Succ f) (TokUpper nm : ts)
    | isKw kwSoloTy nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep field ts1) -> ParseOk (MkStep (STSolo field) ts1)
    | isKw kwSize nm = ParseOk (MkStep STSize ts)
    | isKw kwExtSize nm = ParseOk (MkStep STExtSize ts)
    | isKw kwSize0 nm = ParseOk (MkStep STSize0 ts)
    | isKw kwInfty nm = ParseOk (MkStep STSizeInfty ts)
    | isKw kwSORT nm = ParseOk (MkStep STSort ts)
    | isKw kwLevity nm = ParseOk (MkStep STLevity ts)
    | isKw kwLifted nm = ParseOk (MkStep (STLevVal LevLifted) ts)
    | isKw kwUnlifted nm = ParseOk (MkStep (STLevVal LevUnlifted) ts)
    | isKw kwRuntimeRep nm = ParseOk (MkStep STRuntimeRep ts)
    | isKw kwIntRep nm = ParseOk (MkStep (STRepScalar SIntRep) ts)
    | isKw kwWordRep nm = ParseOk (MkStep (STRepScalar SWordRep) ts)
    | isKw kwInt8Rep nm = ParseOk (MkStep (STRepScalar SInt8Rep) ts)
    | isKw kwInt16Rep nm = ParseOk (MkStep (STRepScalar SInt16Rep) ts)
    | isKw kwInt32Rep nm = ParseOk (MkStep (STRepScalar SInt32Rep) ts)
    | isKw kwInt64Rep nm = ParseOk (MkStep (STRepScalar SInt64Rep) ts)
    | isKw kwWord8Rep nm = ParseOk (MkStep (STRepScalar SWord8Rep) ts)
    | isKw kwWord16Rep nm = ParseOk (MkStep (STRepScalar SWord16Rep) ts)
    | isKw kwWord32Rep nm = ParseOk (MkStep (STRepScalar SWord32Rep) ts)
    | isKw kwWord64Rep nm = ParseOk (MkStep (STRepScalar SWord64Rep) ts)
    | isKw kwAddrRep nm = ParseOk (MkStep (STRepScalar SAddrRep) ts)
    | isKw kwFloatRep nm = ParseOk (MkStep (STRepScalar SFloatRep) ts)
    | isKw kwDoubleRep nm = ParseOk (MkStep (STRepScalar SDoubleRep) ts)
    | otherwise = ParseOk (MkStep (STCon nm) ts)
parseTyAtom _ (TokPrimTy p : ts) = ParseOk (MkStep (STPrim p) ts)
parseTyAtom _ (TokKwMatchability : ts) = ParseOk (MkStep STMatchability ts)
parseTyAtom _ (TokKwMultiplicity : ts) = ParseOk (MkStep STMultiplicity ts)
parseTyAtom _ (TokKwOne : ts) = ParseOk (MkStep STMultOne ts)
parseTyAtom _ (TokKwMany : ts) = ParseOk (MkStep STMultMany ts)
parseTyAtom _ (TokQuote : TokUpper cname : ts) = ParseOk (MkStep (STPro cname [] []) ts)
parseTyAtom _ (TokKwFam : TokUpper fname : ts) = ParseOk (MkStep (STFam fname []) ts)
parseTyAtom (Succ f) (TokKwHidden : ts) = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> ParseOk (MkStep (STHidden e) ts1)
parseTyAtom (Succ f) (TokKwTCApp : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fn ts1) -> case parseCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts2) -> ParseOk (MkStep (STCApp fn c) ts2)
parseTyAtom (Succ f) (TokLBrack : ts) = case parseExpr f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case expectTok TokRBrack ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep (STTm e) ts2)
parseTyAtom (Succ f) (TokLParen : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep t ts2)
parseTyAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseTyAtom _ [] = ParseErr ErrUnexpectedEof

parseLeadingAtTys :: Nat -> List Token -> ParseResult (Step (List STy))
parseLeadingAtTys Zero _ = ParseErr ErrParseFuel
parseLeadingAtTys (Succ f) (TokAt : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case parseLeadingAtTys f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep more ts2) -> ParseOk (MkStep (t : more) ts2)
parseLeadingAtTys _ ts = ParseOk (MkStep [] ts)

parseTyAtoms :: Nat -> List Token -> ParseResult (Step (List STy))
parseTyAtoms Zero _ = ParseErr ErrParseFuel
parseTyAtoms (Succ f) ts = case startsTyAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> case parseTyAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (t : more) ts2)

--------------------------------------------------------------------------------
-- Brace-delimited list helpers (inside the parser SCC)
--------------------------------------------------------------------------------

parseBraceTys :: Nat -> List Token -> ParseResult (Step (List STy))
parseBraceTys Zero _ = ParseErr ErrParseFuel
parseBraceTys (Succ f) (TokLBrace : ts) = parseBraceTysBody f ts
parseBraceTys _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseBraceTys _ [] = ParseErr ErrUnexpectedEof

parseBraceTysBody :: Nat -> List Token -> ParseResult (Step (List STy))
parseBraceTysBody Zero _ = ParseErr ErrParseFuel
parseBraceTysBody _ (TokRBrace : ts) = ParseOk (MkStep [] ts)
parseBraceTysBody (Succ f) ts = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case ts1 of
        TokRBrace : ts2 -> ParseOk (MkStep (t : []) ts2)
        TokSemi : ts2 -> case parseBraceTysBody f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (t : more) ts3)
        _ -> ParseErr (ErrExpectedTok TokSemi)

parseBraceCos :: Nat -> List Token -> ParseResult (Step (List SCo))
parseBraceCos Zero _ = ParseErr ErrParseFuel
parseBraceCos (Succ f) (TokLBrace : ts) = parseBraceCosBody f ts
parseBraceCos _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseBraceCos _ [] = ParseErr ErrUnexpectedEof

parseBraceCosBody :: Nat -> List Token -> ParseResult (Step (List SCo))
parseBraceCosBody Zero _ = ParseErr ErrParseFuel
parseBraceCosBody _ (TokRBrace : ts) = ParseOk (MkStep [] ts)
parseBraceCosBody (Succ f) ts = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case ts1 of
        TokRBrace : ts2 -> ParseOk (MkStep (c : []) ts2)
        TokSemi : ts2 -> case parseBraceCosBody f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (c : more) ts3)
        _ -> ParseErr (ErrExpectedTok TokSemi)

parseBraceRCos :: Nat -> List Token -> ParseResult (Step (List SRCo))
parseBraceRCos Zero _ = ParseErr ErrParseFuel
parseBraceRCos (Succ f) (TokLBrace : ts) = parseBraceRCosBody f ts
parseBraceRCos _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseBraceRCos _ [] = ParseErr ErrUnexpectedEof

parseBraceRCosBody :: Nat -> List Token -> ParseResult (Step (List SRCo))
parseBraceRCosBody Zero _ = ParseErr ErrParseFuel
parseBraceRCosBody _ (TokRBrace : ts) = ParseOk (MkStep [] ts)
parseBraceRCosBody (Succ f) ts = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case ts1 of
        TokRBrace : ts2 -> ParseOk (MkStep (r : []) ts2)
        TokSemi : ts2 -> case parseBraceRCosBody f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (r : more) ts3)
        _ -> ParseErr (ErrExpectedTok TokSemi)

parseOneRArg :: Nat -> List Token -> ParseResult (Step SRArg)
parseOneRArg Zero _ = ParseErr ErrParseFuel
parseOneRArg (Succ f) (TokLParen : TokLower nm : ts)
    | isKw kwNom nm = case parseCo f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> ParseOk (MkStep (SRANom c) ts2)
    | isKw kwRep nm = case parseRCo f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> ParseOk (MkStep (SRARep r) ts2)
    | isKw kwPhant nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t1 ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> ParseOk (MkStep (SRAPhant t1 t2) ts3)
    | isKw kwSizeOrd nm = case parseSizeOrdEv f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> ParseOk (MkStep (SRASizeOrd ev) ts2)
    | isKw kwSizeSub nm = case parseSizeSubEv f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> ParseOk (MkStep (SRASizeSub ev) ts2)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseOneRArg _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseOneRArg _ [] = ParseErr ErrUnexpectedEof

parseBraceRArgs :: Nat -> List Token -> ParseResult (Step (List SRArg))
parseBraceRArgs Zero _ = ParseErr ErrParseFuel
parseBraceRArgs (Succ f) (TokLBrace : ts) = parseBraceRArgsBody f ts
parseBraceRArgs _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseBraceRArgs _ [] = ParseErr ErrUnexpectedEof

parseBraceRArgsBody :: Nat -> List Token -> ParseResult (Step (List SRArg))
parseBraceRArgsBody Zero _ = ParseErr ErrParseFuel
parseBraceRArgsBody _ (TokRBrace : ts) = ParseOk (MkStep [] ts)
parseBraceRArgsBody (Succ f) ts = case parseOneRArg f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep a ts1) -> case ts1 of
        TokRBrace : ts2 -> ParseOk (MkStep (a : []) ts2)
        TokSemi : ts2 -> case parseBraceRArgsBody f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (a : more) ts3)
        _ -> ParseErr (ErrExpectedTok TokSemi)

parseBraceExprs :: Nat -> List Token -> ParseResult (Step (List SExpr))
parseBraceExprs Zero _ = ParseErr ErrParseFuel
parseBraceExprs (Succ f) (TokLBrace : ts) = parseBraceExprsBody f ts
parseBraceExprs _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseBraceExprs _ [] = ParseErr ErrUnexpectedEof

parseBraceExprsBody :: Nat -> List Token -> ParseResult (Step (List SExpr))
parseBraceExprsBody Zero _ = ParseErr ErrParseFuel
parseBraceExprsBody _ (TokRBrace : ts) = ParseOk (MkStep [] ts)
parseBraceExprsBody (Succ f) ts = case parseExpr f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case ts1 of
        TokRBrace : ts2 -> ParseOk (MkStep (e : []) ts2)
        TokSemi : ts2 -> case parseBraceExprsBody f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (e : more) ts3)
        _ -> ParseErr (ErrExpectedTok TokSemi)

--------------------------------------------------------------------------------
-- Coercion parsers (SKCo, SCo, and SRCo)
--------------------------------------------------------------------------------

parseKCoAtom :: Nat -> List Token -> ParseResult (Step SKCo)
parseKCoAtom Zero _ = ParseErr ErrParseFuel
parseKCoAtom (Succ f) (TokLParen : ts) = case parseKCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep kco ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep kco ts2)
parseKCoAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseKCoAtom _ [] = ParseErr ErrUnexpectedEof

parseKCo :: Nat -> List Token -> ParseResult (Step SKCo)
parseKCo Zero _ = ParseErr ErrParseFuel
parseKCo (Succ f) (TokLParen : ts) = case parseKCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep kco ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep kco ts2)
parseKCo (Succ f) (TokLower nm : ts)
    | isKw kwKRefl nm = case parseKindAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k ts1) -> ParseOk (MkStep (SKCoRefl k) ts1)
    | isKw kwKSym nm = case parseKCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep kco ts1) -> ParseOk (MkStep (SKCoSym kco) ts1)
    | isKw kwKTrans nm = case parseKCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k1 ts1) -> case parseKCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep k2 ts2) -> ParseOk (MkStep (SKCoTrans k1 k2) ts2)
    | isKw kwKTy nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SKCoTy c) ts1)
    | isKw kwKFun nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep cm ts0) -> case expectTok TokLParen ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep knm ts2) -> case expectTok TokColonColon ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case parseKCo f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep k1 ts4) -> case expectTok TokRParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseKCoAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep k2 ts6) -> ParseOk (MkStep (SKCoFunK cm knm k1 k2) ts6)
    | isKw kwKCoFun nm = case expectTok TokLParen ts of
        ParseErr err -> ParseErr err
        ParseOk ts1 -> case parseMaybeBinder ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mnm ts2) -> case expectTok TokColonColon ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseCo f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep c1 ts4) -> case expectTok TokTilde ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseCo f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep c2 ts6) -> case expectTok TokRParen ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseKCoAtom f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep kb ts8) -> ParseOk (MkStep (SKCoCoFun mnm c1 c2 kb) ts8)
    | isKw kwKAllDom nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rco ts1) -> ParseOk (MkStep (SKCoAllDom rco) ts1)
    | isKw kwKKind nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SKCoKind c) ts1)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseKCo _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseKCo _ [] = ParseErr ErrUnexpectedEof

parseCoAtom :: Nat -> List Token -> ParseResult (Step SCo)
parseCoAtom Zero _ = ParseErr ErrParseFuel
parseCoAtom (Succ f) (TokLParen : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep c ts2)
parseCoAtom _ (TokLower nm : ts) = ParseOk (MkStep (SCoVar nm) ts)
parseCoAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCoAtom _ [] = ParseErr ErrUnexpectedEof

parseCoAtoms :: Nat -> List Token -> ParseResult (Step (List SCo))
parseCoAtoms Zero _ = ParseErr ErrParseFuel
parseCoAtoms (Succ f) ts = case startsCoAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> case parseCoAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (c : more) ts2)

parseCo :: Nat -> List Token -> ParseResult (Step SCo)
parseCo Zero _ = ParseErr ErrParseFuel
parseCo (Succ f) (TokLParen : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep c ts2)
parseCo (Succ f) (TokKwFamily : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fnm ts1) -> case ts1 of
        TokNum idx : ts2 -> case parseBraceTys f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tys ts3) -> case parseBraceTys f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep lhs ts4) -> ParseOk (MkStep (SCoFamily fnm (binToNat idx) tys lhs) ts4)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
parseCo (Succ f) (TokKwExists : ts) = case parseExistsFlag ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fl ts1) -> case parseCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoExists fl c) ts2)
parseCo (Succ f) (TokLower nm : ts)
    | isKw kwVar nm = case parseLowerName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vnm ts1) -> ParseOk (MkStep (SCoVar vnm) ts1)
    | isKw kwRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SCoRefl t) ts1)
    | isKw kwSym nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSym c) ts1)
    | isKw kwTrans nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoTrans c1 c2) ts2)
    | isKw kwCon nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseCoAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cs ts2) -> ParseOk (MkStep (SCoCon dnm cs) ts2)
    | isKw kwFamilyCong nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep fnm ts1) -> case parseCoAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cs ts2) -> ParseOk (MkStep (SCoFamilyCong fnm cs) ts2)
    | isKw kwPro nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep cnm ts1) -> case parseLeadingAtTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tys ts2) -> case parseCoAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cs ts3) -> ParseOk (MkStep (SCoPro cnm tys cs) ts3)
    | isKw kwApp nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoApp c1 c2) ts2)
    | isKw kwCApp nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c0 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c1 ts2) -> case parseCoAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c2 ts3) -> ParseOk (MkStep (SCoCApp c0 c1 c2) ts3)
    | isKw kwAppL nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoAppL c) ts1)
    | isKw kwAppR nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoAppR c) ts1)
    | isKw kwNth nm = case ts of
        TokNum k : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoNth (binToNat k) c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwStep nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SCoStep e1 e2) ts2)
    | isKw kwCall nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep fn ts1) -> case parseCoAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cs ts2) -> ParseOk (MkStep (SCoCall fn cs) ts2)
    | isKw kwFunExt nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep d ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep left ts2) -> case parseTyAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep right ts3) -> case parseExprAtom f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep proof ts4) -> ParseOk (MkStep (SCoFunExt d left right proof) ts4)
    | isKw kwCaseCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep cr ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cs ts2) -> case parseBraceCos f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cks ts3) -> ParseOk (MkStep (SCoCase cr cs cks) ts3)
    | isKw kwCaseMultCo nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep q ts0) -> case parseCoAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cr ts1) -> case parseCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cs ts2) -> case parseBraceCos f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep cks ts3) -> ParseOk (MkStep (SCoCaseMult q cr cs cks) ts3)
    | isKw kwCaseRCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep ci ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ck1 ts2) -> case parseCoAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep ck2 ts3) -> case parseCoAtom f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep cr ts4) -> case parseCoAtom f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep cs ts5) -> case parseBraceCos f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep cks ts6) -> ParseOk (MkStep (SCoCaseR ci ck1 ck2 cr cs cks) ts6)
    | isKw kwCaseRMultCo nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep q ts0) -> case parseCoAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ci ts1) -> case parseCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep ck1 ts2) -> case parseCoAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep ck2 ts3) -> case parseCoAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep cr ts4) -> case parseCoAtom f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep cs ts5) -> case parseBraceCos f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep cks ts6) -> ParseOk (MkStep (SCoCaseRMult q ci ck1 ck2 cr cs cks) ts6)
    | isKw kwFieldR nm = case ts of
        TokNum j : TokNum k : ts1 -> case parseBraceTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep xs ts2) -> case parseBraceRArgs f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep kos ts3) -> case parseBraceExprs f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep es ts4) -> case parseRCoAtom f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep rco ts5) -> ParseOk (MkStep (SCoFieldR (binToNat j) (binToNat k) xs kos es rco) ts5)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwCoArrL nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rco ts1) -> ParseOk (MkStep (SCoCoArrL rco) ts1)
    | isKw kwCoArrR nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rco ts1) -> ParseOk (MkStep (SCoCoArrR rco) ts1)
    | isKw kwKindDom nm = case parseKCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep kco ts1) -> ParseOk (MkStep (SCoKindDom kco) ts1)
    | isKw kwMultMul nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoMultMul c1 c2) ts2)
    | isKw kwSelMult nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSelMult c) ts1)
    | isKw kwSelMultR nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SCoSelMultR r) ts1)
    | isKw kwUnfold nm = case parseLowerName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep fnm ts1) -> case parseExprAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep args ts2) -> ParseOk (MkStep (SCoUnfold fnm args) ts2)
    | isKw kwEval nm = case ts of
        TokNum k : ts1 -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts2) -> ParseOk (MkStep (SCoEval (binToNat k) e) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwArr nm = case parseOptMode ts of
        MkStep om ts0 -> case parseCoAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c2 ts2) -> case om of
                    OptModeNone -> ParseOk (MkStep (SCoArr c1 c2) ts2)
                    OptModeSome tm -> ParseOk (MkStep (SCoArrMode tm (STTm (SEMatch Unmatchable)) (SCoRefl STMultMany) c1 c2) ts2)
    | isKw kwArrFlag nm = case parseOptMode ts of
        MkStep om ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c1 ts2) -> case parseCoAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep c2 ts3) -> case om of
                        OptModeNone -> ParseOk (MkStep (SCoArrFlag mf c1 c2) ts3)
                        OptModeSome tm -> ParseOk (MkStep (SCoArrMode tm mf (SCoRefl STMultMany) c1 c2) ts3)
    | isKw kwArrMult nm = case parseOptMode ts of
        MkStep om ts0 -> case parseCoAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cpi ts1) -> case parseCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c1 ts2) -> case parseCoAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep c2 ts3) -> case om of
                        OptModeNone -> ParseOk (MkStep (SCoArrMult cpi c1 c2) ts3)
                        OptModeSome tm -> ParseOk (MkStep (SCoArrMode tm (STTm (SEMatch Unmatchable)) cpi c1 c2) ts3)
    | isKw kwArrFlagMult nm = case parseOptMode ts of
        MkStep om ts00 -> case parseTyAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts0) -> case parseCoAtom f ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cpi ts1) -> case parseCoAtom f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep c1 ts2) -> case parseCoAtom f ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep c2 ts3) -> case om of
                            OptModeNone -> ParseOk (MkStep (SCoArrFlagMult mf cpi c1 c2) ts3)
                            OptModeSome tm -> ParseOk (MkStep (SCoArrMode tm mf cpi c1 c2) ts3)
    | isKw kwAll nm = case parseOptMode ts of
        MkStep om ts0 -> case expectTok TokLParen ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case parseKind f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep k ts4) -> case expectTok TokRParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseCoAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep c ts6) -> case om of
                                    OptModeNone -> ParseOk (MkStep (SCoAll vnm k c) ts6)
                                    OptModeSome tm -> ParseOk (MkStep (SCoAllMode tm (STTm (SEMatch Unmatchable)) vnm k c) ts6)
    | isKw kwAllFlag nm = case parseOptMode ts of
        MkStep om ts00 -> case parseTyAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts0) -> case expectTok TokLParen ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseBinderName ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case parseKind f ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k ts4) -> case expectTok TokRParen ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk ts5 -> case parseCoAtom f ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep c ts6) -> case om of
                                        OptModeNone -> ParseOk (MkStep (SCoAllFlag mf vnm k c) ts6)
                                        OptModeSome tm -> ParseOk (MkStep (SCoAllMode tm mf vnm k c) ts6)
    | isKw kwAllD nm = case parseOptMode ts of
        MkStep om ts00 -> case parseCoAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cm ts0) -> case expectTok TokLParen ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseBinderName ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case parseKCo f ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep kco ts4) -> case expectTok TokRParen ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk ts5 -> case parseCoAtom f ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep c ts6) -> case om of
                                        OptModeNone -> ParseOk (MkStep (SCoAllD cm vnm kco c) ts6)
                                        OptModeSome tm -> ParseOk (MkStep (SCoAllDMode tm cm vnm kco c) ts6)
    | isKw kwPi nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts1) -> case expectTok TokLParen ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk ts2 -> case parseBinderName ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseCoAtom f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep c ts7) -> case om of
                                            OptModeNone -> ParseOk (MkStep (SCoPiVis vl vr vnm a c) ts7)
                                            OptModeSome tm -> ParseOk (MkStep (SCoPiMode tm vl vr STMultMany vnm a c) ts7)
    | isKw kwPiMult nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts0b) -> case parseTyAtom f ts0b of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep mp ts1) -> case expectTok TokLParen ts1 of
                        ParseErr err -> ParseErr err
                        ParseOk ts2 -> case parseBinderName ts2 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                                ParseErr err -> ParseErr err
                                ParseOk ts4 -> case parseTy f ts4 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts6 -> case parseCoAtom f ts6 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep c ts7) -> case om of
                                                OptModeNone -> ParseOk (MkStep (SCoPiMult vl vr mp vnm a c) ts7)
                                                OptModeSome tm -> ParseOk (MkStep (SCoPiMode tm vl vr mp vnm a c) ts7)
    | isKw kwPiD nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts1) -> case expectTok TokLParen ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk ts2 -> case parseBinderName ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseCo f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep c1 ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseCoAtom f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep c2 ts7) -> case om of
                                            OptModeNone -> ParseOk (MkStep (SCoPiDVis vl vr vnm c1 c2) ts7)
                                            OptModeSome tm -> ParseOk (MkStep (SCoPiDMode tm vl vr (SCoRefl STMultMany) vnm c1 c2) ts7)
    | isKw kwPiDMult nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts0b) -> case parseCoAtom f ts0b of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep cpi ts1) -> case expectTok TokLParen ts1 of
                        ParseErr err -> ParseErr err
                        ParseOk ts2 -> case parseBinderName ts2 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                                ParseErr err -> ParseErr err
                                ParseOk ts4 -> case parseCo f ts4 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep c1 ts5) -> case expectTok TokRParen ts5 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts6 -> case parseCoAtom f ts6 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep c2 ts7) -> case om of
                                                OptModeNone -> ParseOk (MkStep (SCoPiDMult vl vr cpi vnm c1 c2) ts7)
                                                OptModeSome tm -> ParseOk (MkStep (SCoPiDMode tm vl vr cpi vnm c1 c2) ts7)
    | isKw kwCoArr nm = case expectTok TokLParen ts of
        ParseErr err -> ParseErr err
        ParseOk ts1 -> case parseMaybeBinder ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mnm ts2) -> case expectTok TokColonColon ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseCo f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep c1 ts4) -> case expectTok TokTilde ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseCo f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep c2 ts6) -> case expectTok TokRParen ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseCoAtom f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep b ts8) -> ParseOk (MkStep (SCoCoArr mnm c1 c2 b) ts8)
    | isKw kwLamCo nm = case parseOptMode ts of
        MkStep om ts0 -> case expectTok TokLParen ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case parseCo f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep ca ts4) -> case expectTok TokRParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseCoAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep cb ts6) -> case om of
                                    OptModeNone -> ParseOk (MkStep (SCoLam vnm ca cb) ts6)
                                    OptModeSome tm -> ParseOk (MkStep (SCoLamMode tm STMultMany vnm ca cb) ts6)
    | isKw kwLamMultCo nm = case parseOptMode ts of
        MkStep om ts00 -> case parseTyAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokLParen ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseBinderName ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case parseCo f ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep ca ts4) -> case expectTok TokRParen ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk ts5 -> case parseCoAtom f ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep cb ts6) -> case om of
                                        OptModeNone -> ParseOk (MkStep (SCoLamMult mp vnm ca cb) ts6)
                                        OptModeSome tm -> ParseOk (MkStep (SCoLamMode tm mp vnm ca cb) ts6)
    | isKw kwLamRCo nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts1) -> case expectTok TokLParen ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk ts2 -> case parseBinderName ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseCo f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep ca ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseCoAtom f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep cb ts7) -> case om of
                                            OptModeNone -> ParseOk (MkStep (SCoLamR vl vr vnm ca cb) ts7)
                                            OptModeSome tm -> ParseOk (MkStep (SCoLamRMode tm vl vr STMultMany vnm ca cb) ts7)
    | isKw kwLamRMultCo nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts0b) -> case parseTyAtom f ts0b of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep mp ts1) -> case expectTok TokLParen ts1 of
                        ParseErr err -> ParseErr err
                        ParseOk ts2 -> case parseBinderName ts2 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                                ParseErr err -> ParseErr err
                                ParseOk ts4 -> case parseCo f ts4 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep ca ts5) -> case expectTok TokRParen ts5 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts6 -> case parseCoAtom f ts6 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep cb ts7) -> case om of
                                                OptModeNone -> ParseOk (MkStep (SCoLamRMult vl vr mp vnm ca cb) ts7)
                                                OptModeSome tm -> ParseOk (MkStep (SCoLamRMode tm vl vr mp vnm ca cb) ts7)
    | isKw kwTLamCo nm = case parseOptMode ts of
        MkStep om ts0 -> case expectTok TokLParen ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case parseKCo f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep kco ts4) -> case expectTok TokRParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseCoAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep cb ts6) -> case om of
                                    OptModeNone -> ParseOk (MkStep (SCoTLam vnm kco cb) ts6)
                                    OptModeSome tm -> ParseOk (MkStep (SCoTLamMode tm vnm kco cb) ts6)
    | isKw kwCoLamCo nm = case expectTok TokLParen ts of
        ParseErr err -> ParseErr err
        ParseOk ts1 -> case parseMaybeBinder ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mnm ts2) -> case expectTok TokColonColon ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseCo f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep c1 ts4) -> case expectTok TokTilde ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseCo f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep c2 ts6) -> case expectTok TokRParen ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseCoAtom f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep cb ts8) -> ParseOk (MkStep (SCoCoLam mnm c1 c2 cb) ts8)
    | isKw kwFixCo nm = case expectTok TokLParen ts of
        ParseErr err -> ParseErr err
        ParseOk ts1 -> case parseBinderName ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseCo f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep ca ts4) -> case expectTok TokRParen ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseCoAtom f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep cb ts6) -> ParseOk (MkStep (SCoFix vnm ca cb) ts6)
    | isKw kwLetCo nm = case expectTok TokLParen ts of
        ParseErr err -> ParseErr err
        ParseOk ts1 -> case parseBinderName ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseCo f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep ca ts4) -> case expectTok TokRParen ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseCoAtom f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep ce ts6) -> case parseCoAtom f ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep cb ts7) -> ParseOk (MkStep (SCoLet vnm ca ce cb) ts7)
    | isKw kwLetMultCo nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mp ts0) -> case expectTok TokLParen ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case parseCo f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep ca ts4) -> case expectTok TokRParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseCoAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep ce ts6) -> case parseCoAtom f ts6 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep cb ts7) -> ParseOk (MkStep (SCoLetMult mp vnm ca ce cb) ts7)
    | isKw kwAbsurdCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dr ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c1 ts2) -> case parseCoAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c2 ts3) -> ParseOk (MkStep (SCoAbsurd dr c1 c2) ts3)
    | isKw kwDom nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoDom c) ts1)
    | isKw kwCod nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoCod c) ts1)
    | isKw kwPiDom nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoPiDom c) ts1)
    | isKw kwInst nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoInst c1 c2) ts2)
    | isKw kwInstR nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoInstR c1 c2) ts2)
    | isKw kwCoInst nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> case parseCoAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c3 ts3) -> ParseOk (MkStep (SCoCoInst c1 c2 c3) ts3)
    | isKw kwGRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoGRefl t c) ts2)
    | isKw kwGReflFun nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> case parseKCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep kco ts2) -> ParseOk (MkStep (SCoGReflFun t kco) ts2)
    | isKw kwSizeUpCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeUp c) ts1)
    | isKw kwSizeUpDomCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeUpDom c) ts1)
    | isKw kwSizeMaxCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoSizeMax c1 c2) ts2)
    | isKw kwSizeFinCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeFin c) ts1)
    | isKw kwSizeFinDomCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeFinDom c) ts1)
    | isKw kwSizeLtCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoSizeLt SortSize c1 c2) ts2)
    | isKw kwSizeExtLtCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoSizeLt SortExtSize c1 c2) ts2)
    | isKw kwSizeLeCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoSizeLe SortSize c1 c2) ts2)
    | isKw kwSizeExtLeCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoSizeLe SortExtSize c1 c2) ts2)
    | isKw kwSizeOrdLCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeOrdL c) ts1)
    | isKw kwSizeOrdRCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeOrdR c) ts1)
    | isKw kwSizeSubCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoSizeSub c1 c2) ts2)
    | isKw kwSizeSubLCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeSubL c) ts1)
    | isKw kwSizeSubRCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeSubR c) ts1)
    | isKw kwDelayedCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoDelayed SortSize c1 c2) ts2)
    | isKw kwExtDelayedCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoDelayed SortExtSize c1 c2) ts2)
    | isKw kwDelayedSizeCo nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SCoDelayedSize r) ts1)
    | isKw kwDelayedFnCo nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SCoDelayedFn r) ts1)
    | isKw kwSizeArrCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoSizeArr c1 c2) ts2)
    | isKw kwSizeArrDomCo nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SCoSizeArrDom r) ts1)
    | isKw kwSizeArrCodCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSizeArrCod c) ts1)
    | isKw kwTypeHeadCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoTypeHead SortType c) ts1)
    | isKw kwConstraintHeadCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoTypeHead SortConstraint c) ts1)
    | isKw kwTypeHeadRepCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoTypeHeadRep c) ts1)
    | isKw kwRepBoxedCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoRepBoxed c) ts1)
    | isKw kwRepBoxedLevCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoRepBoxedLev c) ts1)
    | isKw kwRepTupleCo nm = case parseBraceCos f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep cs ts1) -> ParseOk (MkStep (SCoRepTuple cs) ts1)
    | isKw kwRepTupleNthCo nm = case ts of
        TokNum n : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoRepTupleNth (binToNat n) c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwRepSumCo nm = case parseBraceCos f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep cs ts1) -> ParseOk (MkStep (SCoRepSum cs) ts1)
    | isKw kwRepSumNthCo nm = case ts of
        TokNum n : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoRepSumNth (binToNat n) c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwStatePrimCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoStatePrim c) ts1)
    | isKw kwStatePrimDomCo nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoStatePrimDom c) ts1)
    | isKw kwUTupleCo nm = case parseBraceCos f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep crs ts1) -> case parseBraceCos f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cas ts2) -> ParseOk (MkStep (SCoUTuple crs cas) ts2)
    | isKw kwUTupleRepNthCo nm = case ts of
        TokNum n : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoUTupleRepNth (binToNat n) c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwUTupleElemNthCo nm = case ts of
        TokNum n : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoUTupleElemNth (binToNat n) c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwUSumCo nm = case parseBraceCos f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep crs ts1) -> case parseBraceCos f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cas ts2) -> ParseOk (MkStep (SCoUSum crs cas) ts2)
    | isKw kwUSumRepNthCo nm = case ts of
        TokNum n : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoUSumRepNth (binToNat n) c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwUSumElemNthCo nm = case ts of
        TokNum n : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoUSumElemNth (binToNat n) c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | otherwise = ParseOk (MkStep (SCoVar nm) ts)
parseCo _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCo _ [] = ParseErr ErrUnexpectedEof

parseRCoAtom :: Nat -> List Token -> ParseResult (Step SRCo)
parseRCoAtom Zero _ = ParseErr ErrParseFuel
parseRCoAtom (Succ f) (TokLParen : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep r ts2)
parseRCoAtom _ (TokLower nm : ts) = ParseOk (MkStep (SRCoVar nm) ts)
parseRCoAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseRCoAtom _ [] = ParseErr ErrUnexpectedEof

parseRArgAtoms :: Nat -> List Token -> ParseResult (Step (List SRArg))
parseRArgAtoms Zero _ = ParseErr ErrParseFuel
parseRArgAtoms (Succ f) (TokLParen : TokLower nm : ts)
    | isKw kwNom nm = case parseCo f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseRArgAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SRANom c : more) ts3)
    | isKw kwRep nm = case parseRCo f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseRArgAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SRARep r : more) ts3)
    | isKw kwPhant nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t1 ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseRArgAtoms f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts4) -> ParseOk (MkStep (SRAPhant t1 t2 : more) ts4)
    | isKw kwSizeOrd nm = case parseSizeOrdEv f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseRArgAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SRASizeOrd ev : more) ts3)
    | isKw kwSizeSub nm = case parseSizeSubEv f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseRArgAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SRASizeSub ev : more) ts3)
    | otherwise = ParseOk (MkStep [] (TokLParen : TokLower nm : ts))
parseRArgAtoms _ ts = ParseOk (MkStep [] ts)

parseRCo :: Nat -> List Token -> ParseResult (Step SRCo)
parseRCo Zero _ = ParseErr ErrParseFuel
parseRCo (Succ f) (TokLParen : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep r ts2)
parseRCo (Succ f) (TokKwExists : ts) = case parseExistsFlag ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fl ts1) -> case parseRCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> ParseOk (MkStep (SRCoExists fl r) ts2)
parseRCo (Succ f) (TokLower nm : ts)
    | isKw kwVar nm = case parseLowerName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vnm ts1) -> ParseOk (MkStep (SRCoVar vnm) ts1)
    | isKw kwRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SRCoRefl t) ts1)
    | isKw kwPackPush nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tl ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tr ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep e ts3) -> case parseRCoAtom f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep r ts4) -> ParseOk (MkStep (SRCoPackPush tl tr e r) ts4)
    | isKw kwReplay nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tl ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tr ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep e1 ts3) -> case parseExprAtom f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep e2 ts4) -> ParseOk (MkStep (SRCoReplay tl tr e1 e2) ts4)
    | isKw kwSym nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoSym r) ts1)
    | isKw kwTrans nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r1 ts1) -> case parseRCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r2 ts2) -> ParseOk (MkStep (SRCoTrans r1 r2) ts2)
    | isKw kwSub nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SRCoSub c) ts1)
    | isKw kwNew nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseLeadingAtTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tys ts2) -> ParseOk (MkStep (SRCoNew dnm tys) ts2)
    | isKw kwCon nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseRArgAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep rargs ts2) -> ParseOk (MkStep (SRCoCon dnm rargs) ts2)
    | isKw kwApp nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SRCoApp r c) ts2)
    | isKw kwArr nm = case parseOptMode ts of
        MkStep om ts0 -> case parseRCoAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r1 ts1) -> case parseRCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep r2 ts2) -> case om of
                    OptModeNone -> ParseOk (MkStep (SRCoArr r1 r2) ts2)
                    OptModeSome tm -> ParseOk (MkStep (SRCoArrMode tm (STTm (SEMatch Unmatchable)) (SCoRefl STMultMany) r1 r2) ts2)
    | isKw kwArrFlag nm = case parseOptMode ts of
        MkStep om ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseRCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep r1 ts2) -> case parseRCoAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep r2 ts3) -> case om of
                        OptModeNone -> ParseOk (MkStep (SRCoArrFlag mf r1 r2) ts3)
                        OptModeSome tm -> ParseOk (MkStep (SRCoArrMode tm mf (SCoRefl STMultMany) r1 r2) ts3)
    | isKw kwArrMult nm = case parseOptMode ts of
        MkStep om ts0 -> case parseCoAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cpi ts1) -> case parseRCoAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep r1 ts2) -> case parseRCoAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep r2 ts3) -> case om of
                        OptModeNone -> ParseOk (MkStep (SRCoArrMult cpi r1 r2) ts3)
                        OptModeSome tm -> ParseOk (MkStep (SRCoArrMode tm (STTm (SEMatch Unmatchable)) cpi r1 r2) ts3)
    | isKw kwArrFlagMult nm = case parseOptMode ts of
        MkStep om ts00 -> case parseTyAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts0) -> case parseCoAtom f ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cpi ts1) -> case parseRCoAtom f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep r1 ts2) -> case parseRCoAtom f ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep r2 ts3) -> case om of
                            OptModeNone -> ParseOk (MkStep (SRCoArrFlagMult mf cpi r1 r2) ts3)
                            OptModeSome tm -> ParseOk (MkStep (SRCoArrMode tm mf cpi r1 r2) ts3)
    | isKw kwAll nm = case parseOptMode ts of
        MkStep om ts0 -> case expectTok TokLParen ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case parseKind f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep k ts4) -> case expectTok TokRParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseRCoAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep r ts6) -> case om of
                                    OptModeNone -> ParseOk (MkStep (SRCoAll vnm k r) ts6)
                                    OptModeSome tm -> ParseOk (MkStep (SRCoAllMode tm (STTm (SEMatch Unmatchable)) vnm k r) ts6)
    | isKw kwAllFlag nm = case parseOptMode ts of
        MkStep om ts00 -> case parseTyAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts0) -> case expectTok TokLParen ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseBinderName ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case parseKind f ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k ts4) -> case expectTok TokRParen ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk ts5 -> case parseRCoAtom f ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep r ts6) -> case om of
                                        OptModeNone -> ParseOk (MkStep (SRCoAllFlag mf vnm k r) ts6)
                                        OptModeSome tm -> ParseOk (MkStep (SRCoAllMode tm mf vnm k r) ts6)
    | isKw kwAllD nm = case parseOptMode ts of
        MkStep om ts00 -> case parseCoAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cm ts0) -> case expectTok TokLParen ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseBinderName ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case parseKCo f ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep kco ts4) -> case expectTok TokRParen ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk ts5 -> case parseRCoAtom f ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep r ts6) -> case om of
                                        OptModeNone -> ParseOk (MkStep (SRCoAllD cm vnm kco r) ts6)
                                        OptModeSome tm -> ParseOk (MkStep (SRCoAllDMode tm cm vnm kco r) ts6)
    | isKw kwPi nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts1) -> case expectTok TokLParen ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk ts2 -> case parseBinderName ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseRCoAtom f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep r ts7) -> case om of
                                            OptModeNone -> ParseOk (MkStep (SRCoPiVis vl vr vnm a r) ts7)
                                            OptModeSome tm -> ParseOk (MkStep (SRCoPiMode tm vl vr STMultMany vnm a r) ts7)
    | isKw kwPiMult nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts0b) -> case parseTyAtom f ts0b of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep mp ts1) -> case expectTok TokLParen ts1 of
                        ParseErr err -> ParseErr err
                        ParseOk ts2 -> case parseBinderName ts2 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                                ParseErr err -> ParseErr err
                                ParseOk ts4 -> case parseTy f ts4 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts6 -> case parseRCoAtom f ts6 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep r ts7) -> case om of
                                                OptModeNone -> ParseOk (MkStep (SRCoPiMult vl vr mp vnm a r) ts7)
                                                OptModeSome tm -> ParseOk (MkStep (SRCoPiMode tm vl vr mp vnm a r) ts7)
    | isKw kwPiD nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts1) -> case expectTok TokLParen ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk ts2 -> case parseBinderName ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseCo f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep c ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseRCoAtom f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep r ts7) -> case om of
                                            OptModeNone -> ParseOk (MkStep (SRCoPiD vl vr vnm c r) ts7)
                                            OptModeSome tm -> ParseOk (MkStep (SRCoPiDMode tm vl vr (SCoRefl STMultMany) vnm c r) ts7)
    | isKw kwPiDMult nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vl ts0) -> case parseRetVis ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep vr ts0b) -> case parseCoAtom f ts0b of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep cpi ts1) -> case expectTok TokLParen ts1 of
                        ParseErr err -> ParseErr err
                        ParseOk ts2 -> case parseBinderName ts2 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                                ParseErr err -> ParseErr err
                                ParseOk ts4 -> case parseCo f ts4 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep c ts5) -> case expectTok TokRParen ts5 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts6 -> case parseRCoAtom f ts6 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep r ts7) -> case om of
                                                OptModeNone -> ParseOk (MkStep (SRCoPiDMult vl vr cpi vnm c r) ts7)
                                                OptModeSome tm -> ParseOk (MkStep (SRCoPiDMode tm vl vr cpi vnm c r) ts7)
    | isKw kwDom nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoDom r) ts1)
    | isKw kwCod nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoCod r) ts1)
    | isKw kwInst nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t ts2) -> ParseOk (MkStep (SRCoInst r t) ts2)
    | isKw kwInstK nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t ts2) -> ParseOk (MkStep (SRCoInstK r t) ts2)
    | isKw kwInstArr nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t ts2) -> ParseOk (MkStep (SRCoInstArr r t) ts2)
    | isKw kwPiDom nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoPiDom r) ts1)
    | isKw kwSoloField nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoSoloField r) ts1)
    | isKw kwFunDom nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoFunDom r) ts1)
    | isKw kwFunInst nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts2) -> ParseOk (MkStep (SRCoFunInst r e) ts2)
    | isKw kwInstR nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts2) -> ParseOk (MkStep (SRCoInstR r e) ts2)
    | isKw kwCoInst nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SRCoCoInst r c) ts2)
    | isKw kwRCoArrL nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoRCoArrL r) ts1)
    | isKw kwRCoArrR nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoRCoArrR r) ts1)
    | isKw kwRCoInst nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r1 ts1) -> case parseRCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r2 ts2) -> ParseOk (MkStep (SRCoRCoInst r1 r2) ts2)
    | isKw kwField nm = case ts of
        TokNum j : TokNum k : ts1 -> case parseBraceTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep xs ts2) -> case parseBraceRArgs f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep kos ts3) -> case parseBraceExprs f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep es ts4) -> case parseRCoAtom f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep rco ts5) -> ParseOk (MkStep (SRCoField (binToNat j) (binToNat k) xs kos es rco) ts5)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwSizeArr nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> case parseRCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r ts2) -> ParseOk (MkStep (SRCoSizeArr c r) ts2)
    | isKw kwSizeArrCod nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoSizeArrCod r) ts1)
    | isKw kwUTupleRCo nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> case parseBraceRCos f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep rcos ts2) -> ParseOk (MkStep (SRCoUTuple rs rcos) ts2)
    | isKw kwUTupleElemRCo nm = case ts of
        TokNum n : ts1 -> case parseRCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r ts2) -> ParseOk (MkStep (SRCoUTupleElem (binToNat n) r) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwUSumRCo nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> case parseBraceRCos f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep rcos ts2) -> ParseOk (MkStep (SRCoUSum rs rcos) ts2)
    | isKw kwUSumElemRCo nm = case ts of
        TokNum n : ts1 -> case parseRCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r ts2) -> ParseOk (MkStep (SRCoUSumElem (binToNat n) r) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | otherwise = ParseOk (MkStep (SRCoVar nm) ts)
parseRCo _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseRCo _ [] = ParseErr ErrUnexpectedEof

parseSubMultCoAtom :: Nat -> List Token -> ParseResult (Step SSubMultCo)
parseSubMultCoAtom Zero _ = ParseErr ErrParseFuel
parseSubMultCoAtom (Succ f) (TokLParen : ts) = case parseSubMultCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep sc ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep sc ts2)
parseSubMultCoAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseSubMultCoAtom _ [] = ParseErr ErrUnexpectedEof

parseSubMultCo :: Nat -> List Token -> ParseResult (Step SSubMultCo)
parseSubMultCo Zero _ = ParseErr ErrParseFuel
parseSubMultCo (Succ f) (TokLParen : ts) = case parseSubMultCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep sc ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep sc ts2)
parseSubMultCo (Succ f) (TokLower nm : ts)
    | isKw kwSMRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSMCoRefl t) ts1)
    | isKw kwSMOneHead nm = case parseModeDefaultP ts of
        MkStep tm ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep mp ts2) -> case parseTyAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep h1 ts3) -> case parseTyAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep h2 ts4) -> case parseTyAtom f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep a ts5) -> case parseTyAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts6) -> ParseOk (MkStep (SSMCoOneHead tm mf mp h1 h2 a b) ts6)
    | isKw kwSMArrHead nm = case parseModeDefaultP ts of
        MkStep tm ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep mp ts2) -> case parseTyAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep h1 ts3) -> case parseTyAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep h2 ts4) -> case parseSubMultCoAtom f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep a ts5) -> case parseSubMultCoAtom f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts6) -> ParseOk (MkStep (SSMCoArrHead tm mf mp h1 h2 a b) ts6)
    | isKw kwSMOne nm = case parseOptMode ts of
        MkStep om ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep w ts2) -> case parseTyAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts3) -> case parseTyAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts4) -> case om of
                            OptModeNone -> ParseOk (MkStep (SSMCoOne mf w a b) ts4)
                            OptModeSome tm -> ParseOk (MkStep (SSMCoOneMode tm mf w a b) ts4)
    | isKw kwSMArr nm = case parseOptMode ts of
        MkStep om ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep mp ts2) -> case parseSubMultCoAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep sc1 ts3) -> case parseSubMultCoAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep sc2 ts4) -> case om of
                            OptModeNone -> ParseOk (MkStep (SSMCoArr mf mp sc1 sc2) ts4)
                            OptModeSome tm -> ParseOk (MkStep (SSMCoArrMode tm mf mp sc1 sc2) ts4)
    | isKw kwSMAll nm = case parseOptMode ts of
        MkStep om ts00 -> case parseTyAtom f ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts0) -> case expectTok TokLParen ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseBinderName ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep vnm ts2) -> case expectTok TokColonColon ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case parseKind f ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep k ts4) -> case expectTok TokRParen ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk ts5 -> case parseSubMultCoAtom f ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep sc ts6) -> case om of
                                        OptModeNone -> ParseOk (MkStep (SSMCoAll mf vnm k sc) ts6)
                                        OptModeSome tm -> ParseOk (MkStep (SSMCoAllMode tm mf vnm k sc) ts6)
    | isKw kwSMPi nm = case parseOptMode ts of
        MkStep om ts00 -> case parseRetVis ts00 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep vis ts0) -> case parseTyAtom f ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep mp ts1) -> case expectTok TokLParen ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk ts2 -> case parseBinderName ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep vnm ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseSubMultCoAtom f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep sc ts7) -> case om of
                                            OptModeNone -> ParseOk (MkStep (SSMCoPi vis mp vnm a sc) ts7)
                                            OptModeSome tm -> ParseOk (MkStep (SSMCoPiMode tm vis mp vnm a sc) ts7)
    | isKw kwSMTrans nm = case parseSubMultCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep sc1 ts1) -> case parseSubMultCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep sc2 ts2) -> ParseOk (MkStep (SSMCoTrans sc1 sc2) ts2)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseSubMultCo _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseSubMultCo _ [] = ParseErr ErrUnexpectedEof

--------------------------------------------------------------------------------
-- Size evidence and coinductive closing target parsers
--------------------------------------------------------------------------------

parseSizeOrdEvAtom :: Nat -> List Token -> ParseResult (Step SSizeOrdEv)
parseSizeOrdEvAtom Zero _ = ParseErr ErrParseFuel
parseSizeOrdEvAtom (Succ f) (TokLParen : ts) = case parseSizeOrdEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep ev ts2)
parseSizeOrdEvAtom _ (TokLower nm : ts) = ParseOk (MkStep (SSOrdVar nm) ts)
parseSizeOrdEvAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseSizeOrdEvAtom _ [] = ParseErr ErrUnexpectedEof

parseSizeOrdEv :: Nat -> List Token -> ParseResult (Step SSizeOrdEv)
parseSizeOrdEv Zero _ = ParseErr ErrParseFuel
parseSizeOrdEv (Succ f) (TokLParen : ts) = case parseSizeOrdEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep ev ts2)
parseSizeOrdEv (Succ f) (TokLower nm : ts)
    | isKw kwVar nm = case parseLowerName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vnm ts1) -> ParseOk (MkStep (SSOrdVar vnm) ts1)
    | isKw kwOrdCast nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep ev ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c1 ts2) -> case parseCoAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c2 ts3) -> ParseOk (MkStep (SSOrdCast ev c1 c2) ts3)
    | isKw kwReflLe nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSOrdReflLe SortSize t) ts1)
    | isKw kwExtReflLe nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSOrdReflLe SortExtSize t) ts1)
    | isKw kwZeroLe nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSOrdZeroLe t) ts1)
    | isKw kwUpLt nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSOrdUpLt t) ts1)
    | isKw kwTransLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLe SortSize e1 e2) ts2)
    | isKw kwExtTransLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLe SortExtSize e1 e2) ts2)
    | isKw kwTransLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLt SortSize e1 e2) ts2)
    | isKw kwExtTransLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLt SortExtSize e1 e2) ts2)
    | isKw kwTransLtLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLtLe SortSize e1 e2) ts2)
    | isKw kwExtTransLtLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLtLe SortExtSize e1 e2) ts2)
    | isKw kwTransLeLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLeLt SortSize e1 e2) ts2)
    | isKw kwExtTransLeLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdTransLeLt SortExtSize e1 e2) ts2)
    | isKw kwLtToLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdLtToLe e) ts1)
    | isKw kwUpMonoLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdUpMonoLe e) ts1)
    | isKw kwUpMonoLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdUpMonoLt e) ts1)
    | isKw kwLtUp nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdLtUp e) ts1)
    | isKw kwUpLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdUpLe e) ts1)
    | isKw kwMaxL nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t1 ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t2 ts2) -> ParseOk (MkStep (SSOrdMaxL t1 t2) ts2)
    | isKw kwMaxR nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t1 ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t2 ts2) -> ParseOk (MkStep (SSOrdMaxR t1 t2) ts2)
    | isKw kwMaxLubLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdMaxLubLe e1 e2) ts2)
    | isKw kwMaxLubLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdMaxLubLt SortSize e1 e2) ts2)
    | isKw kwExtMaxLubLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdMaxLubLt SortExtSize e1 e2) ts2)
    | isKw kwFinInf nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSOrdFinInf t) ts1)
    | isKw kwLeInf nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSOrdLeInf t) ts1)
    | isKw kwExtZeroLe nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSOrdExtZeroLe t) ts1)
    | isKw kwFinMonoLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdFinMonoLe e) ts1)
    | isKw kwFinUnpackLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdFinUnpackLe e) ts1)
    | isKw kwFinLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdFinLt e) ts1)
    | isKw kwFinUnpackLt nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdFinUnpackLt e) ts1)
    | isKw kwExtLtToLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdExtLtToLe e) ts1)
    | isKw kwExtUpLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdExtUpLe e) ts1)
    | isKw kwExtLtToUpLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SSOrdExtLtToUpLe e) ts1)
    | isKw kwExtMaxLubLe nm = case parseSizeOrdEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSOrdExtMaxLubLe e1 e2) ts2)
    | otherwise = ParseOk (MkStep (SSOrdVar nm) ts)
parseSizeOrdEv _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseSizeOrdEv _ [] = ParseErr ErrUnexpectedEof

parseSizeSubEvAtom :: Nat -> List Token -> ParseResult (Step SSizeSubEv)
parseSizeSubEvAtom Zero _ = ParseErr ErrParseFuel
parseSizeSubEvAtom (Succ f) (TokLParen : ts) = case parseSizeSubEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep ev ts2)
parseSizeSubEvAtom _ (TokLower nm : ts) = ParseOk (MkStep (SSSubVar nm) ts)
parseSizeSubEvAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseSizeSubEvAtom _ [] = ParseErr ErrUnexpectedEof

parseSizeSubEv :: Nat -> List Token -> ParseResult (Step SSizeSubEv)
parseSizeSubEv Zero _ = ParseErr ErrParseFuel
parseSizeSubEv (Succ f) (TokLParen : ts) = case parseSizeSubEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep ev ts2)
parseSizeSubEv (Succ f) (TokLower nm : ts)
    | isKw kwVar nm = case parseLowerName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vnm ts1) -> ParseOk (MkStep (SSSubVar vnm) ts1)
    | isKw kwSubCast nm = case parseSizeSubEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep ev ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SSubCast ev c) ts2)
    | isKw kwSubRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SSubRefl t) ts1)
    | isKw kwSubTrans nm = case parseSizeSubEvAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseSizeSubEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SSubTrans e1 e2) ts2)
    | isKw kwSubFun nm = case parseModeDefaultP ts of
        MkStep tm ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep mp ts2) -> case parseSizeSubEvAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep e1 ts3) -> case parseSizeSubEvAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep e2 ts4) -> ParseOk (MkStep (SSubFun tm mf mp e1 e2) ts4)
    | isKw kwSubDelay nm = parseSubDelayBody f SortSize ts
    | isKw kwSubDelayExt nm = parseSubDelayBody f SortExtSize ts
    | isKw kwSubCov nm = parseSubPolarBody f True SortSize ts
    | isKw kwSubCovExt nm = parseSubPolarBody f True SortExtSize ts
    | isKw kwSubContra nm = parseSubPolarBody f False SortSize ts
    | isKw kwSubContraExt nm = parseSubPolarBody f False SortExtSize ts
    | otherwise = ParseOk (MkStep (SSSubVar nm) ts)
parseSizeSubEv _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseSizeSubEv _ [] = ParseErr ErrUnexpectedEof

parseSubDelayBody :: Nat -> SizeSort -> List Token -> ParseResult (Step SSizeSubEv)
parseSubDelayBody Zero _ _ = ParseErr ErrParseFuel
parseSubDelayBody (Succ f) s ts = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep i ts1) -> case parseTyAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep j ts2) -> case parseTyAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep fn1 ts3) -> case parseTyAtom f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep fn2 ts4) -> case parseSizeOrdEvAtom f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep ordEv ts5) -> case expectTok TokLParen ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk ts6 -> case parseBinderName ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep mnm ts7) -> case expectTok TokComma ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk ts8 -> case parseBinderName ts8 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep ltnm ts9) -> case expectTok TokRParen ts9 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts10 -> case parseSizeSubEvAtom f ts10 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep pw ts11) -> ParseOk (MkStep (SSubDelay s i j fn1 fn2 ordEv mnm ltnm pw) ts11)

parseSubPolarBody :: Nat -> Bool -> SizeSort -> List Token -> ParseResult (Step SSizeSubEv)
parseSubPolarBody Zero _ _ _ = ParseErr ErrParseFuel
parseSubPolarBody (Succ f) isCov s ts = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep dnm ts1) -> case parseBraceTys f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep pre ts2) -> case parseBraceTys f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep post ts3) -> case parseTyAtom f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep i ts4) -> case parseTyAtom f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep j ts5) -> case parseSizeOrdEvAtom f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep ordEv ts6) -> case isCov of
                            True -> ParseOk (MkStep (SSubCov s dnm pre post i j ordEv) ts6)
                            False -> ParseOk (MkStep (SSubContra s dnm pre post i j ordEv) ts6)

parseCloseCoSlot :: Nat -> List Token -> ParseResult (Step SCloseCoSlot)
parseCloseCoSlot Zero _ = ParseErr ErrParseFuel
parseCloseCoSlot _ (TokLower nm : ts)
    | isKw kwFresh nm = ParseOk (MkStep SCCSlotFresh ts)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseCloseCoSlot (Succ f) (TokLParen : TokLower nm : ts)
    | isKw kwClose nm = case parseCloseCoTarget f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tgt ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> ParseOk (MkStep (SCCSlotClose tgt) ts2)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseCloseCoSlot _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCloseCoSlot _ [] = ParseErr ErrUnexpectedEof

parseBraceCloseCoSlots :: Nat -> List Token -> ParseResult (Step (List SCloseCoSlot))
parseBraceCloseCoSlots Zero _ = ParseErr ErrParseFuel
parseBraceCloseCoSlots (Succ f) (TokLBrace : ts) = parseBraceCloseCoSlotsBody f ts
parseBraceCloseCoSlots _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseBraceCloseCoSlots _ [] = ParseErr ErrUnexpectedEof

parseBraceCloseCoSlotsBody :: Nat -> List Token -> ParseResult (Step (List SCloseCoSlot))
parseBraceCloseCoSlotsBody Zero _ = ParseErr ErrParseFuel
parseBraceCloseCoSlotsBody _ (TokRBrace : ts) = ParseOk (MkStep [] ts)
parseBraceCloseCoSlotsBody (Succ f) ts = case parseCloseCoSlot f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep sl ts1) -> case ts1 of
        TokRBrace : ts2 -> ParseOk (MkStep (sl : []) ts2)
        TokSemi : ts2 -> case parseBraceCloseCoSlotsBody f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (sl : more) ts3)
        _ -> ParseErr (ErrExpectedTok TokSemi)

parseBraceCloseCoPlans :: Nat -> List Token -> ParseResult (Step (List (List SCloseCoSlot)))
parseBraceCloseCoPlans Zero _ = ParseErr ErrParseFuel
parseBraceCloseCoPlans (Succ f) (TokLBrace : ts) = parseBraceCloseCoPlansBody f ts
parseBraceCloseCoPlans _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseBraceCloseCoPlans _ [] = ParseErr ErrUnexpectedEof

parseBraceCloseCoPlansBody :: Nat -> List Token -> ParseResult (Step (List (List SCloseCoSlot)))
parseBraceCloseCoPlansBody Zero _ = ParseErr ErrParseFuel
parseBraceCloseCoPlansBody _ (TokRBrace : ts) = ParseOk (MkStep [] ts)
parseBraceCloseCoPlansBody (Succ f) ts = case parseBraceCloseCoSlots f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep plan ts1) -> case ts1 of
        TokRBrace : ts2 -> ParseOk (MkStep (plan : []) ts2)
        TokSemi : ts2 -> case parseBraceCloseCoPlansBody f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (plan : more) ts3)
        _ -> ParseErr (ErrExpectedTok TokSemi)

parseCloseCoTargetAtom :: Nat -> List Token -> ParseResult (Step SCloseCoTarget)
parseCloseCoTargetAtom Zero _ = ParseErr ErrParseFuel
parseCloseCoTargetAtom (Succ f) (TokLParen : ts) = case parseCloseCoTarget f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep tgt ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep tgt ts2)
parseCloseCoTargetAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCloseCoTargetAtom _ [] = ParseErr ErrUnexpectedEof

parseCloseCoTarget :: Nat -> List Token -> ParseResult (Step SCloseCoTarget)
parseCloseCoTarget Zero _ = ParseErr ErrParseFuel
parseCloseCoTarget (Succ f) (TokLParen : ts) = case parseCloseCoTarget f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep tgt ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep tgt ts2)
parseCloseCoTarget (Succ f) (TokLower nm : ts)
    | isKw kwCctCon nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseBraceTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep pre ts2) -> case parseBraceTys f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep post ts3) -> case parseBraceCloseCoPlans f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep plans ts4) -> ParseOk (MkStep (SCCTCon dnm pre post plans) ts4)
    | isKw kwCctDelay nm = case parseOptDelayFlag f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mf ts0) -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep fn ts1) -> ParseOk (MkStep (SCCTDelay mf fn) ts1)
    | isKw kwCctArr nm = case parseModeDefaultP ts of
        MkStep tm ts0 -> case parseTyAtom f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mf ts1) -> case parseTyAtom f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep mp ts2) -> case parseTyAtom f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts3) -> case parseCloseCoTargetAtom f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep inner ts4) -> ParseOk (MkStep (SCCTArr tm mf mp a inner) ts4)
    | otherwise = ParseErr (ErrUnexpectedTok (TokLower nm))
parseCloseCoTarget _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCloseCoTarget _ [] = ParseErr ErrUnexpectedEof

--------------------------------------------------------------------------------
-- Expression parser (SExpr)
--------------------------------------------------------------------------------

parseExpr :: Nat -> List Token -> ParseResult (Step SExpr)
parseExpr Zero _ = ParseErr ErrParseFuel
parseExpr (Succ f) (TokLam : TokKwForeach : TokModeL : ts) = parseLamRMode f ModeL ts
parseExpr (Succ f) (TokLam : TokKwForeach : TokModeP : ts) = parseLamRMode f ModeP ts
parseExpr (Succ f) (TokLam : TokKwForeach : TokLBrack : ts) =
    case parseRetVis ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vis ts0) -> case expectTok TokRBrack ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case expectTok TokLParen ts1 of
                ParseErr err -> ParseErr err
                ParseOk ts2 -> case parseBinderName ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm ts2b) -> case parseOptMult f ts2b of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep mp ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case expectTok TokArrow ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts7 -> case parseExpr f ts7 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep b ts8) -> ParseOk (MkStep (SELamR vis mp nm a b) ts8)
parseExpr (Succ f) (TokLam : TokKwForeach : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseExpr f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (SELamR Required mp nm a b) ts5)
parseExpr (Succ f) (TokLam : TokKwForeach : TokLBrace : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRBrace ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseExpr f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (SELamR Specified mp nm a b) ts5)
parseExpr (Succ f) (TokLam : TokTilde : TokLParen : ts) =
    case parseMaybeBinder ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mnm ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep l ts3) -> case expectTok TokTilde ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep r ts5) -> case expectTok TokRParen ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokArrow ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseExpr f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep b ts8) -> ParseOk (MkStep (SECoLam mnm l r b) ts8)
parseExpr (Succ f) (TokLam : TokTildeR : TokLParen : ts) =
    case parseMaybeBinder ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mnm ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep l ts3) -> case expectTok TokTildeR ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep r ts5) -> case expectTok TokRParen ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokArrow ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseExpr f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep b ts8) -> ParseOk (MkStep (SECoLamR mnm l r b) ts8)
parseExpr (Succ f) (TokLam : TokTildeLt : TokLParen : ts) =
    case parseMaybeBinder ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mnm ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep p ts3) -> case expectTok TokRParen ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case expectTok TokArrow ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseExpr f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep b ts6) -> ParseOk (MkStep (SESizeOrdLam mnm p b) ts6)
parseExpr (Succ f) (TokLam : TokTildeS : TokLParen : ts) =
    case parseMaybeBinder ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mnm ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep a ts3) -> case expectTok TokComma ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep b ts5) -> case expectTok TokRParen ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokArrow ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseExpr f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep body ts8) -> ParseOk (MkStep (SESizeSubLam mnm a b body) ts8)
parseExpr (Succ f) (TokLam : TokModeL : TokLParen : ts) = parseLamMode f ModeL ts
parseExpr (Succ f) (TokLam : TokModeP : TokLParen : ts) = parseLamMode f ModeP ts
parseExpr (Succ f) (TokLam : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseExpr f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (SELam mp nm a b) ts5)
parseExpr (Succ f) (TokTyLam : TokModeL : TokLParen : ts) = parseTLamMode f ModeL ts
parseExpr (Succ f) (TokTyLam : TokModeP : TokLParen : ts) = parseTLamMode f ModeP ts
parseExpr (Succ f) (TokTyLam : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokArrow ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseExpr f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep b ts5) -> ParseOk (MkStep (SETLam nm k b) ts5)
parseExpr (Succ f) (TokKwLet : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokEq ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseExpr f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep e1 ts5) -> case expectTok TokKwIn ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseExpr f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep e2 ts7) -> ParseOk (MkStep (SELet mp nm a e1 e2) ts7)
parseExpr (Succ f) (TokKwFix : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseTy f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokArrow ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseExpr f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep b ts5) -> ParseOk (MkStep (SEFix nm a b) ts5)
parseExpr (Succ f) (TokKwCase : ts) =
    case parseOptMult f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep q ts0) -> case parseCaseHeader f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkCaseHeader scrut scrutTy resTy ts1) -> case parseAlts f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep alts ts2) -> case expectTok TokRBrace ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> ParseOk (MkStep (SECase q scrut scrutTy resTy alts) ts3)
parseExpr (Succ f) (TokKwCaseR : ts) =
    case parseOptMult f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep q ts0) -> case parseCaseHeader f ts0 of
            ParseErr err -> ParseErr err
            ParseOk (MkCaseHeader scrut scrutTy resTy ts1) -> case parseAltRs f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep alts ts2) -> case expectTok TokRBrace ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> ParseOk (MkStep (SECaseR q scrut scrutTy resTy alts) ts3)
parseExpr (Succ f) (TokKwCaseRaw : ts) =
    case parseOptionalHint ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mHint ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep q ts0) -> case parseExpr f ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep scrut ts1) -> case expectTok TokKwReturning ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk ts2 -> case parseTy f ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep resTy ts3) -> case expectTok TokKwOf ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseBraceExprs f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep alts ts5) -> ParseOk (MkStep (SECaseRaw mHint q scrut resTy alts) ts5)
parseExpr (Succ f) (TokKwCaseRRaw : ts) =
    case parseOptionalHint ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mHint ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep q ts0) -> case parseTyAtom f ts0 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep idxTy ts1) -> case parseExprAtom f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep scrut ts2) -> case parseCoAtom f ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep co ts3) -> case expectTok TokKwReturning ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep resTy ts5) -> case expectTok TokKwOf ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case parseBraceExprs f ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep alts ts7) -> ParseOk (MkStep (SECaseRRaw mHint q idxTy scrut co resTy alts) ts7)
parseExpr (Succ f) (TokKwCaseMatch : ts) =
    case parseExpr f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep scrut ts1) -> case expectTok TokKwReturning ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep resTy ts3) -> case expectTok TokKwOf ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case expectTok TokLBrace ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case expectTok TokKwMatchable ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokArrow ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseExpr f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep mArm ts8) -> case expectTok TokSemi ts8 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts9 -> case expectTok TokKwUnmatchable ts9 of
                                            ParseErr err -> ParseErr err
                                            ParseOk ts10 -> case expectTok TokArrow ts10 of
                                                ParseErr err -> ParseErr err
                                                ParseOk ts11 -> case parseExpr f ts11 of
                                                    ParseErr err -> ParseErr err
                                                    ParseOk (MkStep uArm ts12) -> case expectTok TokRBrace (eatOptionalSemi ts12) of
                                                        ParseErr err -> ParseErr err
                                                        ParseOk ts13 -> ParseOk (MkStep (SECaseMatch scrut resTy mArm uArm) ts13)
parseExpr (Succ f) (TokKwCaseLit : ts) =
    case parseExpr f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep scrut ts1) -> case expectTok TokKwReturning ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep resTy ts3) -> case expectTok TokKwOf ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case expectTok TokLBrace ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseLitAltsAndDef f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkLitAltsRes alts defNm defBody ts6) ->
                                ParseOk (MkStep (SECaseLit scrut resTy alts defNm defBody) ts6)
parseExpr (Succ f) (TokKwAbsurd : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case parseCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts2) -> ParseOk (MkStep (SEAbsurd r c) ts2)
parseExpr (Succ f) (TokKwCast : ts) = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case parseCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts2) -> ParseOk (MkStep (SECast e c) ts2)
parseExpr (Succ f) (TokKwCastR : ts) = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case parseRCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> ParseOk (MkStep (SECastR e r) ts2)
parseExpr (Succ f) (TokKwSubMult : ts) = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case parseSubMultCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep sc ts2) -> ParseOk (MkStep (SESubMult e sc) ts2)
parseExpr (Succ f) (TokKwWrap : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep nm ts1) -> case parseLeadingAtTys f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tys ts2) -> case parseExprAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts3) -> ParseOk (MkStep (SENewWrap nm tys e) ts3)
parseExpr (Succ f) (TokKwUnwrap : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep nm ts1) -> case parseLeadingAtTys f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tys ts2) -> case parseExprAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts3) -> ParseOk (MkStep (SENewUnwrap nm tys e) ts3)
parseExpr (Succ f) (TokKwPack : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep schema ts1) -> case expectTok TokAt ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTyAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep w ts3) -> case parseExprAtom f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep e ts4) -> ParseOk (MkStep (SEPack schema w e) ts4)
parseExpr (Succ f) (TokKwUnpack : ts) =
    case parseOptMult f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep q ts00) -> case expectTok TokLParen ts00 of
            ParseErr err -> ParseErr err
            ParseOk ts0a -> case parseBinderName ts0a of
                ParseErr err -> ParseErr err
                ParseOk (MkStep wnm ts0) -> case expectTok TokComma ts0 of
                    ParseErr err -> ParseErr err
                    ParseOk ts1 -> case parseBinderName ts1 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep xnm ts2) -> case expectTok TokRParen ts2 of
                            ParseErr err -> ParseErr err
                            ParseOk ts3 -> case expectTok TokEq ts3 of
                                ParseErr err -> ParseErr err
                                ParseOk ts4 -> case expectTok TokLParen ts4 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts5 -> case parseExpr f ts5 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep p ts6) -> case expectTok TokColonColon ts6 of
                                            ParseErr err -> ParseErr err
                                            ParseOk ts7 -> case parseTy f ts7 of
                                                ParseErr err -> ParseErr err
                                                ParseOk (MkStep schema ts8) -> case expectTok TokRParen ts8 of
                                                    ParseErr err -> ParseErr err
                                                    ParseOk ts9 -> case expectTok TokKwReturning ts9 of
                                                        ParseErr err -> ParseErr err
                                                        ParseOk ts10 -> case parseTy f ts10 of
                                                            ParseErr err -> ParseErr err
                                                            ParseOk (MkStep resTy ts11) -> case expectTok TokKwIn ts11 of
                                                                ParseErr err -> ParseErr err
                                                                ParseOk ts12 -> case parseExpr f ts12 of
                                                                    ParseErr err -> ParseErr err
                                                                    ParseOk (MkStep body ts13) -> ParseOk (MkStep (SEUnpack q wnm xnm schema p resTy body) ts13)
parseExpr (Succ f) (TokKwUnpackPack : ts) =
    case parseOptMult f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep q ts00) -> case expectTok TokLParen ts00 of
            ParseErr err -> ParseErr err
            ParseOk ts0a -> case parseBinderName ts0a of
                ParseErr err -> ParseErr err
                ParseOk (MkStep wnm ts0) -> case expectTok TokComma ts0 of
                    ParseErr err -> ParseErr err
                    ParseOk ts1 -> case parseBinderName ts1 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep xnm ts2) -> case expectTok TokRParen ts2 of
                            ParseErr err -> ParseErr err
                            ParseOk ts3 -> case expectTok TokEq ts3 of
                                ParseErr err -> ParseErr err
                                ParseOk ts4 -> case expectTok TokLParen ts4 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts5 -> case parseTyAtom f ts5 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep schema ts6) -> case expectTok TokAt ts6 of
                                            ParseErr err -> ParseErr err
                                            ParseOk ts7 -> case parseTyAtom f ts7 of
                                                ParseErr err -> ParseErr err
                                                ParseOk (MkStep w ts8) -> case parseExpr f ts8 of
                                                    ParseErr err -> ParseErr err
                                                    ParseOk (MkStep payload ts9) -> case expectTok TokRParen ts9 of
                                                        ParseErr err -> ParseErr err
                                                        ParseOk ts10 -> case expectTok TokKwIn ts10 of
                                                            ParseErr err -> ParseErr err
                                                            ParseOk ts11 -> case parseExpr f ts11 of
                                                                ParseErr err -> ParseErr err
                                                                ParseOk (MkStep body ts12) -> ParseOk (MkStep (SEUnpackPack q wnm xnm schema w payload body) ts12)
parseExpr (Succ f) (TokKwUnpackCase : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep wnm ts0) -> case expectTok TokEq ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case expectTok TokLParen ts1 of
                ParseErr err -> ParseErr err
                ParseOk ts2 -> case parseExpr f ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep pkg ts3) -> case expectTok TokColonColon ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseTy f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep schema ts5) -> case expectTok TokRParen ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk ts6 -> case expectTok TokKwReturning ts6 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts7 -> case parseTy f ts7 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep resTy ts8) -> case expectTok TokKwOf ts8 of
                                            ParseErr err -> ParseErr err
                                            ParseOk ts9 -> case parseBraceExprs f ts9 of
                                                ParseErr err -> ParseErr err
                                                ParseOk (MkStep arms ts10) -> ParseOk (MkStep (SEUnpackCase wnm schema pkg resTy arms) ts10)
parseExpr (Succ f) (TokKwUnpackNested : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep w1 ts0) -> case expectTok TokComma ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep w2 ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokEq ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case expectTok TokLParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseExpr f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep pkg ts6) -> case expectTok TokColonColon ts6 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts7 -> case parseTy f ts7 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep schema ts8) -> case expectTok TokRParen ts8 of
                                            ParseErr err -> ParseErr err
                                            ParseOk ts9 -> case expectTok TokKwReturning ts9 of
                                                ParseErr err -> ParseErr err
                                                ParseOk ts10 -> case parseTy f ts10 of
                                                    ParseErr err -> ParseErr err
                                                    ParseOk (MkStep resTy ts11) -> case expectTok TokKwOf ts11 of
                                                        ParseErr err -> ParseErr err
                                                        ParseOk ts12 -> case parseBraceExprs f ts12 of
                                                            ParseErr err -> ParseErr err
                                                            ParseOk (MkStep arms ts13) -> ParseOk (MkStep (SEUnpackNested w1 w2 schema pkg resTy arms) ts13)
parseExpr (Succ f) (TokKwPrivateField : ts) =
    case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep schema ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep orig ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cur ts3) -> ParseOk (MkStep (SEPrivateField schema orig cur) ts3)
parseExpr (Succ f) (TokKwObservedCase : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep wnm ts0) -> case expectTok TokComma ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseBinderName ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep onm ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokEq ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case expectTok TokLParen ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk ts5 -> case parseExpr f ts5 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep orig ts6) -> case expectTok TokComma ts6 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts7 -> case parseExpr f ts7 of
                                        ParseErr err -> ParseErr err
                                        ParseOk (MkStep cur ts8) -> case expectTok TokColonColon ts8 of
                                            ParseErr err -> ParseErr err
                                            ParseOk ts9 -> case parseTy f ts9 of
                                                ParseErr err -> ParseErr err
                                                ParseOk (MkStep schema ts10) -> case expectTok TokRParen ts10 of
                                                    ParseErr err -> ParseErr err
                                                    ParseOk ts11 -> case expectTok TokKwReturning ts11 of
                                                        ParseErr err -> ParseErr err
                                                        ParseOk ts12 -> case parseTy f ts12 of
                                                            ParseErr err -> ParseErr err
                                                            ParseOk (MkStep resTy ts13) -> case expectTok TokKwOf ts13 of
                                                                ParseErr err -> ParseErr err
                                                                ParseOk ts14 -> case parseBraceExprs f ts14 of
                                                                    ParseErr err -> ParseErr err
                                                                    ParseOk (MkStep arms ts15) -> ParseOk (MkStep (SEObservedCase wnm onm schema orig cur resTy arms) ts15)
parseExpr (Succ f) (TokKwObservedField : ts) =
    case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep schema ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cur ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep term ts3) -> ParseOk (MkStep (SEObservedField schema cur term) ts3)
parseExpr (Succ f) (TokLower nm : ts)
    | isKw kwDelayHash nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep i ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep fn ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep g ts3) -> ParseOk (MkStep (SEDelay SortSize i fn g) ts3)
    | isKw kwDelayExtHash nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep i ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep fn ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep g ts3) -> ParseOk (MkStep (SEDelay SortExtSize i fn g) ts3)
    | isKw kwForceHash nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep j ts1) -> case parseSizeOrdEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ev ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep d ts3) -> ParseOk (MkStep (SEForce j ev d) ts3)
    | isKw kwCoerceSizeHash nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> case parseSizeSubEvAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ev ts2) -> ParseOk (MkStep (SECoerceSize e ev) ts2)
    | isKw kwCloseCoHash nm = case expectTok TokLParen ts of
        ParseErr err -> ParseErr err
        ParseOk ts1 -> case parseBinderName ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep inm ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseCloseCoTargetAtom f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep tgt ts4) -> case parseExprAtom f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep body ts5) -> ParseOk (MkStep (SECloseCo inm tgt body) ts5)
parseExpr (Succ f) ts = case parseExprApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> parseCastTail f e ts1

parseLamMode :: Nat -> TermMode -> List Token -> ParseResult (Step SExpr)
parseLamMode Zero _ _ = ParseErr ErrParseFuel
parseLamMode (Succ f) tm ts =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseExpr f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (SELamMode tm mp nm a b) ts5)

parseLamRMode :: Nat -> TermMode -> List Token -> ParseResult (Step SExpr)
parseLamRMode Zero _ _ = ParseErr ErrParseFuel
parseLamRMode (Succ f) tm (TokLBrack : ts) =
    case parseRetVis ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep vis ts0) -> case expectTok TokRBrack ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case expectTok TokLParen ts1 of
                ParseErr err -> ParseErr err
                ParseOk ts2 -> case parseBinderName ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep nm ts2b) -> case parseOptMult f ts2b of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep mp ts3) -> case expectTok TokColonColon ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseTy f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep a ts5) -> case expectTok TokRParen ts5 of
                                    ParseErr err -> ParseErr err
                                    ParseOk ts6 -> case expectTok TokArrow ts6 of
                                        ParseErr err -> ParseErr err
                                        ParseOk ts7 -> case parseExpr f ts7 of
                                            ParseErr err -> ParseErr err
                                            ParseOk (MkStep b ts8) -> ParseOk (MkStep (SELamRMode tm vis mp nm a b) ts8)
parseLamRMode (Succ f) tm (TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseExpr f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (SELamRMode tm Required mp nm a b) ts5)
parseLamRMode (Succ f) tm (TokLBrace : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRBrace ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseExpr f ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep b ts5) -> ParseOk (MkStep (SELamRMode tm Specified mp nm a b) ts5)
parseLamRMode _ _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseLamRMode _ _ [] = ParseErr ErrUnexpectedEof

parseTLamMode :: Nat -> TermMode -> List Token -> ParseResult (Step SExpr)
parseTLamMode Zero _ _ = ParseErr ErrParseFuel
parseTLamMode (Succ f) tm ts =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokArrow ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseExpr f ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep b ts5) -> ParseOk (MkStep (SETLamMode tm nm k b) ts5)

parseOptionalHint :: List Token -> ParseResult (Step (Maybe Name))
parseOptionalHint (TokAt : TokUpper nm : ts) = ParseOk (MkStep (Just nm) ts)
parseOptionalHint (TokAt : t : _) = ParseErr (ErrUnexpectedTok t)
parseOptionalHint (TokAt : []) = ParseErr ErrUnexpectedEof
parseOptionalHint ts = ParseOk (MkStep Nothing ts)

data LitAltsRes = MkLitAltsRes (List SLitAlt) Name SExpr (List Token)

parseLitAltsAndDef :: Nat -> List Token -> ParseResult LitAltsRes
parseLitAltsAndDef Zero _ = ParseErr ErrParseFuel
parseLitAltsAndDef (Succ f) (TokUnder : ts) = case parseBinderName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep defNm ts1) -> case expectTok TokArrow ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseExpr f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep defBody ts3) -> case expectTok TokRBrace (eatOptionalSemi ts3) of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> ParseOk (MkLitAltsRes [] defNm defBody ts4)
parseLitAltsAndDef (Succ f) ts@(TokKwLit : _) = case parsePrimLit ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep lit ts1) -> case parseBinderName ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts2) -> case expectTok TokArrow ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case parseExpr f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep body ts4) -> case expectTok TokSemi ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk ts5 -> case parseLitAltsAndDef f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkLitAltsRes more defNm defBody ts6) ->
                            ParseOk (MkLitAltsRes (SLitAlt lit nm body : more) defNm defBody ts6)
parseLitAltsAndDef _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseLitAltsAndDef _ [] = ParseErr ErrUnexpectedEof

data CaseHeader = MkCaseHeader SExpr STy STy (List Token)

parseCaseHeader :: Nat -> List Token -> ParseResult CaseHeader
parseCaseHeader Zero _ = ParseErr ErrParseFuel
parseCaseHeader (Succ f) (TokLParen : ts) = case parseExpr f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep scrut ts1) -> case expectTok TokColonColon ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep scrutTy ts3) -> case expectTok TokRParen ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case expectTok TokKwReturning ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk ts5 -> case parseTy f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep resTy ts6) -> case expectTok TokKwOf ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk ts7 -> case expectTok TokLBrace ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk ts8 -> ParseOk (MkCaseHeader scrut scrutTy resTy ts8)
parseCaseHeader _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCaseHeader _ [] = ParseErr ErrUnexpectedEof

parseLowerNames :: Nat -> List Token -> ParseResult (Step (List Name))
parseLowerNames Zero _ = ParseErr ErrParseFuel
parseLowerNames (Succ f) (TokLower nm : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep more ts1) -> ParseOk (MkStep (nm : more) ts1)
parseLowerNames (Succ f) (TokUnder : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep more ts1) -> ParseOk (MkStep (MkName (bUnder : []) : more) ts1)
parseLowerNames _ ts = ParseOk (MkStep [] ts)

parseAlts :: Nat -> List Token -> ParseResult (Step (List SAlt))
parseAlts Zero _ = ParseErr ErrParseFuel
parseAlts _ (TokRBrace : ts) = ParseOk (MkStep [] (TokRBrace : ts))
parseAlts (Succ f) (TokUpper cname : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep binders ts1) -> case expectTok TokArrow ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseExpr f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep body ts3) -> case ts3 of
                TokRBrace : _ -> ParseOk (MkStep (SAlt cname binders body : []) ts3)
                TokSemi : ts4 -> case parseAlts f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SAlt cname binders body : more) ts5)
                _ -> ParseErr (ErrExpectedTok TokSemi)
parseAlts _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseAlts _ [] = ParseErr ErrUnexpectedEof

parseAltRs :: Nat -> List Token -> ParseResult (Step (List SAltR))
parseAltRs Zero _ = ParseErr ErrParseFuel
parseAltRs _ (TokRBrace : ts) = ParseOk (MkStep [] (TokRBrace : ts))
parseAltRs (Succ f) (TokUpper cname : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep binders ts1) -> case expectTok TokLBrack ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseLowerName ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep eqNm ts3) -> case expectTok TokRBrack ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case expectTok TokArrow ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk ts5 -> case parseExpr f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep body ts6) -> case ts6 of
                            TokRBrace : _ -> ParseOk (MkStep (SAltR cname binders eqNm body : []) ts6)
                            TokSemi : ts7 -> case parseAltRs f ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts8) ->
                                    ParseOk (MkStep (SAltR cname binders eqNm body : more) ts8)
                            _ -> ParseErr (ErrExpectedTok TokSemi)
parseAltRs _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseAltRs _ [] = ParseErr ErrUnexpectedEof

parseCastTail :: Nat -> SExpr -> List Token -> ParseResult (Step SExpr)
parseCastTail Zero _ _ = ParseErr ErrParseFuel
parseCastTail (Succ f) e (TokCast : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> parseCastTail f (SECast e c) ts1
parseCastTail (Succ f) e (TokCastR : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> parseCastTail f (SECastR e r) ts1
parseCastTail (Succ f) e (TokCastSM : ts) = case parseSubMultCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep sc ts1) -> parseCastTail f (SESubMult e sc) ts1
parseCastTail (Succ f) e (TokCastSize : ts) = case parseSizeSubEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> parseCastTail f (SECoerceSize e ev) ts1
parseCastTail _ e ts = ParseOk (MkStep e ts)

parseExprApp :: Nat -> List Token -> ParseResult (Step SExpr)
parseExprApp Zero _ = ParseErr ErrParseFuel
parseExprApp (Succ f) (TokKwMultMul : ts) = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e1 ts1) -> case parseExprAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SEMultMul e1 e2) ts2)
parseExprApp (Succ f) (TokUpper cname : ts)
    | isKw kwSize0 cname = ParseOk (MkStep SESize0 ts)
    | isKw kwInfty cname = ParseOk (MkStep SESizeInfty ts)
    | isKw kwSizeUp cname = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SESizeUp e) ts1)
    | isKw kwSizeMax cname = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SESizeMax e1 e2) ts2)
    | isKw kwFin cname = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> ParseOk (MkStep (SESizeFin e) ts1)
    | otherwise =
        case parseLeadingAtTys f ts of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tys ts1) -> case parseConArgs f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep args ts2) -> ParseOk (MkStep (SECon cname tys args) ts2)
parseExprApp (Succ f) ts = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep hd ts1) -> parseExprAppLoop f hd ts1

parseConArgs :: Nat -> List Token -> ParseResult (Step (List SConArg))
parseConArgs Zero _ = ParseErr ErrParseFuel
parseConArgs (Succ f) (TokLBrace : TokAt : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgTy t : more) ts3)
parseConArgs (Succ f) (TokLBrace : TokTilde : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgCo c : more) ts3)
parseConArgs (Succ f) (TokLBrace : TokTildeR : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgRCo r : more) ts3)
parseConArgs (Succ f) (TokLBrace : TokTildeLt : ts) = case parseSizeOrdEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgSizeOrd ev : more) ts3)
parseConArgs (Succ f) (TokLBrace : TokTildeS : ts) = case parseSizeSubEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgSizeSub ev : more) ts3)
parseConArgs (Succ f) ts = case startsExprAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> case parseConArgs f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (SArgTm e : more) ts2)

parseExprAppLoop :: Nat -> SExpr -> List Token -> ParseResult (Step SExpr)
parseExprAppLoop Zero _ _ = ParseErr ErrParseFuel
parseExprAppLoop (Succ f) acc (TokAt : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> parseExprAppLoop f (SETApp acc t) ts1
parseExprAppLoop (Succ f) acc (TokLBrace : TokTilde : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> parseExprAppLoop f (SECoApp acc c) ts2
parseExprAppLoop (Succ f) acc (TokLBrace : TokTildeR : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> parseExprAppLoop f (SECoAppR acc r) ts2
parseExprAppLoop (Succ f) acc (TokLBrace : TokTildeLt : ts) = case parseSizeOrdEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> parseExprAppLoop f (SESizeOrdApp acc ev) ts2
parseExprAppLoop (Succ f) acc (TokLBrace : TokTildeS : ts) = case parseSizeSubEv f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ev ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> parseExprAppLoop f (SESizeSubApp acc ev) ts2
parseExprAppLoop (Succ f) acc ts = case startsExprAtom ts of
    False -> ParseOk (MkStep acc ts)
    True -> case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep arg ts1) -> parseExprAppLoop f (SEApp acc arg) ts1

parseExprAtom :: Nat -> List Token -> ParseResult (Step SExpr)
parseExprAtom Zero _ = ParseErr ErrParseFuel
parseExprAtom (Succ f) (TokAt : TokLower nm : ts)
    | isKw kwSolo nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep field ts1) -> ParseOk (MkStep (SESolo field) ts1)
    | isKw kwCaseSolo nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep producer ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep arm ts2) -> ParseOk (MkStep (SECaseSolo producer arm) ts2)
    | isKw kwIntAdd nm = case parseIntWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep width ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep left ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep right ts3) -> ParseOk (MkStep (SEIntAdd width left right) ts3)
    | isKw kwPrimOp1 nm = case parseIntWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep width ts1) -> case parsePrimOp1 ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep op ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep a ts3) -> ParseOk (MkStep (SEPrimOp1 width op a) ts3)
    | isKw kwPrimOp2 nm = case parseIntWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep width ts1) -> case parsePrimOp2 ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep op ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep a ts3) -> case parseExprAtom f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (SEPrimOp2 width op a b) ts4)
    | isKw kwUTuple nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> case parseBraceTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep as ts2) -> case parseBraceExprs f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep es ts3) -> ParseOk (MkStep (SEUTuple rs as es) ts3)
    | isKw kwCaseUTuple nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r ts2) -> case parseExprAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep arm ts3) -> ParseOk (MkStep (SECaseUTuple e r arm) ts3)
    | isKw kwUSum nm = case parseBraceTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep rs ts1) -> case parseBraceTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep as ts2) -> case ts2 of
                TokNum n : ts3 -> case parseExprAtom f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep e ts4) -> ParseOk (MkStep (SEUSum rs as (binToNat n) e) ts4)
                t : _ -> ParseErr (ErrUnexpectedTok t)
                [] -> ParseErr ErrUnexpectedEof
    | isKw kwCaseUSum nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r ts2) -> case parseBraceExprs f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep arms ts3) -> ParseOk (MkStep (SECaseUSum e r arms) ts3)
parseExprAtom _ (TokLower nm : ts) = ParseOk (MkStep (SEVar nm) ts)
parseExprAtom _ (TokUpper cname : ts)
    | isKw kwSize0 cname = ParseOk (MkStep SESize0 ts)
    | isKw kwInfty cname = ParseOk (MkStep SESizeInfty ts)
    | otherwise = ParseOk (MkStep (SECon cname [] []) ts)
parseExprAtom _ (TokKwMatchable : ts) = ParseOk (MkStep (SEMatch Matchable) ts)
parseExprAtom _ (TokKwUnmatchable : ts) = ParseOk (MkStep (SEMatch Unmatchable) ts)
parseExprAtom _ (TokKwOne : ts) = ParseOk (MkStep SEMultOne ts)
parseExprAtom _ (TokKwMany : ts) = ParseOk (MkStep SEMultMany ts)
parseExprAtom _ ts@(TokKwLit : _) = case parsePrimLit ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep lit ts1) -> ParseOk (MkStep (SELit lit) ts1)
parseExprAtom (Succ f) (TokLParen : ts) = case parseExpr f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep e ts2)
parseExprAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseExprAtom _ [] = ParseErr ErrUnexpectedEof

parseExprAtoms :: Nat -> List Token -> ParseResult (Step (List SExpr))
parseExprAtoms Zero _ = ParseErr ErrParseFuel
parseExprAtoms (Succ f) ts = case startsExprAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> case parseExprAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (e : more) ts2)

--------------------------------------------------------------------------------
-- Declarations, definitions, modules, and programs
--------------------------------------------------------------------------------

parseParams :: Nat -> List Token -> ParseResult (Step (List SParam))
parseParams Zero _ = ParseErr ErrParseFuel
parseParams (Succ f) (TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case parseParams f ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep more ts4) -> ParseOk (MkStep (SParam nm k : more) ts4)
parseParams _ ts = ParseOk (MkStep [] ts)

parseConSlots :: Nat -> Name -> List Token -> ParseResult (Step (List SSlot))
parseConSlots Zero _ _ = ParseErr ErrParseFuel
parseConSlots (Succ f) dnm (TokKwForall : ts) = parseForallSlots f dnm ts
parseConSlots (Succ f) dnm (TokKwForeach : TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0a) -> case parseOptMult f ts0a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep mp ts0) -> case expectTok TokColonColon ts0 of
                ParseErr err -> ParseErr err
                ParseOk ts1 -> case parseTy f ts1 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep a ts2) -> case expectTok TokRParen ts2 of
                        ParseErr err -> ParseErr err
                        ParseOk ts3 -> case expectTok TokArrow ts3 of
                            ParseErr err -> ParseErr err
                            ParseOk ts4 -> case parseConSlots f dnm ts4 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSRField mp nm a : more) ts5)
parseConSlots (Succ f) dnm (TokLParen : TokLower c : TokColonColon : ts) =
    parseSlotEqAfterBinder f dnm (Just c) ts
parseConSlots (Succ f) dnm (TokLParen : TokUnder : TokColonColon : ts) =
    parseSlotEqAfterBinder f dnm Nothing ts
parseConSlots (Succ f) dnm (TokLParen : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t1 (TokTilde : ts1)) -> case parseOptEqKinds f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep (MkEqKinds k1 k2) ts1a) -> case parseTy f ts1a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseConSlots f dnm ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEq Nothing k1 k2 t1 t2 : more) ts5)
    ParseOk (MkStep t1 (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseConSlots f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEqR t1 t2 : more) ts5)
    ParseOk (MkStep t1 (TokRParen : TokFatArrow : ts1)) -> case t1 of
        STSizeLt s l r -> case parseConSlots f dnm ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (SSSizeOrd SizeLt s l r : more) ts2)
        STSizeLe s l r -> case parseConSlots f dnm ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (SSSizeOrd SizeLe s l r : more) ts2)
        _ -> ParseErr (ErrUnexpectedTok TokFatArrow)
    ParseOk (MkStep t1 ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTyAppLoop f t1 ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tFull ts3) -> finishSlotOrResult f dnm tFull ts3
parseConSlots (Succ f) dnm ts = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> finishSlotOrResult f dnm t ts1

parseForallSlots :: Nat -> Name -> List Token -> ParseResult (Step (List SSlot))
parseForallSlots Zero _ _ = ParseErr ErrParseFuel
parseForallSlots (Succ f) dnm (TokLParen : ts) =
    case parseBinderName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep nm ts0) -> case expectTok TokColonColon ts0 of
            ParseErr err -> ParseErr err
            ParseOk ts1 -> case parseKind f ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k ts2) -> case expectTok TokRParen ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk (TokDot : ts3) -> case parseConSlots f dnm ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep more ts4) -> ParseOk (MkStep (SSEx nm k : more) ts4)
                    ParseOk ts3 -> case parseForallSlots f dnm ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep more ts4) -> ParseOk (MkStep (SSEx nm k : more) ts4)
parseForallSlots _ _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseForallSlots _ _ [] = ParseErr ErrUnexpectedEof

parseSlotEqAfterBinder :: Nat -> Name -> Maybe Name -> List Token -> ParseResult (Step (List SSlot))
parseSlotEqAfterBinder Zero _ _ _ = ParseErr ErrParseFuel
parseSlotEqAfterBinder (Succ f) dnm mnm ts = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep l (TokTilde : ts1)) -> case parseOptEqKinds f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep (MkEqKinds k1 k2) ts1a) -> case parseTy f ts1a of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseConSlots f dnm ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEq mnm k1 k2 l r : more) ts5)
    ParseOk (MkStep l (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseConSlots f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEqR l r : more) ts5)
    ParseOk (MkStep p (TokRParen : TokFatArrow : ts1)) -> case p of
        STSizeLt s l r -> case parseConSlots f dnm ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (SSSizeOrd SizeLt s l r : more) ts2)
        STSizeLe s l r -> case parseConSlots f dnm ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (SSSizeOrd SizeLe s l r : more) ts2)
        _ -> ParseErr (ErrUnexpectedTok TokFatArrow)
    ParseOk (MkStep _ (t : _)) -> ParseErr (ErrUnexpectedTok t)
    ParseOk (MkStep _ []) -> ParseErr ErrUnexpectedEof

finishSlotOrResult :: Nat -> Name -> STy -> List Token -> ParseResult (Step (List SSlot))
finishSlotOrResult Zero _ _ _ = ParseErr ErrParseFuel
finishSlotOrResult (Succ f) dnm t (TokPercent : ts) = case parseMultAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep mp ts0) -> case expectTok TokArrow ts0 of
        ParseErr err -> ParseErr err
        ParseOk ts1 -> case parseConSlots f dnm ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (SSField mp t : more) ts2)
finishSlotOrResult (Succ f) dnm t (TokArrow : ts) = case parseConSlots f dnm ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep more ts1) -> case t of
        STPrim p -> ParseOk (MkStep (SSPrimField p : more) ts1)
        _ -> ParseOk (MkStep (SSField STMultMany t : more) ts1)
finishSlotOrResult _ dnm t ts = case tyHeadCon t of
    Just hd -> case sameName hd dnm of
        True -> ParseOk (MkStep [] ts)
        False -> ParseErr (ErrBadConResult dnm)
    Nothing -> ParseErr (ErrBadConResult dnm)

parseCons :: Nat -> Name -> List Token -> ParseResult (Step (List SCon))
parseCons Zero _ _ = ParseErr ErrParseFuel
parseCons _ _ (TokRBrace : ts) = ParseOk (MkStep [] (TokRBrace : ts))
parseCons (Succ f) dnm (TokUpper cname : ts) = case expectTok TokColonColon ts of
    ParseErr err -> ParseErr err
    ParseOk ts1 -> case parseConSlots f dnm ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep slots ts2) -> case ts2 of
            TokRBrace : _ -> ParseOk (MkStep (SCon cname slots : []) ts2)
            TokSemi : ts3 -> case parseCons f dnm ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts4) -> ParseOk (MkStep (SCon cname slots : more) ts4)
            _ -> ParseErr (ErrExpectedTok TokSemi)
parseCons _ _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCons _ _ [] = ParseErr ErrUnexpectedEof

parseFamilyPatAtom :: Nat -> List Token -> ParseResult (Step SFamilyPat)
parseFamilyPatAtom Zero _ = ParseErr ErrParseFuel
parseFamilyPatAtom _ (TokUnder : ts) = ParseOk (MkStep SFCapture ts)
parseFamilyPatAtom _ (TokUpper cname : ts) = ParseOk (MkStep (SFCon cname []) ts)
parseFamilyPatAtom _ (TokQuote : TokUpper cname : ts) = ParseOk (MkStep (SFPromoted cname []) ts)
parseFamilyPatAtom (Succ f) (TokLParen : ts) = case ts of
    TokQuote : rest -> group SFPromoted rest
    _ -> group SFCon ts
  where
    group mk rest = case parseUpperName rest of
        ParseErr err -> ParseErr err
        ParseOk (MkStep cname ts1) -> case parseFamilyPatAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep subpats ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> ParseOk (MkStep (mk cname subpats) ts3)
parseFamilyPatAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseFamilyPatAtom _ [] = ParseErr ErrUnexpectedEof

startsFamilyPatAtom :: List Token -> Bool
startsFamilyPatAtom (TokUnder : _) = True
startsFamilyPatAtom (TokUpper _ : _) = True
startsFamilyPatAtom (TokQuote : TokUpper _ : _) = True
startsFamilyPatAtom (TokLParen : _) = True
startsFamilyPatAtom _ = False

parseFamilyPatAtoms :: Nat -> List Token -> ParseResult (Step (List SFamilyPat))
parseFamilyPatAtoms Zero _ = ParseErr ErrParseFuel
parseFamilyPatAtoms (Succ f) ts = case startsFamilyPatAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseFamilyPatAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep p ts1) -> case parseFamilyPatAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (p : more) ts2)

parseRuleBinds :: Nat -> List Token -> ParseResult (Step (List SParam))
parseRuleBinds Zero _ = ParseErr ErrParseFuel
parseRuleBinds (Succ f) (TokKwForall : ts) = case parseParams f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep ps ts1) -> case expectTok TokDot ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep ps ts2)
parseRuleBinds _ ts = ParseOk (MkStep [] ts)

parseFamilyRules :: Nat -> Name -> List Token -> ParseResult (Step (List SFamilyRule))
parseFamilyRules Zero _ _ = ParseErr ErrParseFuel
parseFamilyRules _ _ (TokRBrace : ts) = ParseOk (MkStep [] (TokRBrace : ts))
parseFamilyRules (Succ f) fname ts = case parseRuleBinds f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep binds ts1) -> case parseUpperName ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep hd ts2) -> case sameName hd fname of
            False -> ParseErr (ErrBadConResult fname)
            True -> case parseFamilyPatAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep pats ts3) -> case expectTok TokEq ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep rhs ts5) -> case ts5 of
                            TokRBrace : _ -> ParseOk (MkStep (SFamilyRule binds pats rhs : []) ts5)
                            TokSemi : ts6 -> case parseFamilyRules f fname ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts7) -> ParseOk (MkStep (SFamilyRule binds pats rhs : more) ts7)
                            _ -> ParseErr (ErrExpectedTok TokSemi)

parseDecls :: Nat -> List Token -> ParseResult (Step (List SDecl))
parseDecls Zero _ = ParseErr ErrParseFuel
parseDecls (Succ f) (TokLower nm : ts)
    | isKw kwCodata nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseParams f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep params ts2) -> case expectTok TokKwWhere ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case expectTok TokLBrace ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseCons f dnm ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep cons ts5) -> case expectTok TokRBrace ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokSemi ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseDecls f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep more ts8) ->
                                        ParseOk (MkStep (SCoDataDecl dnm params cons : more) ts8)
parseDecls (Succ f) (TokKwData : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep dnm ts1) -> case parseParams f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep params ts2) -> case expectTok TokKwWhere ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokLBrace ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseCons f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep cons ts5) -> case expectTok TokRBrace ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk ts6 -> case expectTok TokSemi ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk ts7 -> case parseDecls f ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts8) ->
                                    ParseOk (MkStep (SDataDecl dnm params cons : more) ts8)
parseDecls (Succ f) (TokKwNewtype : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep dnm ts1) -> case parseParams f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep params ts2) -> case expectTok TokEq ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case parseUpperName ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cname ts4) -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep repTy ts5) -> case expectTok TokSemi ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk ts6 -> case parseDecls f ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep more ts7) ->
                                ParseOk (MkStep (SNewDecl dnm params cname repTy : more) ts7)
parseDecls (Succ f) (TokKwFamily : ts) = case parseFamilyMode ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep mode ts0) -> case parseUpperName ts0 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep fname ts1) -> case parseParams f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep params ts2) -> case expectTok TokKwWhere ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case expectTok TokLBrace ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseFamilyRules f fname ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep rules ts5) -> case expectTok TokRBrace ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokSemi ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseDecls f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep more ts8) ->
                                        ParseOk (MkStep (SFamilyDecl fname params mode rules : more) ts8)
parseDecls _ ts = ParseOk (MkStep [] ts)

parseOptionalEqName :: Name -> List Token -> ParseResult (Step Name)
parseOptionalEqName _ (TokLBrack : TokLower eqNm : TokRBrack : ts) = ParseOk (MkStep eqNm ts)
parseOptionalEqName _ (TokLBrack : t : _) = ParseErr (ErrUnexpectedTok t)
parseOptionalEqName _ (TokLBrack : []) = ParseErr ErrUnexpectedEof
parseOptionalEqName fnm ts = ParseOk (MkStep (defaultEqName fnm) ts)

parseDefs :: Nat -> List Token -> ParseResult (Step (List SDef))
parseDefs Zero _ = ParseErr ErrParseFuel
parseDefs (Succ f) (TokKwDef : ts) = case parseLowerName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fnm ts1) -> case expectTok TokColonColon ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ty ts3) -> case expectTok TokEq ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseExpr f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep body ts5) -> case expectTok TokSemi ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk ts6 -> case parseDefs f ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep more ts7) -> ParseOk (MkStep (SDefOpaque fnm ty body : more) ts7)
parseDefs (Succ f) (TokKwTransparent : ts) = parseTransparentDef f ts
parseDefs (Succ f) (TokKwFun : ts) = parseTransparentDef f ts
parseDefs (Succ f) (TokKwAssume : ts) = case parseLowerName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fnm ts1) -> case expectTok TokColonColon ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ty ts3) -> case expectTok TokSemi ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseDefs f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SDefAssumed fnm ty : more) ts5)
parseDefs _ ts = ParseOk (MkStep [] ts)

parseTransparentDef :: Nat -> List Token -> ParseResult (Step (List SDef))
parseTransparentDef Zero _ = ParseErr ErrParseFuel
parseTransparentDef (Succ f) ts = case parseLowerName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fnm ts1) -> case parseOptionalEqName fnm ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep eqNm ts2) -> case expectTok TokColonColon ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case parseTy f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep ty ts4) -> case expectTok TokEq ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk ts5 -> case parseExpr f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep body ts6) -> case expectTok TokSemi ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk ts7 -> case parseDefs f ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts8) ->
                                    ParseOk (MkStep (SDefTransparent fnm eqNm ty body : more) ts8)

-- | Parse a token stream into a 'SModule'.
parseTokensModule :: List Token -> ParseResult SModule
parseTokensModule toks =
    let fuel = mul8 (Succ (lenTokens toks))
     in case parseDecls fuel toks of
            ParseErr err -> ParseErr err
            ParseOk (MkStep decls ts1) -> case parseDefs fuel ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep defs ts2) -> case eatOptionalSemi ts2 of
                    [] -> ParseOk (SModule decls defs)
                    _ -> ParseErr ErrTrailingTokens

-- | Parse a token stream into a closed 'SProgram'.
parseTokensProgram :: List Token -> ParseResult SProgram
parseTokensProgram toks =
    let fuel = mul8 (Succ (lenTokens toks))
     in case parseDecls fuel toks of
            ParseErr err -> ParseErr err
            ParseOk (MkStep decls ts1) -> case parseDefs fuel ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep defs ts2) -> case expectTok TokKwMain ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokEq ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseExpr fuel ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep entry ts5) -> case eatOptionalSemi ts5 of
                                [] -> ParseOk (SProgram decls defs entry)
                                _ -> ParseErr ErrTrailingTokens

-- | Parse a token stream into either a 'SProgram' (with @main = ...;@) or a 'SModule'.
parseTokensFile :: List Token -> ParseResult ParsedFile
parseTokensFile (TokAt : TokLower nm : ts)
    | isKw kwTarget nm = case parseIntWidth ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep width ts1) -> case expectTok TokSemi ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> parseTokensFileBody (Just width) ts2
parseTokensFile toks = parseTokensFileBody Nothing toks

-- | Parse a file body preserving its declared width alongside the surface AST.
parseTokensFileBody :: Maybe IntWidth -> List Token -> ParseResult ParsedFile
parseTokensFileBody target toks =
    let fuel = mul8 (Succ (lenTokens toks))
     in case parseDecls fuel toks of
            ParseErr err -> ParseErr err
            ParseOk (MkStep decls ts1) -> case parseDefs fuel ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep defs ts2) -> case ts2 of
                    TokKwMain : ts3 -> case expectTok TokEq ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseExpr fuel ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep entry ts5) -> case eatOptionalSemi ts5 of
                                [] ->
                                    let program = SProgram decls defs entry
                                     in case target of
                                            Nothing -> ParseOk (ParsedProgram program)
                                            Just width -> ParseOk (ParsedTargetProgram width program)
                                _ -> ParseErr ErrTrailingTokens
                    _ -> case eatOptionalSemi ts2 of
                        [] ->
                            let mdl = SModule decls defs
                             in case target of
                                    Nothing -> ParseOk (ParsedModule mdl)
                                    Just width -> ParseOk (ParsedTargetModule width mdl)
                        _ -> ParseErr ErrTrailingTokens

-- | Lex and parse raw bytes into a surface module ('SModule').
parseModule :: List Binary -> ParseResult SModule
parseModule bs = case lexBytes bs of
    ParseErr err -> ParseErr err
    ParseOk toks -> parseTokensModule toks

-- | Lex and parse raw bytes into a closed surface program ('SProgram').
parseProgram :: List Binary -> ParseResult SProgram
parseProgram bs = case lexBytes bs of
    ParseErr err -> ParseErr err
    ParseOk toks -> parseTokensProgram toks

-- | Lex and parse raw bytes into either a 'SModule' or a 'SProgram'.
parseFile :: List Binary -> ParseResult ParsedFile
parseFile bs = case lexBytes bs of
    ParseErr err -> ParseErr err
    ParseOk toks -> parseTokensFile toks
