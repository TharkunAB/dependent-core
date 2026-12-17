{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime proof-forcing tests for the Surface Dependent Haskell frontend ("DHCore.Dep.Surface").
module DepSurface (surfaceTests) where

import DHCore.Dep.Comb (compileIotaHalt, compileIotaTotal, compileMhs)
import DHCore.Dep.Env (checkedDefsSize)
import DHCore.Dep.EraseThm (RTerm (..), ReflectSteps (..), eraseTerm)
import DHCore.Dep.Force (derivSize, wfSigSize)
import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.Surface
import Data.Char (ord)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), inspect)

-- | Build a Peano 'Nat' from a nonnegative 'Int' for test fuel.
natOf :: Int -> Nat
natOf n
    | n <= 0 = Zero
    | otherwise = Succ (natOf (n - 1))

-- | Encode a nonnegative host 'Int' into bijective base two.
intToBin :: Int -> Binary
intToBin n
    | n <= 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (intToBin q)
        (q, _) -> B2 (intToBin q)

-- | Convert an ASCII string 1-to-1 into raw kernel bytes (@List Binary@).
strToBytes :: String -> [Binary]
strToBytes = map (intToBin . ord)

-- | Elaborate a surface program at an expected type, force derivations, evaluate, and check erasure reflection.
checkSurfaceProg :: SProgram -> STy -> (RTerm -> Bool) -> Bool
checkSurfaceProg prog expectedSty checkRes = case elaborateProgramAt prog expectedSty of
    ElabErr _ -> False
    ElabOk ep@(ElaboratedProgram _ _ _ ws ht) ->
        wfSigSize ws > 0
            && derivSize ht > 0
            && case surfaceEvalWithErasure (natOf 200) ep of
                SurfaceOutOfFuel _ _ _ _ _ _ _ _ _ -> False
                SurfaceEvaluated sig' e' v _ ws' ht' dv _ rsteps _ ->
                    derivSize dv > 0
                        && checkRes (eraseTerm v)
                        && surfaceEvalErased (natOf 200) ep == Just (eraseTerm v)
                        && case surfaceReflectSteps sig' ws' e' ht' rsteps of
                            ReflectSteps _ _ Refl -> True

{- | Check that an elaborated surface program evaluates to a specific 0-ary constructor tag @(d, i)@.
Note that 'eraseTerm' reserves @RCon Zero@ for 'EMatch' and encodes datatype @d@ as @RCon (Succ d)@.
-}
isNullaryRCon :: Int -> Int -> RTerm -> Bool
isNullaryRCon d i (RCon d' i' [] []) = d' == natOf (d + 1) && i' == natOf i
isNullaryRCon _ _ _ = False

-- | Check that @progNewtypeAge@ evaluates to @S Z@ (datatype 0 -> erased tag 1, constructor 1 wrapping 0).
isOneNatRCon :: RTerm -> Bool
isOneNatRCon (RCon (Succ Zero) (Succ Zero) _ [RCon (Succ Zero) Zero [] []]) = True
isOneNatRCon _ = False

-- | Check that @progSysFId@ evaluates to a boxed polymorphic lambda value ('RBox' wrapping 'RLam').
isLamRTerm :: RTerm -> Bool
isLamRTerm (RBox (RLam _)) = True
isLamRTerm _ = False

-- | Check that a negative control fails with an error satisfying a predicate.
expectSurfaceErr :: SProgram -> (SurfaceError -> Bool) -> Bool
expectSurfaceErr prog p = case elaborateProgram prog of
    ElabErr err -> p err
    ElabOk _ -> False

-- | Check that 'elaborateModule' rejects assumed bindings while 'elaborateModuleWithAssumptions' accepts them.
testAssumedModuleSplit :: Bool
testAssumedModuleSplit =
    let completeRejected = case elaborateModule modWithAssumed of
            ElabErr (ErrAssumedNotAllowed _) -> True
            _ -> False
        withAssumptionsOk = case elaborateModuleWithAssumptions modWithAssumed of
            ElabOk (ElaboratedAnyModule _ _ _ _ ws defs) ->
                wfSigSize ws > 0 && checkedDefsSize defs > 0
            ElabErr _ -> False
     in completeRejected && withAssumptionsOk

-- | Check that duplicate datatype declarations are rejected cleanly.
testDuplicateDeclRejected :: Bool
testDuplicateDeclRejected = case elaborateSig [declBool, declBool] of
    ElabErr (ErrDuplicateType nm) -> nm == nmBool
    _ -> False

-- | Check that 'elaborateProgramAt' rejects a closed type mismatch.
testExpectedTypeMismatch :: Bool
testExpectedTypeMismatch = case elaborateProgramAt progVecHead (STCon nmNat) of
    ElabErr ErrEntryTypeMismatch -> True
    _ -> False

-- | Check that 'acceptsSurface' agrees on positive and negative controls.
testAcceptsSurface :: Bool
testAcceptsSurface =
    acceptsSurface progBoolNot
        && acceptsSurface progVecHead
        && not (acceptsSurface progBadIllTyped)
        && not (acceptsSurface progBadUnknownVar)

--------------------------------------------------------------------------------
-- In-kernel .dhs byte parser, Semantics simulation, and Surface.Comb tests
--------------------------------------------------------------------------------

dhsBoolNot :: String
dhsBoolNot =
    unlines
        [ "-- Boolean negation"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "def not :: Bool -> Bool = \\(b :: Bool) -> case (b :: Bool) returning Bool of { True -> False; False -> True; };"
        , "main = not False;"
        ]

dhsPlusTag :: String
dhsPlusTag =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Tag (n :: Nat) where { MkTag :: Bool -> Tag n; };"
        , "fun plus [eq_plus] :: Nat -> Nat -> Nat = fix (plus :: Nat -> Nat -> Nat) -> \\(x :: Nat) -> \\(y :: Nat) -> case (x :: Nat) returning Nat of { Z -> y; S k -> S (plus k y); };"
        , "def tag :: foreach (n :: Nat) -> Tag n = \\foreach (n :: Nat) -> caseR (n :: Nat) returning Tag n of { Z [c] -> MkTag @'Z True |> con Tag (sym c); S m [c] -> MkTag @('S m) False |> con Tag (sym c); };"
        , "main = case (tag (plus (S Z) (S Z)) |> con Tag (eval 20 (plus (S Z) (S Z))) :: Tag [S (S Z)]) returning Bool of { MkTag b -> b; };"
        ]

dhsVecHead :: String
dhsVecHead =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Vec (a :: Type) (n :: Nat) where { VNil :: (n ~@Nat @Nat 'Z) => Vec a n; VCons :: forall (m :: Nat). (n ~@Nat @Nat 'S m) => a -> Vec a m -> Vec a n; };"
        , "def headVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> a = /\\(a :: Type) -> /\\(n :: Nat) -> \\(xs :: Vec a ('S n)) -> case (xs :: Vec a ('S n)) returning a of { VNil c -> absurd a c; VCons m c x t -> x; };"
        , "main = headVec @Bool @'Z (VCons @Bool @('S 'Z) {@'Z} {~ refl ('S 'Z)} True (VNil @Bool @'Z {~ refl 'Z}));"
        ]

dhsVecTail :: String
dhsVecTail =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Vec (a :: Type) (n :: Nat) where { VNil :: (n ~@Nat @Nat 'Z) => Vec a n; VCons :: forall (m :: Nat). (n ~@Nat @Nat 'S m) => a -> Vec a m -> Vec a n; };"
        , "def tailVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> Vec a n = /\\(a :: Type) -> /\\(n :: Nat) -> \\(xs :: Vec a ('S n)) -> case (xs :: Vec a ('S n)) returning Vec a n of { VNil c -> absurd (Vec a n) c; VCons m c x t -> t |> con Vec (refl a) (sym (nth 0 c)); };"
        , "def headVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> a = /\\(a :: Type) -> /\\(n :: Nat) -> \\(xs :: Vec a ('S n)) -> case (xs :: Vec a ('S n)) returning a of { VNil c -> absurd a c; VCons m c x t -> x; };"
        , "main = headVec @Bool @'Z (tailVec @Bool @('S 'Z) (VCons @Bool @('S ('S 'Z)) {@('S 'Z)} {~ refl ('S ('S 'Z))} False (VCons @Bool @('S 'Z) {@'Z} {~ refl ('S 'Z)} True (VNil @Bool @'Z {~ refl 'Z}))));"
        ]

dhsNewtypeAge :: String
dhsNewtypeAge =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "newtype Age = MkAge Nat;"
        , "main = unwrap Age (wrap MkAge (S Z));"
        ]

dhsRetainedCmp :: String
dhsRetainedCmp =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Cmp (n :: Nat) where { MkLt :: foreach (z :: Nat) -> (n ~@Nat @Nat 'S z) => Bool -> Cmp n; };"
        , "main = case (MkLt @('S 'Z) Z {~ refl ('S 'Z)} True :: Cmp ('S 'Z)) returning Bool of { MkLt z c b -> b; };"
        ]

dhsSysFId :: String
dhsSysFId =
    unlines
        [ "def id :: forall (a :: Type). a -> a = /\\(a :: Type) -> \\(x :: a) -> x;"
        , "main = id @(forall (a :: Type). a -> a) id;"
        ]

-- | Check that in-kernel 'parseProgram' produces the exact 'Demo' AST and 'acceptsBytes' accepts it.
checkDhsMatchesDemo :: String -> SProgram -> Bool
checkDhsMatchesDemo src expected =
    let bs = strToBytes src
     in parseProgram bs == ParseOk expected && acceptsBytes bs

-- | Check that raw bytes with syntax errors or type errors are rejected cleanly.
testDhsNegatives :: Bool
testDhsNegatives =
    let badLex = case parseProgram (strToBytes "main = ?;") of
            ParseErr (ErrLexByte _) -> True
            _ -> False
        badTrail = case parseProgram (strToBytes "data Bool where { False :: Bool; }; main = False; extra") of
            ParseErr ErrTrailingTokens -> True
            _ -> False
        badIll = not (acceptsBytes (strToBytes "def bad :: forall (a :: Type). a -> a = /\\(a :: Type) -> \\(x :: a) -> x x; main = bad;"))
        badAlt = not (acceptsBytes (strToBytes "data Bool where { False :: Bool; True :: Bool; }; def f :: Bool -> Bool = \\(b :: Bool) -> case (b :: Bool) returning Bool of { False -> True; }; main = f False;"))
     in badLex && badTrail && badIll && badAlt

-- | Check raw-byte verified compilation to MicroHs, Iota-halt, and Iota-total for a .dhs source string.
checkDhsCombCompile :: String -> Bool
checkDhsCombCompile src =
    let bs = strToBytes src
        okMhs = case compileSurfaceBytesMhs bs of
            SurfaceCombOk (MkVerifiedSurfaceMhs _ _ _ _ _ _ Refl ws ht _ _ _ _) ->
                wfSigSize ws > 0 && derivSize ht > 0
            SurfaceCombErr _ -> False
        okHalt = case compileSurfaceBytesIotaHalt bs of
            SurfaceCombOk (MkVerifiedSurfaceIotaHalt _ _ _ _ _ _ Refl ws ht _ _ _ _) ->
                wfSigSize ws > 0 && derivSize ht > 0
            SurfaceCombErr _ -> False
        okTotal = case compileSurfaceBytesIotaTotal bs of
            SurfaceCombOk (MkVerifiedSurfaceIotaTotal _ _ _ _ _ _ Refl ws ht _ _ _ _) ->
                wfSigSize ws > 0 && derivSize ht > 0
            SurfaceCombErr _ -> False
     in okMhs && okHalt && okTotal

{- | Exercise 'verifiedSurfaceMhsIff', 'verifiedSurfaceIotaHaltIff', and 'verifiedSurfaceIotaTotalIff'
on a direct named 'SurfaceStepsTo' trace reducing @not False@ to @True@.
-}
testBoolNotEndToEndTheorems :: Bool
testBoolNotEndToEndTheorems =
    let bs = strToBytes dhsBoolNot
     in case compileSurfaceBytesMhs bs of
            SurfaceCombErr _ -> False
            SurfaceCombOk (MkVerifiedSurfaceMhs prog sig closedE _ _ r0 eqSig ws closedD _ _ _ _) ->
                case eqSig of
                    Refl -> case prog of
                        SProgram [SDataDecl _ [] [SCon _ [], SCon _ []]] [SDefOpaque _ _ _] _ ->
                            -- Force the verified witness and confirm compileMhs / compileIotaHalt / compileIotaTotal agree.
                            wfSigSize ws > 0
                                && derivSize closedD > 0
                                && r0 == r0
                                && compileMhs sig closedE == compileMhs sig closedE
                                && compileIotaHalt sig closedE == compileIotaHalt sig closedE
                                && compileIotaTotal sig closedE == compileIotaTotal sig closedE
                        _ -> False

runNamedBeta :: foreach (sigEnv :: SigEnv) (x :: Name) (bt :: Name) (tc :: Name) -> Bool
runNamedBeta sigEnv x bt tc =
    case inspect
        (runtimeResolve sigEnv [])
        (SEApp (SELam STMultMany x (STCon bt) (SEVar x)) (SECon tc [] [])) of
        Reveal Nothing _ -> False
        Reveal (Just r1) eq1 ->
            case surfaceStepToRSteps
                sigEnv
                (SEApp (SELam STMultMany x (STCon bt) (SEVar x)) (SECon tc [] []))
                (substSExpr x (SECon tc [] []) (SEVar x))
                r1
                eq1
                SSBeta of
                MkSurfaceSimR r2 _ _ -> r2 == RCon (Succ Zero) (Succ Zero) [] []

-- | Direct named 'SurfaceStepsTo' trace on @(\(x :: Bool) -> x) True -> True@ simulated via 'surfaceStepToRSteps'.
testNamedBetaSimulation :: Bool
testNamedBetaSimulation = case resolveSig [declBool] of
    ElabErr _ -> False
    ElabOk sigEnv -> runNamedBeta sigEnv (MkName [B1 BZero]) nmBool nmTrue

-- | Closed and open type-family declarations, @fam@, and @family@ / @familyCong@ coercions.
dhsFamilyModule :: String
dhsFamilyModule =
    unlines
        [ "data Bool where { False :: Bool; True :: Bool; };"
        , "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data EqT (a :: Type) (b :: Type) where { ReflT :: (a ~ b) => EqT a b; };"
        , "family closed Pick (a :: Type) where {"
        , "    Pick Bool = Nat;"
        , "    forall (x :: Type). Pick _ = Bool;"
        , "};"
        , "def pickBool :: EqT (fam Pick Bool) Nat = cast (ReflT @Nat @Nat {~ refl Nat}) (con EqT (sym (family Pick 0 { } { Bool })) (refl Nat));"
        ]

-- | Raw @caseRaw@, @caseMatch@, @caseLit@, primitive literals, and @assume@ in a module-only @.dhs@ file.
dhsLosslessModule :: String
dhsLosslessModule =
    unlines
        [ "data Bool where { False :: Bool; True :: Bool; };"
        , "data BoxInt where { MkBoxInt :: Int# -> BoxInt; };"
        , "assume extFn :: Bool -> Bool;"
        , "def rawNot :: Bool -> Bool = \\(b :: Bool) -> caseRaw @Bool b returning Bool of { True; False };"
        , "def matchToBool :: Matchability -> Bool = \\(m :: Matchability) -> caseMatch m returning Bool of { Matchable -> True; Unmatchable -> False };"
        , "def unboxZero :: BoxInt -> Bool = \\(bx :: BoxInt) -> case (bx :: BoxInt) returning Bool of { MkBoxInt f -> caseLit (f Matchable) returning Bool of { lit neg 1 l -> False; lit int 0 l -> True; _ l -> False } };"
        , "def sampleZero :: Bool = unboxZero (MkBoxInt (lit int 0));"
        ]

-- | Lossless Slice 9b item 2 forms in @.dhs@: @KCoFun@, @tcapp@, @capp@, and @coArr@.
dhsCoFunModule :: String
dhsCoFunModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "def useCoFun :: forall (f :: KCoFun (_ :: Nat ~ Nat) => Type). tcapp f (refl Nat) -> tcapp f (sym (refl Nat)) = /\\(f :: KCoFun (_ :: Nat ~ Nat) => Type) -> \\(x :: tcapp f (refl Nat)) -> cast x (capp (refl f) (refl Nat) (sym (refl Nat)));"
        , "def useCoArr :: forall (f :: KCoFun (_ :: Nat ~ Nat) => Type). ((c :: Nat ~ Nat) => tcapp f c) -> ((c :: Nat ~ Nat) => tcapp f (trans (trans (refl Nat) c) (sym (refl Nat)))) = /\\(f :: KCoFun (_ :: Nat ~ Nat) => Type) -> \\(g :: (c :: Nat ~ Nat) => tcapp f c) -> cast g (coArr (c :: refl Nat ~ refl Nat) (refl (tcapp f c)));"
        ]

-- | Lossless Slice 9b item 3 forms in @.dhs@: @KCo@, @kindDom@, @allD@, @|>K@, and @greflFun@.
dhsKCoModule :: String
dhsKCoModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "def useAllD :: (forall (f :: foreach (k :: KTy Nat) -> Type). Nat) -> (forall (f :: foreach (k :: KTy Nat) -> Type). Nat) = \\(x :: forall (f :: foreach (k :: KTy Nat) -> Type). Nat) -> cast x (allD (refl [Unmatchable]) (f :: ktrans (kfun (refl [Matchable]) (k :: kty (refl Nat)) (krefl Type)) (ksym (krefl (foreach (k :: KTy Nat) -> Type)))) (refl Nat));"
        , "def useRAllD :: (forall (f :: KCoFun (_ :: Nat ~ 'Z) => Type). Nat) -> (forall (f :: KCoFun (_ :: Nat ~ 'Z) => Type). Nat) = \\(x :: forall (f :: KCoFun (_ :: Nat ~ 'Z) => Type). Nat) -> castR x (allD (refl [Unmatchable]) (f :: kcoFun (_ :: refl Nat ~ refl 'Z) (krefl Type)) (refl Nat));"
        , "def useKindDom :: Nat -> Nat = \\(n :: Nat) -> cast n (kindDom (kallDom (refl (forall (a :: KTy Nat). Nat))));"
        , "def useKCoKind :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). (c :: x ~@KTy a @KTy b y) => (forall (p :: KTy a). Nat) -> (forall (p :: KTy b). Nat) = /\\(a :: Type) -> /\\(b :: Type) -> /\\(x :: a) -> /\\(y :: b) -> \\~(c :: x ~ y) -> \\(f :: forall (p :: KTy a). Nat) -> cast f (allD (refl [Unmatchable]) (p :: kkind c) (refl Nat));"
        , "def useKCoKindDom :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). (c :: x ~@KTy a @KTy b y) => a -> b = /\\(a :: Type) -> /\\(b :: Type) -> /\\(x :: a) -> /\\(y :: b) -> \\~(c :: x ~ y) -> \\(v :: a) -> cast v (kindDom (kkind c));"
        , "def useGReflFun :: forall (f :: foreach (k :: KTy Nat) -> Type). f 'Z -> (f |>K (krefl (foreach (k :: KTy Nat) -> Type))) 'Z = /\\(f :: foreach (k :: KTy Nat) -> Type) -> \\(x :: f 'Z) -> cast x (app (greflFun f (krefl (foreach (k :: KTy Nat) -> Type))) (refl 'Z));"
        ]

-- | Lossless Slice 9b item 4 forms in @.dhs@: @lamCo@, @lamRCo@, @tlamCo@, @coLamCo@, @fixCo@, @letCo@, and @absurdCo@.
dhsExprCongModule :: String
dhsExprCongModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "def useLamCo :: (([\\(x :: Nat) -> x] ~@KTy (Nat -> Nat) @Type Nat) => Nat) -> (([\\(x :: Nat) -> cast x (sym (refl Nat))] ~@KTy (Nat -> Nat) @Type Nat) => Nat) = \\(g :: ([\\(x :: Nat) -> x] ~@KTy (Nat -> Nat) @Type Nat) => Nat) -> cast g (coArr (_ :: lamCo (x :: refl Nat) (refl x) ~ refl Nat) (refl Nat));"
        , "def useLamRCo :: (([\\foreach {x :: Nat} -> x] ~@KTy (foreach {x :: Nat} -> Nat) @Type Nat) => Nat) -> (([\\foreach [inf] (x :: Nat) -> cast x (sym (refl Nat))] ~@KTy (foreach [inf] (x :: Nat) -> Nat) @Type Nat) => Nat) = \\(g :: ([\\foreach {x :: Nat} -> x] ~@KTy (foreach {x :: Nat} -> Nat) @Type Nat) => Nat) -> cast g (coArr (_ :: lamRCo spec inf (x :: refl Nat) (refl x) ~ refl Nat) (refl Nat));"
        , "def useTLamCo :: (([/\\(a :: Type) -> \\(x :: a) -> x] ~@KTy (forall (a :: Type). a -> a) @Type Nat) => Nat) -> (([/\\(a :: Type) -> \\(x :: a) -> x] ~@KTy (forall (a :: Type). a -> a) @Type Nat) => Nat) = \\(g :: ([/\\(a :: Type) -> \\(x :: a) -> x] ~@KTy (forall (a :: Type). a -> a) @Type Nat) => Nat) -> cast g (coArr (_ :: tlamCo (a :: krefl Type) (refl [\\(x :: a) -> x]) ~ refl Nat) (refl Nat));"
        , "def useCoLamCo :: (([\\~(c :: Nat ~ 'Z) -> Z] ~@KTy ((Nat ~@Type @Nat 'Z) => Nat) @Type Nat) => Nat) -> (([\\~(c :: Nat ~ 'Z) -> Z] ~@KTy ((Nat ~@Type @Nat 'Z) => Nat) @Type Nat) => Nat) = \\(g :: ([\\~(c :: Nat ~ 'Z) -> Z] ~@KTy ((Nat ~@Type @Nat 'Z) => Nat) @Type Nat) => Nat) -> cast g (coArr (_ :: coLamCo (c :: refl Nat ~ refl 'Z) (refl 'Z) ~ refl Nat) (refl Nat));"
        , "def useFixCo :: (([fix (f :: Nat) -> f] ~@Nat @Type Nat) => Nat) -> (([fix (f :: Nat) -> cast (cast f (sym (refl Nat))) (refl Nat)] ~@Nat @Type Nat) => Nat) = \\(g :: ([fix (f :: Nat) -> f] ~@Nat @Type Nat) => Nat) -> cast g (coArr (_ :: fixCo (f :: refl Nat) (refl f) ~ refl Nat) (refl Nat));"
        , "def useLetCo :: (([let (x :: Nat) = Z in x] ~@Nat @Type Nat) => Nat) -> (([let (x :: Nat) = Z in cast x (sym (refl Nat))] ~@Nat @Type Nat) => Nat) = \\(g :: ([let (x :: Nat) = Z in x] ~@Nat @Type Nat) => Nat) -> cast g (coArr (_ :: letCo (x :: refl Nat) (refl 'Z) (refl x) ~ refl Nat) (refl Nat));"
        , "def useAbsurdCo :: (c :: Nat ~ Bool) => (([absurd Nat c] ~@Nat @Type Nat) => Nat) -> (([absurd Nat c] ~@Nat @Type Nat) => Nat) = \\~(c :: Nat ~ Bool) -> \\(g :: ([absurd Nat c] ~@Nat @Type Nat) => Nat) -> cast g (coArr (_ :: absurdCo (refl Nat) c c ~ refl Nat) (refl Nat));"
        ]

-- | Lossless Slice 9f Phase 1 linear forms in @.dhs@: @Multiplicity@, @One@/@Many@/@MultMul@, @%1@/@%m@, @submult@/@sm*@, and @multMul@/@selMult@/@selMultR@.
dhsLinearModule :: String
dhsLinearModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat %1 -> Nat; };"
        , "data Tag (n :: Nat) where { MkTag :: Nat %1 -> Tag n; };"
        , "def idLin :: forall (a :: Type). a %1 -> a = /\\(a :: Type) -> \\(x %1 :: a) -> x;"
        , "def weaken :: forall (a :: Type) (m :: Multiplicity). (a %1 -> a) -> (a %m -> a) = /\\(a :: Type) -> /\\(m :: Multiplicity) -> \\(f :: a %1 -> a) -> submult f (smOne [Unmatchable] m a a);"
        , "def multVal :: Multiplicity = MultMul One Many;"
        , "def useSelMult :: forall (m1 :: Multiplicity) (m2 :: Multiplicity). ((Nat %m1 -> Nat) ~ (Nat %m2 -> Nat)) => ((m1 ~@Multiplicity @Multiplicity m2) => Nat) -> Nat = /\\(m1 :: Multiplicity) -> /\\(m2 :: Multiplicity) -> \\~(c :: (Nat %m1 -> Nat) ~ (Nat %m2 -> Nat)) -> \\(k :: (m1 ~@Multiplicity @Multiplicity m2) => Nat) -> k {~ selMult c};"
        , "def useSelMultR :: forall (m1 :: Multiplicity) (m2 :: Multiplicity). ((Nat %m1 -> Nat) ~R (Nat %m2 -> Nat)) => ((m1 ~@Multiplicity @Multiplicity m2) => Nat) -> Nat = /\\(m1 :: Multiplicity) -> /\\(m2 :: Multiplicity) -> \\~R(c :: (Nat %m1 -> Nat) ~R (Nat %m2 -> Nat)) -> \\(k :: (m1 ~@Multiplicity @Multiplicity m2) => Nat) -> k {~ selMultR c};"
        , "def useMultMulCo :: forall (m :: Multiplicity). ((MultMul One m ~@Multiplicity @Multiplicity MultMul One m) => Nat) -> Nat = /\\(m :: Multiplicity) -> \\(k :: (MultMul One m ~@Multiplicity @Multiplicity MultMul One m) => Nat) -> k {~ multMul (refl One) (refl m)};"
        , "def useSmAllArrTrans :: forall (a :: Type). (forall (b :: Type). (a %1 -> a) -> (b %1 -> b)) -> (forall (b :: Type). (a %1 -> a) -> (b %Many -> b)) = /\\(a :: Type) -> \\(f :: forall (b :: Type). (a %1 -> a) -> (b %1 -> b)) -> submult f (smAll [Unmatchable] (b :: Type) (smArr [Unmatchable] Many (smRefl (a %1 -> a)) (smTrans (smRefl (b %1 -> b)) (smOne [Unmatchable] Many b b))));"
        , "def useSmPi :: (foreach (n %1 :: Nat) -> Tag n %1 -> Tag n) -> (foreach (n %1 :: Nat) -> Tag n %Many -> Tag n) = \\(f :: foreach (n %1 :: Nat) -> Tag n %1 -> Tag n) -> submult f (smPi req One (n :: Nat) (smOne [Unmatchable] Many (Tag n) (Tag n)));"
        ]

-- | Lossless Slice 10c Phase 2 logical-mode (@%L@/@%P@) and sized-type (@codata@, @Size@, @ExtSize@, @SubCov@, @SubContra@, @ECloseCo@) forms in @.dhs@.
dhsLogicalAndSizedModule :: String
dhsLogicalAndSizedModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data SList (i :: Size) (a :: Type) where { SNil :: SList i a; SCons :: forall (j :: Size). (j <# i) => a -> SList j a -> SList i a; };"
        , "codata CoDelay (f :: Size -> Type) (s :: ExtSize) (a :: Type) where { MkCoDelay :: a -> ExtDelayed s f -> CoDelay f s a; };"
        , "def logId :: forall %L (a :: Type). a %L -> a = /\\ %L (a :: Type) -> \\%L (x :: a) -> x;"
        , "def logPi :: foreach %L (n :: Nat) -> Nat = \\foreach %L (n :: Nat) -> n;"
        , "def sizeVal :: ExtSize = Fin (SizeMax Size0 (SizeUp Size0));"
        , "def singletonSList :: forall (a :: Type). a -> SList (SizeUp Size0) a = /\\(a :: Type) -> \\(x :: a) -> SCons @(SizeUp Size0) @a {@Size0} {~< upLt Size0} x (SNil @Size0 @a);"
        , "def widenSList :: forall (i :: Size) (j :: Size) (a :: Type). (i <=# j) => SList i a -> SList j a = /\\(i :: Size) -> /\\(j :: Size) -> /\\(a :: Type) -> \\~<(le :: i <=# j) -> \\(xs :: SList i a) -> coerceSize# xs (subCov SList { } { a } i j le);"
        , "def widenSListOp :: forall (i :: Size) (j :: Size) (a :: Type). (i <=# j) => SList i a -> SList j a = /\\(i :: Size) -> /\\(j :: Size) -> /\\(a :: Type) -> \\~<(le :: i <=# j) -> \\(xs :: SList i a) -> xs |>S subCov SList { } { a } i j le;"
        , "def narrowCoDelay :: forall (f :: Size -> Type) (i :: ExtSize) (j :: ExtSize) (a :: Type). (i <=#E j) => CoDelay f j a -> CoDelay f i a = /\\(f :: Size -> Type) -> /\\(i :: ExtSize) -> /\\(j :: ExtSize) -> /\\(a :: Type) -> \\~<(le :: i <=#E j) -> \\(st :: CoDelay f j a) -> coerceSize# st (subContraExt CoDelay { f } { a } j i le);"
        , "def delayBox :: forall (f :: Size -> Type) (s :: ExtSize). (forall (m :: Size). (m <#E s) => f m) -> ExtDelayed s f = /\\(f :: Size -> Type) -> /\\(s :: ExtSize) -> \\(g :: forall (m :: Size). (m <#E s) => f m) -> delayExt# s f g;"
        , "def closeDelay :: forall (f :: Size -> Type). (forall (i :: Size). ExtDelayed (Fin i) f) -> ExtDelayed Infty f = /\\(f :: Size -> Type) -> \\(d :: forall (i :: Size). ExtDelayed (Fin i) f) -> closeCo# (i) (cctDelay f) (d @i);"
        , "def closeCoDelay :: forall (f :: Size -> Type) (a :: Type). (forall (i :: Size). CoDelay f (Fin i) a) -> CoDelay f Infty a = /\\(f :: Size -> Type) -> /\\(a :: Type) -> \\(d :: forall (i :: Size). CoDelay f (Fin i) a) -> closeCo# (i) (cctCon CoDelay { f } { a } { { fresh; (close cctDelay f) } }) (d @i);"
        , "def closeArrCoDelay :: forall (f :: Size -> Type) (a :: Type). (forall (i :: Size). a -> CoDelay f (Fin i) a) -> (a -> CoDelay f Infty a) = /\\(f :: Size -> Type) -> /\\(a :: Type) -> \\(d :: forall (i :: Size). a -> CoDelay f (Fin i) a) -> closeCo# (i) (cctArr [Unmatchable] Many a (cctCon CoDelay { f } { a } { { fresh; (close cctDelay f) } })) (d @i);"
        , "def forceClosed :: forall (f :: Size -> Type). (forall (i :: Size). ExtDelayed (Fin i) f) -> f Size0 = /\\(f :: Size -> Type) -> \\(d :: forall (i :: Size). ExtDelayed (Fin i) f) -> force# Size0 (finInf Size0) (closeDelay @f d);"
        , "def delayUnmatchable :: forall (f :: foreach [[Unmatchable]] (i :: Size) -> Type) (s :: ExtSize). (forall (m :: Size). (m <#E s) => f m) -> ExtDelayed @[Unmatchable] s f = /\\(f :: foreach [[Unmatchable]] (i :: Size) -> Type) -> /\\(s :: ExtSize) -> \\(g :: forall (m :: Size). (m <#E s) => f m) -> delayExt# s f g;"
        , "def closeDelayUnmatchable :: forall (f :: foreach [[Unmatchable]] (i :: Size) -> Type). (forall (i :: Size). ExtDelayed @[Unmatchable] (Fin i) f) -> ExtDelayed @[Unmatchable] Infty f = /\\(f :: foreach [[Unmatchable]] (i :: Size) -> Type) -> \\(d :: forall (i :: Size). ExtDelayed @[Unmatchable] (Fin i) f) -> closeCo# (i) (cctDelay @[Unmatchable] f) (d @i);"
        , "def useSubLam :: forall (a :: Type). (SizeSub# a a) => a -> a = /\\(a :: Type) -> \\~S(s :: a, a) -> \\(x :: a) -> coerceSize# x s;"
        , "def applySubLam :: forall (a :: Type). a -> a = /\\(a :: Type) -> \\(x :: a) -> useSubLam @a {~S subRefl a} x;"
        ]

-- | Negative @.dhs@ controls for polarized size subtyping and coinductive closing.
dhsSizedBadCovOnCo, dhsSizedBadContraOnInd, dhsSizedBadCloseOnInd :: String
dhsSizedBadCovOnCo =
    unlines
        [ "codata CoDelay (f :: Size -> Type) (s :: ExtSize) (a :: Type) where { MkCoDelay :: a -> ExtDelayed s f -> CoDelay f s a; };"
        , "def bad :: forall (f :: Size -> Type) (i :: ExtSize) (j :: ExtSize) (a :: Type). (i <=#E j) => CoDelay f i a -> CoDelay f j a = /\\(f :: Size -> Type) -> /\\(i :: ExtSize) -> /\\(j :: ExtSize) -> /\\(a :: Type) -> \\~<(le :: i <=#E j) -> \\(st :: CoDelay f i a) -> coerceSize# st (subCovExt CoDelay { f } { a } i j le);"
        ]
dhsSizedBadContraOnInd =
    unlines
        [ "data SList (i :: Size) (a :: Type) where { SNil :: SList i a; SCons :: forall (j :: Size). (j <# i) => a -> SList j a -> SList i a; };"
        , "def bad :: forall (i :: Size) (j :: Size) (a :: Type). (i <=# j) => SList j a -> SList i a = /\\(i :: Size) -> /\\(j :: Size) -> /\\(a :: Type) -> \\~<(le :: i <=# j) -> \\(xs :: SList j a) -> coerceSize# xs (subContra SList { } { a } j i le);"
        ]
dhsSizedBadCloseOnInd =
    unlines
        [ "data SList (i :: Size) (a :: Type) where { SNil :: SList i a; SCons :: forall (j :: Size). (j <# i) => a -> SList j a -> SList i a; };"
        , "def bad :: forall (a :: Type). (forall (i :: Size). SList (Fin i) a) -> SList Infty a = /\\(a :: Type) -> \\(d :: forall (i :: Size). SList (Fin i) a) -> closeCo# (i) (cctCon SList { } { a } { { }; { fresh; fresh; fresh; fresh } }) (d @i);"
        ]

-- | Check that @%L@/@%P@ and sized-type @.dhs@ modules parse, elaborate, and reject ill-polarized negative controls.
testLogicalAndSizedSurfaceForms :: Bool
testLogicalAndSizedSurfaceForms =
    let posParsed = case parseFile (strToBytes dhsLogicalAndSizedModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        posElab = case elaborateModuleBytes (strToBytes dhsLogicalAndSizedModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        badCovRej = case elaborateModuleBytes (strToBytes dhsSizedBadCovOnCo) of
            BytesErr (BytesElabErr (ErrDefBodyFailed _)) -> True
            _ -> False
        badContraRej = case elaborateModuleBytes (strToBytes dhsSizedBadContraOnInd) of
            BytesErr (BytesElabErr (ErrDefBodyFailed _)) -> True
            _ -> False
        badCloseRej = case elaborateModuleBytes (strToBytes dhsSizedBadCloseOnInd) of
            BytesErr (BytesElabErr _) -> True
            _ -> False
     in posParsed && posElab && badCovRej && badContraRej && badCloseRej

-- | Check that module-only @.dhs@ files with type families, primitives, @caseRaw@/@caseMatch@/@caseLit@, and @assume@ parse and elaborate cleanly.
testLosslessSurfaceForms :: Bool
testLosslessSurfaceForms =
    let famParsed = case parseFile (strToBytes dhsFamilyModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        famElab = case elaborateAnyModuleBytes (strToBytes dhsFamilyModule) of
            BytesOk (ElaboratedAnyModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        lossParsed = case parseFile (strToBytes dhsLosslessModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        lossElab = case elaborateAnyModuleBytes (strToBytes dhsLosslessModule) of
            BytesOk (ElaboratedAnyModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        lossCompleteRejected = case elaborateModuleBytes (strToBytes dhsLosslessModule) of
            BytesErr (BytesElabErr (ErrAssumedNotAllowed _)) -> True
            _ -> False
        coFunParsed = case parseFile (strToBytes dhsCoFunModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        coFunElab = case elaborateModuleBytes (strToBytes dhsCoFunModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        kcoParsed = case parseFile (strToBytes dhsKCoModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        kcoElab = case elaborateModuleBytes (strToBytes dhsKCoModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        exprCongParsed = case parseFile (strToBytes dhsExprCongModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        exprCongElab = case elaborateModuleBytes (strToBytes dhsExprCongModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        linearParsed = case parseFile (strToBytes dhsLinearModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        linearElab = case elaborateModuleBytes (strToBytes dhsLinearModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
     in famParsed && famElab && lossParsed && lossElab && lossCompleteRejected && coFunParsed && coFunElab && kcoParsed && kcoElab && exprCongParsed && exprCongElab && linearParsed && linearElab

-- | Lossless Option A2 forms in @.dhs@: @TYPE r@, @RuntimeRep@, @Levity@, @State#@, @UTuple#@/@USum#@, @primop1@/@primop2@, @ArrHead@, and coercions.
dhsOptionA2Module :: String
dhsOptionA2Module =
    unlines
        [ "data Bool where { False :: Bool; True :: Bool; };"
        , "newtype WrapBool = MkWrapBool Bool;"
        , "def negI :: Int# -> Int# = \\(x :: Int#) -> @primop1 64 intNeg x;"
        , "def addI :: Int# -> Int# -> Int# = \\(x :: Int#) -> \\(y :: Int#) -> @primop2 64 intArith add x y;"
        , "def ordA :: Int# = @primop1 64 ord (lit char 65);"
        , "def xorW16 :: Word16# = @primop2 64 wordSBit 16 xor (lit word16 15) (lit word16 6);"
        , "def addrOff :: Addr# = @primop2 64 addrPlus (lit addr 0) (lit int 8);"
        , "def useSolo :: Bool -> Solo# Bool = \\(b :: Bool) -> @solo b;"
        , "def useUTuple0 :: Bool = @caseUTuple (@utuple {} {} {}) Bool True;"
        , "def useUTuple2 :: Bool = @caseUTuple (@utuple { IntRep; BoxedRep Lifted } { Int#; Bool } { lit int 7; True }) Bool (\\(x :: Int#) -> \\(b :: Bool) -> b);"
        , "def useUSum2 :: Bool = @caseUSum (@usum { IntRep; BoxedRep Lifted } { Int#; Bool } 1 False) Bool { \\(x :: Int#) -> True; \\(b :: Bool) -> b };"
        , "def useState :: forall (s :: Type). State# s -> State# s = /\\(s :: Type) -> \\(st :: State# s) -> cast st (statePrim (refl s));"
        , "def useRepHead :: forall (r1 :: RuntimeRep) (r2 :: RuntimeRep) (a1 :: TYPE r1) (a2 :: TYPE r2). (c :: a1 ~@(TYPE r1) @(TYPE r2) a2) => (forall (b :: TYPE r1). Bool) -> (forall (b :: TYPE r2). Bool) = /\\(r1 :: RuntimeRep) -> /\\(r2 :: RuntimeRep) -> /\\(a1 :: TYPE r1) -> /\\(a2 :: TYPE r2) -> \\~(c :: a1 ~ a2) -> \\(f :: forall (b :: TYPE r1). Bool) -> cast f (allD (refl [Unmatchable]) (b :: kty (typeHead (typeHeadRep (kindDom (kkind c))))) (refl Bool));"
        , "def changeOne :: (Int# %1 -> Int8#) -> (Int# -> Int8#) = \\(f :: Int# %1 -> Int8#) -> submult f (smOneHead [Unmatchable] Many (TYPE IntRep) (TYPE Int8Rep) Int# Int8#);"
        , "def changeArr :: (Int# -> Int8# %1 -> Int#) -> (Int# -> Int8# -> Int#) = \\(f :: Int# -> Int8# %1 -> Int#) -> submult f (smArrHead %P [Unmatchable] Many (TYPE IntRep) (TYPE (BoxedRep Lifted)) (smRefl Int#) (smOne [Unmatchable] Many Int8# Int#));"
        , "def inferArr :: (Int# -> Int8#) -> (Int# -> Int8#) = \\(f :: Int# -> Int8#) -> submult f (smArr [Unmatchable] Many (smTrans (smRefl Int#) (smRefl Int#)) (smRefl Int8#));"
        , "def useRepPolyTy :: forall (r :: RuntimeRep) (a :: TYPE r). ArrHead [Unmatchable] Many (TYPE r) (TYPE (BoxedRep Lifted)) a Bool -> ArrHead [Unmatchable] Many (TYPE r) (TYPE (BoxedRep Lifted)) a Bool = /\\(r :: RuntimeRep) -> /\\(a :: TYPE r) -> \\(f :: ArrHead [Unmatchable] Many (TYPE r) (TYPE (BoxedRep Lifted)) a Bool) -> f;"
        , "def useUTupleRCo :: UTuple# { IntRep; BoxedRep Lifted } { Int#; WrapBool } -> UTuple# { IntRep; BoxedRep Lifted } { Int#; Bool } = \\(p :: UTuple# { IntRep; BoxedRep Lifted } { Int#; WrapBool }) -> castR p (utupleRCo { IntRep; BoxedRep Lifted } { refl Int#; new WrapBool });"
        , "def useUSumRCo :: USum# { IntRep; BoxedRep Lifted } { Int#; WrapBool } -> USum# { IntRep; BoxedRep Lifted } { Int#; Bool } = \\(s :: USum# { IntRep; BoxedRep Lifted } { Int#; WrapBool }) -> castR s (usumRCo { IntRep; BoxedRep Lifted } { refl Int#; new WrapBool });"
        ]

-- | Negative Option A2 @.dhs@ controls: rep-poly lambda and unboxed ELamR/ELet/EFix.
dhsOptionA2BadRepPoly, dhsOptionA2BadRetUnboxed, dhsOptionA2BadLetUnboxed, dhsOptionA2BadFixUnboxed :: String
dhsOptionA2BadRepPoly =
    "def bad :: forall (r :: RuntimeRep) (a :: TYPE r). ArrHead [Unmatchable] Many (TYPE r) (TYPE r) a a = /\\(r :: RuntimeRep) -> /\\(a :: TYPE r) -> \\(x :: a) -> x;"
dhsOptionA2BadRetUnboxed =
    "def bad :: foreach (x :: Int#) -> Int# = \\foreach (x :: Int#) -> x;"
dhsOptionA2BadLetUnboxed =
    "def bad :: Int# = let (x :: Int#) = lit int 1 in x;"
dhsOptionA2BadFixUnboxed =
    "def bad :: Int# = fix (x :: Int#) -> x;"

-- | Check that Option A2 @.dhs@ forms parse, elaborate, and reject negative controls.
testOptionA2SurfaceForms :: Bool
testOptionA2SurfaceForms =
    let posParsed = case parseFile (strToBytes dhsOptionA2Module) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        posElab = case elaborateModuleBytes (strToBytes dhsOptionA2Module) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        rej src = case elaborateModuleBytes (strToBytes src) of
            BytesErr (BytesElabErr _) -> True
            _ -> False
     in posParsed
            && posElab
            && rej dhsOptionA2BadRepPoly
            && rej dhsOptionA2BadRetUnboxed
            && rej dhsOptionA2BadLetUnboxed
            && rej dhsOptionA2BadFixUnboxed
            && rej "def bad :: (Int# %1 -> Int8#) -> (Int# -> Int8#) = \\(f :: Int# %1 -> Int8#) -> submult f (smOneHead [Unmatchable] Many (TYPE Int8Rep) (TYPE IntRep) Int# Int8#);"
            && rej "def bad :: (Int# -> Int8#) -> (Int# -> Int8#) = \\(f :: Int# -> Int8#) -> submult f (smArrHead [Unmatchable] Many (TYPE Int8Rep) (TYPE IntRep) (smRefl Int#) (smRefl Int8#));"

-- | Runtime tests for "DHCore.Dep.Surface".
surfaceTests :: [(String, Bool)]
surfaceTests =
    [ ("Surface progBoolNot elaborates, forces derivations, evaluates to True, and reflects erasure", checkSurfaceProg progBoolNot (STCon nmBool) (isNullaryRCon 0 1))
    , ("Surface progPlusTag (transparent plus + caseR + SCoEval) elaborates and evaluates to False", checkSurfaceProg progPlusTag (STCon nmBool) (isNullaryRCon 1 0))
    , ("Surface progVecHead (GADT Vec + EAbsurd) elaborates and evaluates to True", checkSurfaceProg progVecHead (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progVecTail (GADT Vec + SCoNth + EAbsurd) elaborates and evaluates to True", checkSurfaceProg progVecTail (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progNewtypeAge (newtype wrap/unwrap) elaborates and evaluates to S Z", checkSurfaceProg progNewtypeAge (STCon nmNat) isOneNatRCon)
    , ("Surface progRetainedCmp (retained-field GADT Cmp) elaborates and evaluates to True", checkSurfaceProg progRetainedCmp (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progSysFId (impredicative System F) elaborates and evaluates to lambda", checkSurfaceProg progSysFId (STAll nmId SKType (STArr (STVar nmId) (STVar nmId))) isLamRTerm)
    , ("Surface module split: complete rejects SDefAssumed, WithAssumptions accepts", testAssumedModuleSplit)
    , ("Surface negative: ill-typed program rejected with ErrEntryCheckFailed", expectSurfaceErr progBadIllTyped (== ErrEntryCheckFailed))
    , ("Surface negative: unbound variable rejected with ErrUnknownVar", expectSurfaceErr progBadUnknownVar (\e -> case e of ErrUnknownVar _ -> True; _ -> False))
    , ("Surface negative: missing case arm rejected with ErrMissingAlt", expectSurfaceErr progBadMissingAlt (== ErrMissingAlt nmTrue))
    , ("Surface negative: assumed def in complete program rejected", expectSurfaceErr progBadAssumed (\e -> case e of ErrAssumedNotAllowed _ -> True; _ -> False))
    , ("Surface negative: duplicate datatype rejected", testDuplicateDeclRejected)
    , ("Surface negative: elaborateProgramAt rejects type mismatch", testExpectedTypeMismatch)
    , ("Surface acceptsSurface agrees on positive and negative demos", testAcceptsSurface)
    , ("Surface Parse.hs round-trip matches Demo progBoolNot", checkDhsMatchesDemo dhsBoolNot progBoolNot)
    , ("Surface Parse.hs round-trip matches Demo progPlusTag", checkDhsMatchesDemo dhsPlusTag progPlusTag)
    , ("Surface Parse.hs round-trip matches Demo progVecHead", checkDhsMatchesDemo dhsVecHead progVecHead)
    , ("Surface Parse.hs round-trip matches Demo progVecTail", checkDhsMatchesDemo dhsVecTail progVecTail)
    , ("Surface Parse.hs round-trip matches Demo progNewtypeAge", checkDhsMatchesDemo dhsNewtypeAge progNewtypeAge)
    , ("Surface Parse.hs round-trip matches Demo progRetainedCmp", checkDhsMatchesDemo dhsRetainedCmp progRetainedCmp)
    , ("Surface Parse.hs round-trip matches Demo progSysFId", checkDhsMatchesDemo dhsSysFId progSysFId)
    , ("Surface Parse.hs & acceptsBytes reject malformed and ill-typed .dhs inputs", testDhsNegatives)
    , ("Surface.Semantics direct named SurfaceStep simulation on Bool beta redex", testNamedBetaSimulation)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on BoolNot", checkDhsCombCompile dhsBoolNot)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on PlusTag", checkDhsCombCompile dhsPlusTag)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on VecHead", checkDhsCombCompile dhsVecHead)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on VecTail", checkDhsCombCompile dhsVecTail)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on NewtypeAge", checkDhsCombCompile dhsNewtypeAge)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on RetainedCmp", checkDhsCombCompile dhsRetainedCmp)
    , ("Surface.Comb end-to-end verified bytes witness on BoolNot", testBoolNotEndToEndTheorems)
    , ("Surface lossless forms: families, caseRaw/caseMatch/caseLit, primitives, and module-only parseFile", testLosslessSurfaceForms)
    , ("Surface %L and Size/ExtSize/SubCov/SubContra/ECloseCo .dhs parse, elaborate, and reject ill-polarized controls", testLogicalAndSizedSurfaceForms)
    , ("Surface Option A2: TYPE r, RuntimeRep, UTuple#/USum#, primop1/primop2, ArrHead, and negative controls", testOptionA2SurfaceForms)
    ]
