{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone verification suite for "Data.Transformer.RASP.VM.Dependent".

Checks compile-time linear-algebraic DeltaNet RAM theorems ('dotOneHot',
'deltaReadWriteSame', 'deltaReadWriteOther', 'deltaGatedUpdateZero',
'deltaGatedUpdateOne', 'deltaWriteSelf'), hybrid 'DeltaLoopedTP' /
'DeltaLoopedDRASP' bidirectional compilation and halting stability
('compileDeltaLoopedSound', 'decompileDeltaLoopedSound',
'compileDecompileDeltaLoopedId', 'evalDeltaLoopedAfterHaltStable'), and
machine-checked general-graph GoI / Lafont Interaction Combinator VM simulation
('goiDeltaStepSimSound', 'goiDeltaRunSimSound', 'goiDeltaRunDraspSimSound',
'goiDeltaHaltStable') across @I@, @I I@, @B@, @C@, @B I I I@ (34 ports, 67
steps), @DUP@/@ERA@ multiplexing, and a non-1D cyclic wiring graph.
-}
module DepRASPVM (
    main,
    ctDotOneHot,
    ctDeltaReadWriteSame,
    ctDeltaReadWriteOther,
    ctDeltaGatedUpdateZero,
    ctDeltaWriteSelf,
    ctCompileDeltaLoopedSound,
    ctDecompileDeltaLoopedSound,
    ctEvalDeltaLoopedAfterHaltStable,
    ctGoiDeltaRunSimSound,
    ctGoiDeltaRunSimSoundCompiled,
    ctGoiDeltaRunDraspSimSoundCompiled,
    ctGoiDeltaHaltStable,
    ctGoiDeltaHaltStableCompiled,
    ctDeltaMemOverwrite,
    ctDeltaMemPreserve,
    ctNetI_R,
    ctNetII_R,
    ctNetDupEra_L,
    ctNetDupEra_R,
    ctNetCycle_4,
    ctDeltaNetIIStable,
    ctDeltaNetBIIIStable,
) where

import Control.Monad (unless)
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.List (intercalate, isInfixOf)
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Transformer.RASP.Dependent (
    CatAggKind (..),
    DRASPProg (..),
    MaskMode (..),
    PosPred (..),
    SNat (..),
    VarTy (..),
    eqFin (..),
    sseqAt (..),
 )
import Data.Transformer.RASP.Looped.Dependent (
    LoopedDRASP (..),
    LoopedTProgram (..),
    eqSSeqFin,
 )
import Data.Transformer.RASP.Tracr.Dependent (
    EmitPred (..),
    EmitProgram (..),
    EmitStmt (..),
    SlotName (..),
    emitStmtCountEq,
    toEmitProgram,
 )
import Data.Transformer.RASP.VM.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)
import System.Exit (exitFailure)

--------------------------------------------------------------------------------
-- Shared Peano naturals and singletons
--------------------------------------------------------------------------------

type N0 = Zero
type N1 = Succ N0
type N2 = Succ N1
type N5 = Succ N4
type N7 = Succ N6
type N15 = Succ (Succ (Succ (Succ (Succ N10))))
type N35 = Succ N34

s0 :: SNat N0
s0 = SZ

s2 :: SNat N2
s2 = SS (SS s0)

s3 :: SNat N3
s3 = SS s2

s4 :: SNat N4
s4 = SS s3

s5 :: SNat N5
s5 = SS s4

s7 :: SNat N7
s7 = SS (SS s5)

s15 :: SNat N15
s15 = SS (SS (SS (SS (SS (SS (SS (SS s7)))))))

s35 :: SNat N35
s35 = SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS s15)))))))))))))))))))

n0 :: Nat
n0 = Zero

n1 :: Nat
n1 = Succ n0

n2 :: Nat
n2 = Succ n1

n3 :: Nat
n3 = Succ n2

n4 :: Nat
n4 = Succ n3

n5 :: Nat
n5 = Succ n4

n6 :: Nat
n6 = Succ n5

n7 :: Nat
n7 = Succ n6

n8 :: Nat
n8 = Succ n7

n10 :: Nat
n10 = Succ (Succ n8)

n11 :: Nat
n11 = Succ n10

n16 :: Nat
n16 = plus n8 n8

n34 :: Nat
n34 = Succ (Succ (plus n16 n16))

n67 :: Nat
n67 = Succ (Succ (Succ (plus (plus n16 n16) (plus n16 n16))))

--------------------------------------------------------------------------------
-- Compile-time theorem witnesses
--------------------------------------------------------------------------------

-- | Force a propositional equality proof to 'Refl' at runtime.
forceRefl :: forall {k} {a :: k} {b :: k}. a :~: b -> Bool
forceRefl Refl = True

-- | Compile-time witness of orthogonal one-hot basis dot product ('dotOneHot').
ctDotOneHot ::
    forall {dk :: Nat}.
    foreach (sdk :: SNat dk) ->
    foreach (a :: Fin dk) ->
    foreach (b :: Fin dk) ->
    dotSInt (oneHotKey sdk a) (oneHotKey sdk b) :~: ifBoolSInt (eqFin a b) oneSInt zeroSInt
ctDotOneHot = dotOneHot

-- | Compile-time witness of DeltaNet RAM read-after-write at the same address ('deltaReadWriteSame').
ctDeltaReadWriteSame ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (a :: Fin dk) ->
    foreach (v :: Vec SInt dv) ->
    deltaRead sdk (deltaWrite sdk s a v) a :~: v
ctDeltaReadWriteSame = deltaReadWriteSame

-- | Compile-time witness of DeltaNet RAM frame preservation at distinct addresses ('deltaReadWriteOther').
ctDeltaReadWriteOther ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (a :: Fin dk) ->
    foreach (b :: Fin dk) ->
    eqFin a b :~: False ->
    foreach (v :: Vec SInt dv) ->
    deltaRead sdk (deltaWrite sdk s a v) b :~: deltaRead sdk s b
ctDeltaReadWriteOther = deltaReadWriteOther

-- | Compile-time witness of gated DeltaNet no-op retention ('deltaGatedUpdateZero').
ctDeltaGatedUpdateZero ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (k :: Vec SInt dk) ->
    foreach (v :: Vec SInt dv) ->
    deltaGatedUpdate zeroSInt s k v :~: s
ctDeltaGatedUpdateZero = deltaGatedUpdateZero

-- | Compile-time witness of self-write fixed point ('deltaWriteSelf').
ctDeltaWriteSelf ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (a :: Fin dk) ->
    deltaWrite sdk s a (deltaRead sdk s a) :~: s
ctDeltaWriteSelf = deltaWriteSelf

-- | Compile-time witness of hybrid bidirectional compilation soundness ('compileDeltaLoopedSound').
ctCompileDeltaLoopedSound ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (ddr :: DeltaLoopedDRASP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    evalDeltaLoopedTP t (compileDeltaLoopedToTP sk ddr) st :~: evalDeltaLoopedDRASP t ddr st
ctCompileDeltaLoopedSound = compileDeltaLoopedSound

-- | Compile-time witness of hybrid bidirectional decompilation soundness ('decompileDeltaLoopedSound').
ctDecompileDeltaLoopedSound ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    evalDeltaLoopedDRASP t (decompileDeltaLoopedTP sk dtp) st :~: evalDeltaLoopedTP t dtp st
ctDecompileDeltaLoopedSound = decompileDeltaLoopedSound

-- | Compile-time witness of hybrid halting stability ('evalDeltaLoopedAfterHaltStable').
ctEvalDeltaLoopedAfterHaltStable ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    stepDeltaLoopedTP dtp (evalDeltaLoopedTP t dtp st) :~: evalDeltaLoopedTP t dtp st ->
    evalDeltaLoopedTP (plus t extra) dtp st :~: evalDeltaLoopedTP t dtp st
ctEvalDeltaLoopedAfterHaltStable = evalDeltaLoopedAfterHaltStable

-- | Compile-time witness of multi-step GoI VM simulation in 'DeltaLoopedTP' ('goiDeltaRunSimSound').
ctGoiDeltaRunSimSound ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedTP t (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds)
ctGoiDeltaRunSimSound = goiDeltaRunSimSound

-- | Compile-time witness of compiled multi-step simulation ('goiDeltaRunSimSoundCompiled').
ctGoiDeltaRunSimSoundCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds)
ctGoiDeltaRunSimSoundCompiled = goiDeltaRunSimSoundCompiled

-- | Compile-time witness of compiled decompiled-DRASP simulation ('goiDeltaRunDraspSimSoundCompiled').
ctGoiDeltaRunDraspSimSoundCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedDRASP t (compileGoIVMToDeltaLoopedDRASP sm g (plus g s)) ds)
ctGoiDeltaRunDraspSimSoundCompiled = goiDeltaRunDraspSimSoundCompiled

-- | Compile-time witness of GoI VM halting stability ('goiDeltaHaltStable').
ctGoiDeltaHaltStable ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    foreach (stH :: VMStatus) ->
    eqVMStatus stH VMRun :~: False ->
    foreach (pH :: Fin g) ->
    foreach (stkH :: List StackTag) ->
    runGoIVM t s graph vmSt :~: MkGoIVMState stH pH stkH ->
    evalDeltaLoopedTP (plus t extra) (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds
        :~: evalDeltaLoopedTP t (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds
ctGoiDeltaHaltStable = goiDeltaHaltStable

-- | Compile-time witness of compiled halting stability ('goiDeltaHaltStableCompiled').
ctGoiDeltaHaltStableCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    foreach (stH :: VMStatus) ->
    eqVMStatus stH VMRun :~: False ->
    foreach (pH :: Fin g) ->
    foreach (stkH :: List StackTag) ->
    runGoIVM t s graph vmSt :~: MkGoIVMState stH pH stkH ->
    evalDeltaLoopedTP (plus t extra) (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds
        :~: evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds
ctGoiDeltaHaltStableCompiled = goiDeltaHaltStableCompiled

--------------------------------------------------------------------------------
-- Direct compile-time Refl checks on DeltaNet RAM and GoI combinator nets
--------------------------------------------------------------------------------

-- | Direct compile-time 'Refl': rank-1 DeltaNet overwrite subtracts old value @+5@ and installs @-2@ while preserving other columns.
ctDeltaMemOverwrite ::
    deltaRead
        (SS (SS (SS (SS SZ))))
        ( deltaWrite
            (SS (SS (SS (SS SZ))))
            ( deltaWrite
                (SS (SS (SS (SS SZ))))
                ( deltaWrite
                    (SS (SS (SS (SS SZ))))
                    (deltaInitZero (SS (SS (SS SZ))) (SS (SS (SS (SS SZ)))))
                    FZ
                    (VCons (SP (Succ (Succ (Succ (Succ (Succ Zero)))))) (VCons (SP (Succ Zero)) (VCons (SP Zero) VNil)))
                )
                (FS FZ)
                (VCons (SP (Succ (Succ (Succ Zero)))) (VCons (SN Zero) (VCons (SP (Succ Zero)) VNil)))
            )
            FZ
            (VCons (SN (Succ Zero)) (VCons (SP (Succ (Succ Zero))) (VCons (SP Zero) VNil)))
        )
        FZ
        :~: VCons (SN (Succ Zero)) (VCons (SP (Succ (Succ Zero))) (VCons (SP Zero) VNil))
ctDeltaMemOverwrite = Refl

-- | Direct compile-time 'Refl': column 1 is untouched by the overwrite at column 0.
ctDeltaMemPreserve ::
    deltaRead
        (SS (SS (SS (SS SZ))))
        ( deltaWrite
            (SS (SS (SS (SS SZ))))
            ( deltaWrite
                (SS (SS (SS (SS SZ))))
                ( deltaWrite
                    (SS (SS (SS (SS SZ))))
                    (deltaInitZero (SS (SS (SS SZ))) (SS (SS (SS (SS SZ)))))
                    FZ
                    (VCons (SP (Succ (Succ (Succ (Succ (Succ Zero)))))) (VCons (SP (Succ Zero)) (VCons (SP Zero) VNil)))
                )
                (FS FZ)
                (VCons (SP (Succ (Succ (Succ Zero)))) (VCons (SN Zero) (VCons (SP (Succ Zero)) VNil)))
            )
            FZ
            (VCons (SN (Succ Zero)) (VCons (SP (Succ (Succ Zero))) (VCons (SP Zero) VNil)))
        )
        (FS FZ)
        :~: VCons (SP (Succ (Succ (Succ Zero)))) (VCons (SN Zero) (VCons (SP (Succ Zero)) VNil))
ctDeltaMemPreserve = Refl

-- | Direct compile-time 'Refl': @I@ maps @[TagConR]@ to @[TagConL]@ in 3 steps.
ctNetI_R ::
    runGoIVM (Succ (Succ (Succ Zero))) (Succ (Succ (Succ Zero))) netI (MkGoIVMState VMRun (FS FZ) (TagConR : []))
        :~: MkGoIVMState VMExit FZ (TagConL : [])
ctNetI_R = Refl

-- | Direct compile-time 'Refl': @I I@ maps @[TagConR]@ to @[TagConL]@ in 11 steps.
ctNetII_R ::
    runGoIVM
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
        (Succ (Succ (Succ (Succ Zero))))
        netII
        (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
        :~: MkGoIVMState VMExit FZ (TagConL : [])
ctNetII_R = Refl

-- | Direct compile-time 'Refl': @DUP@ left channel routes through @CON(I)@ and exits in 5 steps.
ctNetDupEra_L ::
    runGoIVM
        (Succ (Succ (Succ (Succ (Succ Zero)))))
        (Succ (Succ (Succ (Succ Zero))))
        netDupEra
        (MkGoIVMState VMRun (FS FZ) (TagDupL : TagConR : []))
        :~: MkGoIVMState VMExit FZ (TagDupL : TagConL : [])
ctNetDupEra_L = Refl

-- | Direct compile-time 'Refl': @DUP@ right channel routes into @ERA@ and halts 'VMStuck' in 2 steps.
ctNetDupEra_R ::
    runGoIVM
        (Succ (Succ Zero))
        (Succ (Succ (Succ (Succ Zero))))
        netDupEra
        (MkGoIVMState VMRun (FS FZ) (TagDupR : TagConR : []))
        :~: MkGoIVMState VMStuck (FS (FS (FS (FS (FS (FS (FS FZ))))))) (TagConR : [])
ctNetDupEra_R = Refl

-- | Direct compile-time 'Refl': non-1D cyclic graph @netCycle@ returns to its start state after 4 steps.
ctNetCycle_4 ::
    runGoIVM
        (Succ (Succ (Succ (Succ Zero))))
        (Succ (Succ (Succ Zero)))
        netCycle
        (MkGoIVMState VMRun (FS FZ) (TagConL : []))
        :~: MkGoIVMState VMRun (FS FZ) (TagConL : [])
ctNetCycle_4 = Refl

-- | Compile-time end-to-end 'DeltaLoopedTP' certificate for @I I@ (halted + stable for any @extra@ ticks).
ctDeltaNetIIStable ::
    foreach (sm :: SNat N7) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (w :: GoIWeights N7) ->
    GoIWeightsSpec N7 N10 (plus N10 N4) w ->
    foreach (ds :: DeltaState (VMAlph N7) VMRegLen VMMemRows (VMAlph N7)) ->
    VMRel N7 sm N10 N4 netII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds ->
    runGoIVM t N4 netII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) :~: MkGoIVMState VMExit FZ (TagConL : []) ->
    evalDeltaLoopedTP
        (plus t extra)
        (MkDeltaLoopedTP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (buildGoIControllerTP w) (goiDeltaBridge sm))
        ds
        :~: evalDeltaLoopedTP
                t
                (MkDeltaLoopedTP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (buildGoIControllerTP w) (goiDeltaBridge sm))
                ds
ctDeltaNetIIStable sm t extra w spec ds rel eqHalt =
    ctGoiDeltaHaltStable
        sm
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
        (Succ (Succ (Succ (Succ Zero))))
        capII
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP w)
        ( goiControllerSpecFromWeights
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
            (plus (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (Succ (Succ (Succ (Succ Zero)))))
            w
            spec
        )
        t
        extra
        netII
        (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
        ds
        rel
        VMExit
        Refl
        FZ
        (TagConL : [])
        eqHalt

-- | Compile-time end-to-end 'DeltaLoopedTP' certificate for @B I I I@ (halted + stable for any @extra@ ticks).
ctDeltaNetBIIIStable ::
    foreach (sm :: SNat N35) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (w :: GoIWeights N35) ->
    GoIWeightsSpec N35 N34 (plus N34 N8) w ->
    foreach (ds :: DeltaState (VMAlph N35) VMRegLen VMMemRows (VMAlph N35)) ->
    VMRel N35 sm N34 N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) ds ->
    runGoIVM t N8 netBIII (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) :~: MkGoIVMState VMExit FZ (TagConL : []) ->
    evalDeltaLoopedTP
        (plus t extra)
        (MkDeltaLoopedTP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (buildGoIControllerTP w) (goiDeltaBridge sm))
        ds
        :~: evalDeltaLoopedTP
                t
                (MkDeltaLoopedTP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (buildGoIControllerTP w) (goiDeltaBridge sm))
                ds
ctDeltaNetBIIIStable sm t extra w spec ds rel eqHalt =
    ctGoiDeltaHaltStable
        sm
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
        capBIII
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP w)
        ( goiControllerSpecFromWeights
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))
            (plus (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))))))) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
            w
            spec
        )
        t
        extra
        netBIII
        (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
        ds
        rel
        VMExit
        Refl
        FZ
        (TagConL : [])
        eqHalt

-- | Polymorphic compiled halting-stability certificate driver (avoids unfolding concrete weight matrices at compile time).
forceCompiledHaltCert ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (initSt :: GoIVMState g) ->
    LE (listLenVM (vmStateStack initSt)) s ->
    foreach (pH :: Fin g) ->
    foreach (stkH :: List StackTag) ->
    runGoIVM t s graph initSt :~: MkGoIVMState VMExit pH stkH ->
    Bool
forceCompiledHaltCert sm g s capOk t extra graph initSt leLen pH stkH eqHalt =
    forceRefl
        ( ctGoiDeltaHaltStableCompiled
            sm
            g
            s
            capOk
            t
            extra
            graph
            initSt
            (loadVMState sm g graph initSt)
            (loadVMStateRel sm g s capOk graph initSt leLen)
            VMExit
            Refl
            pH
            stkH
            eqHalt
        )

--------------------------------------------------------------------------------
-- Runtime helpers and DeltaNet/VM checkers
--------------------------------------------------------------------------------

natToIntLocal :: Nat -> Int
natToIntLocal Zero = 0
natToIntLocal (Succ k) = 1 + natToIntLocal k

sIntToInt :: SInt -> Int
sIntToInt (SP n) = natToIntLocal n
sIntToInt (SN n) = negate (1 + natToIntLocal n)

vecSIntEq :: forall {n :: Nat}. Vec SInt n -> Vec SInt n -> Bool
vecSIntEq VNil VNil = True
vecSIntEq (VCons x xs) (VCons y ys) = eqSInt x y && vecSIntEq xs ys

matSIntEq :: forall {dv :: Nat} {dk :: Nat}. DeltaNetMem dv dk -> DeltaNetMem dv dk -> Bool
matSIntEq VNil VNil = True
matSIntEq (VCons r1 rs1) (VCons r2 rs2) = vecSIntEq r1 r2 && matSIntEq rs1 rs2

deltaStateEq ::
    forall {k :: Nat} {nReg :: Nat} {dv :: Nat} {dk :: Nat}.
    DeltaState k nReg dv dk ->
    DeltaState k nReg dv dk ->
    Bool
deltaStateEq (MkDeltaState r1 m1) (MkDeltaState r2 m2) = eqSSeqFin r1 r2 && matSIntEq m1 m2

eqStackList :: List StackTag -> List StackTag -> Bool
eqStackList [] [] = True
eqStackList (a : as) (b : bs) = eqStackTag a b && eqStackList as bs
eqStackList [] (_ : _) = False
eqStackList (_ : _) [] = False

eqVMState :: forall {g :: Nat}. GoIVMState g -> GoIVMState g -> Bool
eqVMState (MkGoIVMState st1 p1 k1) (MkGoIVMState st2 p2 k2) =
    eqVMStatus st1 st2 && eqFin p1 p2 && eqStackList k1 k2

-- | Read back the LIFO tag stack stored in DeltaNet RAM columns @g .. g+d-1@ (head = top).
readStackFromDeltaMem ::
    forall {m :: Nat}.
    SNat m ->
    Nat ->
    DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m) ->
    List Int
readStackFromDeltaMem sm g (MkDeltaState regs mem) =
    let spNat = natToIntLocal (finToNat (sseqAt regs (FS (FS (FS (FS (FS FZ)))))))
        baseNat = natToIntLocal g
        depth = spNat - baseNat
        readSlot :: Int -> Int
        readSlot off =
            let addr = embedStack sm g (intToNat (max 0 off))
             in sIntToInt (sseqAt (deltaRead (sVMAlph sm) mem addr) FZ)
     in [readSlot (depth - 1 - idx) | idx <- [0 .. depth - 1]]

intToNat :: Int -> Nat
intToNat k
    | k <= 0 = Zero
    | otherwise = Succ (intToNat (k - 1))

tagToInt :: StackTag -> Int
tagToInt TagConL = 1
tagToInt TagConR = 2
tagToInt TagDupL = 3
tagToInt TagDupR = 4

-- | Format a decompiled 'EmitProgram' into compact S-expression text.
emitStmtSExpr :: EmitStmt -> String
emitStmtSExpr (ESelectAggPos outIdx _ _ valSlot pPred mask agg) =
    "(attn-pos " ++ showSlot (SlotVar outIdx) ++ " val=" ++ showSlot valSlot ++ " " ++ showPosPred pPred ++ " " ++ showMask mask ++ " " ++ showAgg agg ++ ")"
emitStmtSExpr (ESelectAggCat outIdx kSlot qSlot valSlot pPred mask agg) =
    "(attn-cat " ++ showSlot (SlotVar outIdx) ++ " k=" ++ showSlot kSlot ++ " q=" ++ showSlot qSlot ++ " v=" ++ showSlot valSlot ++ " " ++ showCatPred pPred ++ " " ++ showMask mask ++ " " ++ showAgg agg ++ ")"
emitStmtSExpr (ESelectSumCat outIdx _ _ _ _ _) = "(attn-num " ++ showSlot (SlotVar outIdx) ++ ")"
emitStmtSExpr (ESelectWidthCat outIdx _ _ _ _) = "(width-cat " ++ showSlot (SlotVar outIdx) ++ ")"
emitStmtSExpr (ESelectSumPos outIdx _ _ _ _ _) = "(attn-pos-num " ++ showSlot (SlotVar outIdx) ++ ")"
emitStmtSExpr (ESelectWidthPos outIdx _ _ _ _) = "(width-pos " ++ showSlot (SlotVar outIdx) ++ ")"
emitStmtSExpr (EMapCatTable outIdx inSlot tbl) =
    "(mlp1 " ++ showSlot (SlotVar outIdx) ++ " " ++ showSlot inSlot ++ " len=" ++ show (length tbl) ++ ")"
emitStmtSExpr (EZipCatTable outIdx in1 in2 tbl) =
    "(mlp2 " ++ showSlot (SlotVar outIdx) ++ " " ++ showSlot in1 ++ " " ++ showSlot in2 ++ " " ++ show (length tbl) ++ "x" ++ show (length tbl) ++ ")"

showSlot :: SlotName -> String
showSlot SlotTokens = "tokens"
showSlot SlotOnes = "ones"
showSlot SlotIndices = "indices"
showSlot (SlotVar n) = "v" ++ show (natToIntLocal n)

showPosPred :: PosPred -> String
showPosPred PosEq = "PosEq"
showPosPred PosLe = "PosLe"
showPosPred PosLt = "PosLt"
showPosPred PosAntiDiag = "PosAntiDiag"
showPosPred PosPrev = "PosPrev"

showMask :: MaskMode -> String
showMask BiDir = "BiDir"
showMask Causal = "Causal"

showAgg :: CatAggKind -> String
showAgg CatFirst = "CatFirst"
showAgg CatNearestLeft = "CatNearestLeft"
showAgg CatClosest = "CatClosest"

showCatPred :: EmitPred -> String
showCatPred EPEq = "RPEq"
showCatPred EPLe = "RPLe"
showCatPred EPLt = "RPLt"
showCatPred (EPNot _) = "RPNot"
showCatPred (EPAnd _ _) = "RPAnd"
showCatPred (EPOr _ _) = "RPOr"
showCatPred (EPRules _) = "RPRules"

emitControllerSExpr :: String -> EmitProgram -> String
emitControllerSExpr name (MkEmitProgram alph _ stmts outSlot) =
    "(delta-looped-controller "
        ++ name
        ++ " (alphabet "
        ++ show (natToIntLocal alph)
        ++ ") (layers "
        ++ show (length stmts)
        ++ ") (readout "
        ++ showSlot outSlot
        ++ ")\n  "
        ++ intercalate "\n  " (map emitStmtSExpr stmts)
        ++ ")"

--------------------------------------------------------------------------------
-- Check 1: Compile-time witnesses & DeltaNet fast-weight RAM algebra
--------------------------------------------------------------------------------

checkDeltaNetRAM :: Bool
checkDeltaNetRAM =
    let m0 = deltaInitZero s3 s4
        vA = VCons (SP n5) (VCons oneSInt (VCons (SN n2) VNil))
        vB = VCons (SN n1) (VCons (SP n3) (VCons (SP n7) VNil))
        vC = VCons (SP n2) (VCons (SN n4) (VCons zeroSInt VNil))
        m1 = deltaWrite s4 m0 FZ vA
        m2 = deltaWrite s4 m1 (FS FZ) vB
        m3 = deltaWrite s4 m2 FZ vC
        mNoOp = deltaGatedWrite zeroSInt s4 m3 (FS (FS FZ)) vA
        mSelf = deltaWrite s4 m3 (FS FZ) (deltaRead s4 m3 (FS FZ))
     in forceRefl ctDeltaMemOverwrite
            && forceRefl ctDeltaMemPreserve
            && forceRefl (ctDotOneHot s4 FZ FZ)
            && forceRefl (ctDotOneHot s4 FZ (FS FZ))
            && forceRefl (ctDeltaReadWriteSame s3 s4 m2 FZ vC)
            && forceRefl (ctDeltaReadWriteOther s3 s4 m2 FZ (FS FZ) Refl vC)
            && forceRefl (ctDeltaGatedUpdateZero m3 (oneHotKey s4 (FS (FS FZ))) vA)
            && forceRefl (ctDeltaWriteSelf s3 s4 m3 (FS FZ))
            && vecSIntEq (deltaRead s4 m3 FZ) vC
            && vecSIntEq (deltaRead s4 m3 (FS FZ)) vB
            && matSIntEq mNoOp m3
            && matSIntEq mSelf m3

--------------------------------------------------------------------------------
-- Check 2: Bidirectional DeltaLoopedTP <-> DeltaLoopedDRASP bridge
--------------------------------------------------------------------------------

checkBidirectionalHybrid :: Bool
checkBidirectionalHybrid =
    let wI = compileGoIWeights s0 n4 (plus n4 n3)
        dtpI = compileGoIVMToDeltaLoopedTP s0 n4 (plus n4 n3)
        ddrI = compileGoIVMToDeltaLoopedDRASP s0 n4 (plus n4 n3)
        st0 = loadVMState s0 n4 netI (MkGoIVMState VMRun (FS FZ) (TagConR : []))
        outTP = evalDeltaLoopedTP n3 dtpI st0
        outDR = evalDeltaLoopedDRASP n3 ddrI st0
     in forceRefl (decompileGoIVMControllerEq s0 wI)
            && forceRefl (compileGoIVMControllerEq s0 wI)
            && forceRefl (compileDecompileDeltaLoopedId (sVMAlph s0) dtpI)
            && forceRefl (ctCompileDeltaLoopedSound (sVMAlph s0) n3 ddrI st0)
            && forceRefl (ctDecompileDeltaLoopedSound (sVMAlph s0) n3 dtpI st0)
            && deltaStateEq outTP outDR

--------------------------------------------------------------------------------
-- Check 3: Compiled GoI VM executing I and I I in DeltaNet RAM
--------------------------------------------------------------------------------

-- | Verify a compiled 'DeltaLoopedTP' run against 'runGoIVM', checking status, port, stack, and +extra stability.
verifyCompiledRun ::
    forall {m :: Nat} {g :: Nat}.
    SNat m ->
    Nat ->
    Nat ->
    GoIGraph g ->
    Nat ->
    GoIVMState g ->
    GoIVMState g ->
    Bool
verifyCompiledRun sm g s graph steps initSt expectedSt =
    let dtp = compileGoIVMToDeltaLoopedTP sm g (plus g s)
        ds0 = loadVMState sm g graph initSt
        dsT = evalDeltaLoopedTP steps dtp ds0
        dsExtra = evalDeltaLoopedTP (plus steps n4) dtp ds0
        refT = runGoIVM steps s graph initSt
        expStatusCode = natToIntLocal (finToNat (encodeStatus sm (vmStateStatus expectedSt)))
        gotStatusCode = natToIntLocal (finToNat (sseqAt (deltaStateRegs dsT) (FS (FS (FS (FS FZ))))))
        expPortCode = natToIntLocal (finToNat (vmStatePort expectedSt))
        gotPortCode = natToIntLocal (finToNat (sseqAt (deltaStateRegs dsT) (FS FZ)))
        expStackInts = map tagToInt (vmStateStack expectedSt)
        gotStackInts = readStackFromDeltaMem sm g dsT
     in eqVMState refT expectedSt
            && gotStatusCode == expStatusCode
            && gotPortCode == expPortCode
            && gotStackInts == expStackInts
            && deltaStateEq dsExtra dsT

checkNetIAndII :: Bool
checkNetIAndII =
    let okI_R = verifyCompiledRun s0 n4 n3 netI n3 (MkGoIVMState VMRun (FS FZ) (TagConR : [])) (MkGoIVMState VMExit FZ (TagConL : []))
        okI_L = verifyCompiledRun s0 n4 n3 netI n3 (MkGoIVMState VMRun (FS FZ) (TagConL : [])) (MkGoIVMState VMExit FZ (TagConR : []))
        okII_R = verifyCompiledRun s7 n10 n4 netII n11 (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) (MkGoIVMState VMExit FZ (TagConL : []))
        okII_L = verifyCompiledRun s7 n10 n4 netII n11 (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConL : [])) (MkGoIVMState VMExit FZ (TagConR : []))
        -- Also check stack-overflow safety: with cap = 1, I I needs depth 2 so it halts cleanly as VMStuck.
        okOverflow = verifyCompiledRun s7 n10 n1 netII n2 (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : [])) (MkGoIVMState VMStuck (FS (FS (FS FZ))) (TagConR : []))
        certI =
            forceCompiledHaltCert
                s0
                (Succ (Succ (Succ (Succ Zero))))
                (Succ (Succ (Succ Zero)))
                capI
                (Succ (Succ (Succ Zero)))
                n4
                netI
                (MkGoIVMState VMRun (FS FZ) (TagConR : []))
                (LESucc LEZero)
                FZ
                (TagConL : [])
                ctNetI_R
        certII =
            forceCompiledHaltCert
                s7
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                (Succ (Succ (Succ (Succ Zero))))
                capII
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                n4
                netII
                (MkGoIVMState VMRun (FS (FS (FS FZ))) (TagConR : []))
                (LESucc LEZero)
                FZ
                (TagConL : [])
                ctNetII_R
     in forceRefl ctNetI_R
            && forceRefl ctNetII_R
            && certI
            && certII
            && okI_R
            && okI_L
            && okII_R
            && okII_L
            && okOverflow

--------------------------------------------------------------------------------
-- Check 4: Lafont 5-cell B and C gadgets (all 12 partial-injection clauses)
--------------------------------------------------------------------------------

checkNetBAndC :: Bool
checkNetBAndC =
    let p1 = FS FZ
        okB1 = verifyCompiledRun s15 n16 n6 netB n6 (MkGoIVMState VMRun p1 (TagConR : TagConR : TagConR : [])) (MkGoIVMState VMExit FZ (TagConL : TagConR : []))
        okB2 = verifyCompiledRun s15 n16 n6 netB n6 (MkGoIVMState VMRun p1 (TagConL : TagConR : [])) (MkGoIVMState VMExit FZ (TagConR : TagConR : TagConR : []))
        okB3 = verifyCompiledRun s15 n16 n6 netB n6 (MkGoIVMState VMRun p1 (TagConL : TagConL : [])) (MkGoIVMState VMExit FZ (TagConR : TagConL : TagConR : []))
        okB4 = verifyCompiledRun s15 n16 n6 netB n6 (MkGoIVMState VMRun p1 (TagConR : TagConL : TagConR : [])) (MkGoIVMState VMExit FZ (TagConL : TagConL : []))
        okB5 = verifyCompiledRun s15 n16 n6 netB n7 (MkGoIVMState VMRun p1 (TagConR : TagConL : TagConL : [])) (MkGoIVMState VMExit FZ (TagConR : TagConR : TagConL : []))
        okB6 = verifyCompiledRun s15 n16 n6 netB n7 (MkGoIVMState VMRun p1 (TagConR : TagConR : TagConL : [])) (MkGoIVMState VMExit FZ (TagConR : TagConL : TagConL : []))
        okC1 = verifyCompiledRun s15 n16 n6 netC n7 (MkGoIVMState VMRun p1 (TagConR : TagConR : TagConR : [])) (MkGoIVMState VMExit FZ (TagConL : TagConR : TagConR : []))
        okC2 = verifyCompiledRun s15 n16 n6 netC n7 (MkGoIVMState VMRun p1 (TagConL : TagConR : TagConR : [])) (MkGoIVMState VMExit FZ (TagConR : TagConR : TagConR : []))
        okC3 = verifyCompiledRun s15 n16 n6 netC n6 (MkGoIVMState VMRun p1 (TagConR : TagConL : [])) (MkGoIVMState VMExit FZ (TagConL : TagConR : TagConL : []))
        okC4 = verifyCompiledRun s15 n16 n6 netC n6 (MkGoIVMState VMRun p1 (TagConL : TagConR : TagConL : [])) (MkGoIVMState VMExit FZ (TagConR : TagConL : []))
        okC5 = verifyCompiledRun s15 n16 n6 netC n6 (MkGoIVMState VMRun p1 (TagConR : TagConR : TagConL : [])) (MkGoIVMState VMExit FZ (TagConL : TagConL : []))
        okC6 = verifyCompiledRun s15 n16 n6 netC n6 (MkGoIVMState VMRun p1 (TagConL : TagConL : [])) (MkGoIVMState VMExit FZ (TagConR : TagConR : TagConL : []))
     in okB1
            && okB2
            && okB3
            && okB4
            && okB5
            && okB6
            && okC1
            && okC2
            && okC3
            && okC4
            && okC5
            && okC6

--------------------------------------------------------------------------------
-- Check 5: Full 11-cell B I I I combinator reduction (34 ports, 67 steps)
--------------------------------------------------------------------------------

checkNetBIII :: Bool
checkNetBIII =
    let dtp = compileGoIVMToDeltaLoopedTP s35 n34 (plus n34 n8)
        p3 = FS (FS (FS FZ))
        initR = MkGoIVMState VMRun p3 (TagConR : [])
        initL = MkGoIVMState VMRun p3 (TagConL : [])
        ds0R = loadVMState s35 n34 netBIII initR
        ds67R = evalDeltaLoopedTP n67 dtp ds0R
        ds71R = evalDeltaLoopedTP (plus n67 n4) dtp ds0R
        ds0L = loadVMState s35 n34 netBIII initL
        ds67L = evalDeltaLoopedTP n67 dtp ds0L
        refR = runGoIVM n67 n8 netBIII initR
        refL = runGoIVM n67 n8 netBIII initL
        okR =
            eqVMState refR (MkGoIVMState VMExit FZ (TagConL : []))
                && natToIntLocal (finToNat (sseqAt (deltaStateRegs ds67R) (FS (FS (FS (FS FZ)))))) == 1
                && natToIntLocal (finToNat (sseqAt (deltaStateRegs ds67R) (FS FZ))) == 0
                && readStackFromDeltaMem s35 n34 ds67R == [1]
                && deltaStateEq ds71R ds67R
        okL =
            eqVMState refL (MkGoIVMState VMExit FZ (TagConR : []))
                && natToIntLocal (finToNat (sseqAt (deltaStateRegs ds67L) (FS (FS (FS (FS FZ)))))) == 1
                && natToIntLocal (finToNat (sseqAt (deltaStateRegs ds67L) (FS FZ))) == 0
                && readStackFromDeltaMem s35 n34 ds67L == [2]
     in okR && okL

--------------------------------------------------------------------------------
-- Check 6: DUP/ERA interaction net & non-1D cyclic wiring negative control
--------------------------------------------------------------------------------

checkDupEraAndCycle :: Bool
checkDupEraAndCycle =
    let p1 = FS FZ
        p7 = FS (FS (FS (FS (FS (FS (FS FZ))))))
        okDupL = verifyCompiledRun s5 n8 n4 netDupEra n5 (MkGoIVMState VMRun p1 (TagDupL : TagConR : [])) (MkGoIVMState VMExit FZ (TagDupL : TagConL : []))
        okDupR = verifyCompiledRun s5 n8 n4 netDupEra n2 (MkGoIVMState VMRun p1 (TagDupR : TagConR : [])) (MkGoIVMState VMStuck p7 (TagConR : []))
        -- Negative control: non-1D cyclic net oscillates with period 4 (1 -> 4 -> 5 -> 2 -> 1) and never halts.
        dtpCyc = compileGoIVMToDeltaLoopedTP s2 n6 (plus n6 n3)
        dsC0 = loadVMState s2 n6 netCycle (MkGoIVMState VMRun p1 (TagConL : []))
        dsC1 = evalDeltaLoopedTP n1 dtpCyc dsC0
        dsC2 = evalDeltaLoopedTP n2 dtpCyc dsC0
        dsC3 = evalDeltaLoopedTP n3 dtpCyc dsC0
        dsC4 = evalDeltaLoopedTP n4 dtpCyc dsC0
        dsC8 = evalDeltaLoopedTP n8 dtpCyc dsC0
        portOf ds = natToIntLocal (finToNat (sseqAt (deltaStateRegs ds) (FS FZ)))
        statusOf ds = natToIntLocal (finToNat (sseqAt (deltaStateRegs ds) (FS (FS (FS (FS FZ))))))
        okCycle =
            forceRefl ctNetCycle_4
                && portOf dsC0 == 1
                && portOf dsC1 == 4
                && portOf dsC2 == 5
                && portOf dsC3 == 2
                && portOf dsC4 == 1
                && portOf dsC8 == 1
                && statusOf dsC4 == 0
                && statusOf dsC8 == 0
                && deltaStateEq dsC4 dsC0
                && deltaStateEq dsC8 dsC0
                && not (deltaStateEq dsC1 dsC0)
        certDupL =
            forceCompiledHaltCert
                s5
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                (Succ (Succ (Succ (Succ Zero))))
                capDupEra
                (Succ (Succ (Succ (Succ (Succ Zero)))))
                n4
                netDupEra
                (MkGoIVMState VMRun (FS FZ) (TagDupL : TagConR : []))
                (LESucc (LESucc LEZero))
                FZ
                (TagDupL : TagConL : [])
                ctNetDupEra_L
     in forceRefl ctNetDupEra_L
            && forceRefl ctNetDupEra_R
            && certDupL
            && okDupL
            && okDupR
            && okCycle

--------------------------------------------------------------------------------
-- Check 7: Decompiled 6-layer GoI VM controller checkpoint export
--------------------------------------------------------------------------------

checkControllerExport :: Tuple2 Bool String
checkControllerExport =
    let ddr = compileGoIVMToDeltaLoopedDRASP s0 n4 (plus n4 n3)
        MkDeltaLoopedDRASP _ (MkLoopedDRASP prog) _ = ddr
        MkDRASPProg ls _ = prog
        ir = toEmitProgram (sVMAlph s0) VCat prog
        sexp = emitControllerSExpr "goi-inet-vm-step" ir
        ok =
            forceRefl (emitStmtCountEq ls)
                && "(alphabet 9)" `isInfixOf` sexp
                && "(layers 6)" `isInfixOf` sexp
                && "PosPrev" `isInfixOf` sexp
                && "mlp2" `isInfixOf` sexp
                && "9x9" `isInfixOf` sexp
     in (ok, sexp)

--------------------------------------------------------------------------------
-- Main entry point
--------------------------------------------------------------------------------

runCheck :: String -> Bool -> IO Bool
runCheck label ok = do
    putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
    pure ok

main :: IO Unit
main = do
    let (exportOk, sexp) = checkControllerExport
    results <-
        sequence
            [ runCheck "DeltaNet orthogonal-key RAM laws & rank-1 overwrite/preserve checks" checkDeltaNetRAM
            , runCheck "hybrid DeltaLoopedTP <-> DeltaLoopedDRASP bidirectional compiler/decompiler bridge" checkBidirectionalHybrid
            , runCheck "compiled GoI VM executing I, I I (11 ticks), halting stability, and stack-overflow safety" checkNetIAndII
            , runCheck "compiled GoI VM executing Lafont 5-cell B & C gadgets (all 12 partial-injection clauses)" checkNetBAndC
            , runCheck "compiled GoI VM executing 11-cell B I I I (34 ports, 67 ticks -> I, +4 tick halt stability)" checkNetBIII
            , runCheck "compiled GoI VM executing DUP/ERA net & non-1D cyclic wiring negative control (period 4)" checkDupEraAndCycle
            , runCheck "decompiled 6-layer GoI VM controller checkpoint export (PosPrev + 3 compiled MLP2 matrices)" exportOk
            ]
    putStrLn "--- Sample decompiled 6-layer DeltaLoopedDRASP controller ---"
    putStrLn sexp
    let passed = length (filter id results)
        total = length results
    putStrLn ("DepRASPVM: " ++ show passed ++ "/" ++ show total ++ " passed")
    unless (passed == total) exitFailure
