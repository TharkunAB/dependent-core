{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone verification suite for "Data.Transformer.RASP.Looped.Dependent".

Checks compile-time length-polymorphic looped theorems ('compileLoopedSound',
'decompileLoopedSound', 'compileDecompileLoopedId', 'evalLoopedAfterFixedPointTP',
'evalLoopedUntilFixEqTP', 'tpLoopParityFrontier', 'tpLoopParityCorrect',
'tpLoopParityWholeCorrect', 'tpLoopParityFixedPoint', 'tpGoISim',
'draspGoISim', and 'tpGoIHaltExtraStepsStable'), exhaustive parity checks across
lengths 0..6 plus 8 and 10, bidirectional GoI traced routing nets (pass-through,
axiom-cap reflection, fixed-point halting, and cyclic non-halting cavity), and
decompiled looped step checkpoint export.
-}
module DepRASPLooped (main) where

import Control.Monad (unless)
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.List (intercalate, isInfixOf)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Transformer.RASP.Dependent
import Data.Transformer.RASP.Looped.Dependent
import Data.Transformer.RASP.Tracr.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)
import System.Exit (exitFailure)

--------------------------------------------------------------------------------
-- Shared Peano naturals and singletons
--------------------------------------------------------------------------------

type N0 = Zero
type N1 = Succ N0
type N2 = Succ N1
type N3 = Succ N2
type N4 = Succ N3
type N5 = Succ N4
type N6 = Succ N5
type N7 = Succ N6
type N8 = Succ N7
type N9 = Succ N8
type N10 = Succ N9

s0 :: SNat N0
s0 = SZ

s1 :: SNat N1
s1 = SS s0

s2 :: SNat N2
s2 = SS s1

s3 :: SNat N3
s3 = SS s2

s4 :: SNat N4
s4 = SS s3

s5 :: SNat N5
s5 = SS s4

s6 :: SNat N6
s6 = SS s5

s7 :: SNat N7
s7 = SS s6

s8 :: SNat N8
s8 = SS s7

s10 :: SNat N10
s10 = SS (SS s8)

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

n8 :: Nat
n8 = Succ (Succ n6)

n9 :: Nat
n9 = Succ n8

n11 :: Nat
n11 = Succ (Succ n9)

n12 :: Nat
n12 = Succ n11

--------------------------------------------------------------------------------
-- Compile-time theorem witnesses
--------------------------------------------------------------------------------

-- | Force an equality proof to 'Refl' at runtime.
forceRefl :: forall {k} {a :: k} {b :: k}. a :~: b -> Bool
forceRefl Refl = True

-- | Compile-time witness of 'compileLoopedSound'.
ctCompileLoopedSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedTP t sn (compileLoopedToTP sk lp) s :~: evalLoopedDRASP t sn lp s
ctCompileLoopedSound = compileLoopedSound

-- | Compile-time witness of 'decompileLoopedSound'.
ctDecompileLoopedSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedDRASP t sn (decompileLoopedTP sk lp) s :~: evalLoopedTP t sn lp s
ctDecompileLoopedSound = decompileLoopedSound

-- | Compile-time witness of 'compileDecompileLoopedId'.
ctCompileDecompileLoopedId ::
    forall {k :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    compileLoopedToTP sk (decompileLoopedTP sk lp) :~: lp
ctCompileDecompileLoopedId = compileDecompileLoopedId

-- | Compile-time witness of 'evalLoopedAfterFixedPointTP'.
ctEvalLoopedAfterFixedPointTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    stepLoopedTP sn lp (evalLoopedTP t sn lp s) :~: evalLoopedTP t sn lp s ->
    evalLoopedTP (plus t extra) sn lp s :~: evalLoopedTP t sn lp s
ctEvalLoopedAfterFixedPointTP = evalLoopedAfterFixedPointTP

-- | Compile-time witness of 'evalLoopedUntilFixEqTP'.
ctEvalLoopedUntilFixEqTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedUntilFixTP t sn lp s :~: evalLoopedTP t sn lp s
ctEvalLoopedUntilFixEqTP = evalLoopedUntilFixEqTP

-- | Compile-time witness of 'evalLoopedUntilFixEqDRASP'.
ctEvalLoopedUntilFixEqDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedUntilFixDRASP t sn lp s :~: evalLoopedDRASP t sn lp s
ctEvalLoopedUntilFixEqDRASP = evalLoopedUntilFixEqDRASP

-- | Compile-time witness of 'tpLoopParityCorrect' for all lengths @n@.
ctTpLoopParityCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (evalRunningXorTP sn bits) i :~: runningXorRef bits i
ctTpLoopParityCorrect = tpLoopParityCorrect

-- | Compile-time witness of 'draspLoopParityCorrect' for all lengths @n@.
ctDraspLoopParityCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (evalRunningXorDRASP sn bits) i :~: runningXorRef bits i
ctDraspLoopParityCorrect = draspLoopParityCorrect

-- | Compile-time witness of 'tpLoopParityWholeCorrect' for all lengths @n@.
ctTpLoopParityWholeCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    evalWholeParityTP sn bits :~: foldXorRef bits
ctTpLoopParityWholeCorrect = tpLoopParityWholeCorrect

-- | Compile-time witness of 'tpLoopParityExtraStepsStable' for all @n@ and @extra@.
ctTpLoopParityExtraStepsStable ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (extra :: Nat) ->
    foreach (bits :: SSeq n Bool) ->
    evalLoopedTP (plus (fromSNat sn) extra) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)
        :~: evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)
ctTpLoopParityExtraStepsStable = tpLoopParityExtraStepsStable

-- | Compile-time witness of 'tpGoISim' for all @t@, @n = Succ m@, and sound GoI tables.
ctTpGoISim ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (t :: Nat) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    evalLoopedTP t (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
        :~: encodeGoIConfig (SS sm) gates (iterGoI t sm gates cfg)
ctTpGoISim = tpGoISim

-- | Compile-time witness of 'draspGoISim' for all @t@, @n = Succ m@, and sound GoI tables.
ctDraspGoISim ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (t :: Nat) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    evalLoopedDRASP t (SS sm) (draspLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
        :~: encodeGoIConfig (SS sm) gates (iterGoI t sm gates cfg)
ctDraspGoISim = draspGoISim

-- | Compile-time witness of 'tpGoIHaltExtraStepsStable'.
ctTpGoIHaltExtraStepsStable ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    foreach (q :: Fin (Succ m)) ->
    sseqAt gates q :~: GExit ->
    iterGoI t sm gates cfg :~: GoIHalted q ->
    evalLoopedTP (plus t extra) (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
        :~: evalLoopedTP t (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
ctTpGoIHaltExtraStepsStable = tpGoIHaltExtraStepsStable

-- | Concrete compile-time 'Refl': running XOR of @[1, 0, 1]@ is @[1, 1, 0]@ by direct type-level evaluation.
ctParity3 ::
    evalRunningXorTP
        (SS (SS (SS SZ)))
        (VCons True (VCons False (VCons True VNil)))
        :~: VCons True (VCons True (VCons False VNil))
ctParity3 = Refl

-- | Concrete compile-time proof: whole-sequence parity of @[1, 0, 1, 1, 0]@ is 'True' via 'tpLoopParityWholeCorrect'.
ctParityWhole5 ::
    evalWholeParityTP
        (SS (SS (SS (SS (SS SZ)))))
        (VCons True (VCons False (VCons True (VCons True (VCons False VNil)))))
        :~: True
ctParityWhole5 =
    ctTpLoopParityWholeCorrect
        (SS (SS (SS (SS (SS SZ)))))
        (VCons True (VCons False (VCons True (VCons True (VCons False VNil)))))

-- | Concrete compile-time proof: GoI axiom-cap reflection net exits at position 0 in 5 steps via 'tpGoISim'.
ctGoIReflect5 ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    evalLoopedTP
        (Succ (Succ (Succ (Succ (Succ Zero)))))
        (SS (SS (SS (SS (SS SZ)))))
        (tpLoopGoI tblIn tblUpd)
        ( encodeGoIConfig
            (SS (SS (SS (SS (SS SZ)))))
            (VCons GExit (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil)))))
            (GoIActive (FS FZ) DirR)
        )
        :~: encodeGoIConfig
                (SS (SS (SS (SS (SS SZ)))))
                (VCons GExit (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil)))))
                (GoIHalted FZ)
ctGoIReflect5 tblIn tblUpd inSpec updSpec =
    ctTpGoISim
        tblIn
        tblUpd
        inSpec
        updSpec
        (Succ (Succ (Succ (Succ (Succ Zero)))))
        (SS (SS (SS (SS SZ))))
        (VCons GExit (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil)))))
        Refl
        Refl
        (GoIActive (FS FZ) DirR)
        (WFActive NotExitWire)

-- | Concrete compile-time proof witness: reflection net halts at step 5 and stays stable for +4 extra steps.
ctGoIRefl5Stable ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    evalLoopedTP
        (plus (Succ (Succ (Succ (Succ (Succ Zero))))) (Succ (Succ (Succ (Succ Zero)))))
        (SS (SS (SS (SS (SS SZ)))))
        (tpLoopGoI tblIn tblUpd)
        ( encodeGoIConfig
            (SS (SS (SS (SS (SS SZ)))))
            (VCons GExit (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil)))))
            (GoIActive (FS FZ) DirR)
        )
        :~: evalLoopedTP
                (Succ (Succ (Succ (Succ (Succ Zero)))))
                (SS (SS (SS (SS (SS SZ)))))
                (tpLoopGoI tblIn tblUpd)
                ( encodeGoIConfig
                    (SS (SS (SS (SS (SS SZ)))))
                    (VCons GExit (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil)))))
                    (GoIActive (FS FZ) DirR)
                )
ctGoIRefl5Stable tblIn tblUpd inSpec updSpec =
    ctTpGoIHaltExtraStepsStable
        tblIn
        tblUpd
        inSpec
        updSpec
        (Succ (Succ (Succ (Succ (Succ Zero)))))
        (Succ (Succ (Succ (Succ Zero))))
        (SS (SS (SS (SS SZ))))
        (VCons GExit (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil)))))
        Refl
        Refl
        (GoIActive (FS FZ) DirR)
        (WFActive NotExitWire)
        FZ
        Refl
        Refl

-- | Concrete compile-time proof witness: straight pass-through net halts at index 5 in 4 steps and stays stable.
ctGoIPass6Stable ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    evalLoopedTP
        (plus (Succ (Succ (Succ (Succ Zero)))) (Succ (Succ (Succ (Succ (Succ Zero))))))
        (SS (SS (SS (SS (SS (SS SZ))))))
        (tpLoopGoI tblIn tblUpd)
        ( encodeGoIConfig
            (SS (SS (SS (SS (SS (SS SZ))))))
            (VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GExit VNil))))))
            (GoIActive (FS FZ) DirR)
        )
        :~: evalLoopedTP
                (Succ (Succ (Succ (Succ Zero))))
                (SS (SS (SS (SS (SS (SS SZ))))))
                (tpLoopGoI tblIn tblUpd)
                ( encodeGoIConfig
                    (SS (SS (SS (SS (SS (SS SZ))))))
                    (VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GExit VNil))))))
                    (GoIActive (FS FZ) DirR)
                )
ctGoIPass6Stable tblIn tblUpd inSpec updSpec =
    ctTpGoIHaltExtraStepsStable
        tblIn
        tblUpd
        inSpec
        updSpec
        (Succ (Succ (Succ (Succ Zero))))
        (Succ (Succ (Succ (Succ (Succ Zero)))))
        (SS (SS (SS (SS (SS SZ)))))
        (VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GExit VNil))))))
        Refl
        Refl
        (GoIActive (FS FZ) DirR)
        (WFActive NotExitWire)
        (maxFin (SS (SS (SS (SS (SS SZ))))))
        Refl
        Refl

-- | Concrete compile-time proof witness: 8-cell reflection net halts at index 0 in 11 steps and stays stable.
ctGoILong8Stable ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    evalLoopedTP
        (plus (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (Succ (Succ (Succ (Succ Zero)))))
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (tpLoopGoI tblIn tblUpd)
        ( encodeGoIConfig
            (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
            (VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil))))))))
            (GoIActive (FS FZ) DirR)
        )
        :~: evalLoopedTP
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
                (tpLoopGoI tblIn tblUpd)
                ( encodeGoIConfig
                    (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
                    (VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil))))))))
                    (GoIActive (FS FZ) DirR)
                )
ctGoILong8Stable tblIn tblUpd inSpec updSpec =
    ctTpGoIHaltExtraStepsStable
        tblIn
        tblUpd
        inSpec
        updSpec
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
        (Succ (Succ (Succ (Succ Zero))))
        (SS (SS (SS (SS (SS (SS (SS SZ)))))))
        (VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil))))))))
        Refl
        Refl
        (GoIActive (FS FZ) DirR)
        (WFActive NotExitWire)
        FZ
        Refl
        Refl

-- | Concrete compile-time proof witness: cyclic cavity simulation holds after 8 steps (two full periods).
ctGoICav5Sim8 ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    evalLoopedTP
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
        (SS (SS (SS (SS (SS SZ)))))
        (tpLoopGoI tblIn tblUpd)
        ( encodeGoIConfig
            (SS (SS (SS (SS (SS SZ)))))
            (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
            (GoIActive (FS (FS FZ)) DirR)
        )
        :~: encodeGoIConfig
                (SS (SS (SS (SS (SS SZ)))))
                (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
                ( iterGoI
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    (SS (SS (SS (SS SZ))))
                    (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
                    (GoIActive (FS (FS FZ)) DirR)
                )
ctGoICav5Sim8 tblIn tblUpd inSpec updSpec =
    ctTpGoISim
        tblIn
        tblUpd
        inSpec
        updSpec
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
        (SS (SS (SS (SS SZ))))
        (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
        Refl
        Refl
        (GoIActive (FS (FS FZ)) DirR)
        (WFActive NotExitWire)

-- | Concrete compile-time proof witness: decompiled GoI simulation holds after 8 steps on the cyclic cavity.
ctDraspGoICav5Sim8 ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    evalLoopedDRASP
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
        (SS (SS (SS (SS (SS SZ)))))
        (draspLoopGoI tblIn tblUpd)
        ( encodeGoIConfig
            (SS (SS (SS (SS (SS SZ)))))
            (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
            (GoIActive (FS (FS FZ)) DirR)
        )
        :~: encodeGoIConfig
                (SS (SS (SS (SS (SS SZ)))))
                (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
                ( iterGoI
                    (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    (SS (SS (SS (SS SZ))))
                    (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
                    (GoIActive (FS (FS FZ)) DirR)
                )
ctDraspGoICav5Sim8 tblIn tblUpd inSpec updSpec =
    ctDraspGoISim
        tblIn
        tblUpd
        inSpec
        updSpec
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
        (SS (SS (SS (SS SZ))))
        (VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil)))))
        Refl
        Refl
        (GoIActive (FS (FS FZ)) DirR)
        (WFActive NotExitWire)

--------------------------------------------------------------------------------
-- Compact checkpoint S-expression renderer for looped step blocks
--------------------------------------------------------------------------------

natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

renderSlot :: SlotName -> String
renderSlot SlotTokens = "tokens"
renderSlot SlotOnes = "ones"
renderSlot SlotIndices = "indices"
renderSlot (SlotVar d) = "v" ++ show (natToInt d)

renderMask :: MaskMode -> String
renderMask BiDir = "BiDir"
renderMask Causal = "Causal"

renderAgg :: CatAggKind -> String
renderAgg CatFirst = "CatFirst"
renderAgg CatNearestLeft = "CatNearestLeft"
renderAgg CatClosest = "CatClosest"

renderPosPred :: PosPred -> String
renderPosPred PosEq = "PosEq"
renderPosPred PosLe = "PosLe"
renderPosPred PosLt = "PosLt"
renderPosPred PosAntiDiag = "PosAntiDiag"
renderPosPred PosPrev = "PosPrev"

renderStmtCompact :: EmitStmt -> String
renderStmtCompact (ESelectAggCat d kS qS vS _ mask agg) =
    "(let v"
        ++ show (natToInt d)
        ++ " (agg-cat "
        ++ renderAgg agg
        ++ " "
        ++ renderMask mask
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ " "
        ++ renderSlot vS
        ++ "))"
renderStmtCompact (ESelectAggPos d kS qS vS p mask agg) =
    "(let v"
        ++ show (natToInt d)
        ++ " (agg-pos "
        ++ renderAgg agg
        ++ " "
        ++ renderMask mask
        ++ " "
        ++ renderPosPred p
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ " "
        ++ renderSlot vS
        ++ "))"
renderStmtCompact (ESelectSumCat d _ _ _ _ _) = "(let v" ++ show (natToInt d) ++ " (sum-cat))"
renderStmtCompact (ESelectWidthCat d _ _ _ _) = "(let v" ++ show (natToInt d) ++ " (width-cat))"
renderStmtCompact (ESelectSumPos d _ _ _ _ _) = "(let v" ++ show (natToInt d) ++ " (sum-pos))"
renderStmtCompact (ESelectWidthPos d _ _ _ _) = "(let v" ++ show (natToInt d) ++ " (width-pos))"
renderStmtCompact (EMapCatTable d inS tbl) =
    "(let v" ++ show (natToInt d) ++ " (mlp1 " ++ renderSlot inS ++ " len=" ++ show (length tbl) ++ "))"
renderStmtCompact (EZipCatTable d in1 in2 tbl) =
    "(let v"
        ++ show (natToInt d)
        ++ " (mlp2 "
        ++ renderSlot in1
        ++ " "
        ++ renderSlot in2
        ++ " "
        ++ show (length tbl)
        ++ "x"
        ++ show (length tbl)
        ++ "))"

emitLoopedSExpr :: String -> EmitProgram -> String
emitLoopedSExpr name (MkEmitProgram k _ stmts outS) =
    "(looped-drasp "
        ++ name
        ++ " (alphabet "
        ++ show (natToInt k)
        ++ ") "
        ++ intercalate " " (map renderStmtCompact stmts)
        ++ " (out "
        ++ renderSlot outS
        ++ "))"

--------------------------------------------------------------------------------
-- Runtime helpers and exhaustive bitstring generator
--------------------------------------------------------------------------------

allFin :: forall {n :: Nat}. SNat n -> List (Fin n)
allFin SZ = []
allFin (SS m) = FZ : map FS (allFin m)

checkAllFin :: forall {n :: Nat}. SNat n -> (Fin n -> Bool) -> Bool
checkAllFin sn p = all p (allFin sn)

allBitSeqs :: forall {n :: Nat}. SNat n -> List (SSeq n Bool)
allBitSeqs SZ = [VNil]
allBitSeqs (SS m) =
    let rest = allBitSeqs m
     in map (VCons False) rest ++ map (VCons True) rest

finInts :: forall {k :: Nat} {n :: Nat}. SSeq n (Fin k) -> List Int
finInts xs = map (natToInt . finToNat) (toListVec xs)

eqGoIConfig :: forall {n :: Nat}. GoIConfig n -> GoIConfig n -> Bool
eqGoIConfig (GoIActive p1 DirR) (GoIActive p2 DirR) = eqFin p1 p2
eqGoIConfig (GoIActive p1 DirL) (GoIActive p2 DirL) = eqFin p1 p2
eqGoIConfig (GoIHalted p1) (GoIHalted p2) = eqFin p1 p2
eqGoIConfig _ _ = False

--------------------------------------------------------------------------------
-- Verification suites
--------------------------------------------------------------------------------

checkCompileTimeChecks :: Bool
checkCompileTimeChecks =
    forceRefl ctParity3
        && forceRefl ctParityWhole5
        && forceRefl (ctGoIReflect5 (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock) lookupGoiIncomingTable lookupGoiUpdateTable)
        && forceRefl decompileLoopParityEq
        && forceRefl compileLoopParityEq
        && forceRefl (decompileLoopGoIEq (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock))
        && forceRefl (compileLoopGoIEq (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock))

checkBidirectionalAndHalting :: Bool
checkBidirectionalAndHalting =
    let b0 = VNil
        b1 = VCons True VNil
        b2 = VCons True (VCons False VNil)
        b5 = VCons True (VCons False (VCons True (VCons True (VCons False VNil))))
        b8 = VCons True (VCons True (VCons False (VCons True (VCons False (VCons False (VCons True (VCons True VNil)))))))
        tpPar = tpLoopParity MkFixedBlock
        drPar = draspLoopParity MkFixedBlock
        checkOn :: forall {n :: Nat}. Nat -> SNat n -> SSeq n Bool -> Bool
        checkOn t sn bits =
            let sInit = encodeParityInit bits
                outTP = evalLoopedTP t sn tpPar sInit
                outDR = evalLoopedDRASP t sn drPar sInit
                outFixTP = evalLoopedUntilFixTP t sn tpPar sInit
                outFixDR = evalLoopedUntilFixDRASP t sn drPar sInit
             in forceRefl (ctCompileLoopedSound s6 t sn drPar sInit)
                    && forceRefl (ctDecompileLoopedSound s6 t sn tpPar sInit)
                    && forceRefl (ctCompileDecompileLoopedId s6 tpPar)
                    && forceRefl (loopedTpRoundTripSem s6 t sn tpPar sInit)
                    && forceRefl (loopedDraspRoundTripSem s6 t sn drPar sInit)
                    && forceRefl (ctEvalLoopedUntilFixEqTP t sn tpPar sInit)
                    && forceRefl (ctEvalLoopedUntilFixEqDRASP t sn drPar sInit)
                    && eqSSeqFin outTP outDR
                    && eqSSeqFin outFixTP outTP
                    && eqSSeqFin outFixDR outDR
     in checkOn n0 s0 b0
            && checkOn n3 s0 b0
            && checkOn n1 s1 b1
            && checkOn n4 s1 b1
            && checkOn n1 s2 b2
            && checkOn n5 s2 b2
            && checkOn n3 s5 b5
            && checkOn n8 s5 b5
            && checkOn n4 s8 b8
            && checkOn n12 s8 b8
            && forceRefl (ctCompileDecompileLoopedId s8 stdGoILoopTP)

checkOneParity :: forall {n :: Nat}. SNat n -> SSeq n Bool -> Bool
checkOneParity sn bits =
    let sInit = encodeParityInit bits
        tN = fromSNat sn
        tpPar = tpLoopParity MkFixedBlock
        rxTP = toListVec (evalRunningXorTP sn bits)
        rxDR = toListVec (evalRunningXorDRASP sn bits)
        rxRef = toListVec (tabulateSSeq sn (runningXorRef bits))
        wTP = evalWholeParityTP sn bits
        wDR = evalWholeParityDRASP sn bits
        wRef = foldXorRef bits
        sAtN = evalLoopedTP tN sn tpPar sInit
        sExtra = evalLoopedTP (plus tN n4) sn tpPar sInit
        sFix = evalLoopedUntilFixTP (plus tN n4) sn tpPar sInit
     in rxTP == rxRef
            && rxDR == rxRef
            && wTP == wRef
            && wDR == wRef
            && eqSSeqFin sExtra sAtN
            && eqSSeqFin sFix sAtN
            && forceRefl (ctTpLoopParityWholeCorrect sn bits)
            && forceRefl (draspLoopParityWholeCorrect sn bits)
            && forceRefl (ctTpLoopParityExtraStepsStable sn n4 bits)
            && forceRefl (ctEvalLoopedAfterFixedPointTP (fromSNat sn) n4 sn (tpLoopParity MkFixedBlock) sInit (tpLoopParityFixedPoint sn bits))
            && checkAllFin sn (\i -> forceRefl (ctTpLoopParityCorrect sn bits i) && forceRefl (ctDraspLoopParityCorrect sn bits i))

checkParityExhaustiveAndLong :: Bool
checkParityExhaustiveAndLong =
    let p0 = all (checkOneParity s0) (allBitSeqs s0)
        p1 = all (checkOneParity s1) (allBitSeqs s1)
        p2 = all (checkOneParity s2) (allBitSeqs s2)
        p3 = all (checkOneParity s3) (allBitSeqs s3)
        p4 = all (checkOneParity s4) (allBitSeqs s4)
        p5 = all (checkOneParity s5) (allBitSeqs s5)
        p6 = all (checkOneParity s6) (allBitSeqs s6)
        b8 = VCons True (VCons False (VCons True (VCons True (VCons False (VCons True (VCons True (VCons False VNil)))))))
        b10 =
            VCons
                True
                ( VCons
                    True
                    ( VCons
                        True
                        ( VCons
                            False
                            (VCons True (VCons False (VCons True (VCons True (VCons False (VCons True VNil))))))
                        )
                    )
                )
        oddCount6 = length (filter (evalWholeParityTP s6) (allBitSeqs s6))
     in -- Exactly half (32 of 64) length-6 bitstrings have odd parity.
        p0 && p1 && p2 && p3 && p4 && p5 && p6 && oddCount6 == 32 && checkOneParity s8 b8 && checkOneParity s10 b10

checkGoITerminatingNets :: Bool
checkGoITerminatingNets =
    let tpGoI = stdGoILoopTP
        drGoI = stdGoILoopDRASP
        -- Net 1 (n = 5): axiom-cap reflection [Exit, Wire, Wire, Turn, Exit], starts at 1 moving Right.
        -- Trace: (1,R) -> (2,R) -> (3,R) [reflect!] -> (2,L) -> (1,L) -> Halted(0) at t = 5.
        netRefl5 = VCons GExit (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil))))
        cfgRefl5 = GoIActive (FS FZ) DirR
        checkReflStep :: Nat -> Bool
        checkReflStep t =
            let s0' = encodeGoIConfig s5 netRefl5 cfgRefl5
                tpOut = evalLoopedTP t s5 tpGoI s0'
                drOut = evalLoopedDRASP t s5 drGoI s0'
                fixOut = evalLoopedUntilFixTP t s5 tpGoI s0'
                specOut = encodeGoIConfig s5 netRefl5 (iterGoI t s4 netRefl5 cfgRefl5)
             in eqSSeqFin tpOut specOut
                    && eqSSeqFin drOut specOut
                    && eqSSeqFin fixOut specOut
        reflStepsOk =
            checkReflStep n0
                && checkReflStep n1
                && checkReflStep n2
                && checkReflStep n3
                && checkReflStep n4
                && checkReflStep n5
                && checkReflStep n6
                && checkReflStep n9
        reflHaltedAt5 = eqGoIConfig (iterGoI n5 s4 netRefl5 cfgRefl5) (GoIHalted FZ)
        reflNotHaltedAt4 = eqGoIConfig (iterGoI n4 s4 netRefl5 cfgRefl5) (GoIActive (FS FZ) DirL)

        -- Net 2 (n = 6): straight pass-through [Exit, Wire, Wire, Wire, Wire, Exit], starts at 1 moving Right.
        -- Trace exits at maxFin (index 5) in 4 steps.
        netPass6 = VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GExit VNil)))))
        cfgPass6 = GoIActive (FS FZ) DirR
        passOk =
            forceRefl (ctGoIPass6Stable (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock) lookupGoiIncomingTable lookupGoiUpdateTable)
                && eqGoIConfig (iterGoI n4 s5 netPass6 cfgPass6) (GoIHalted (maxFin s5))
                && eqSSeqFin
                    (evalLoopedTP n4 s6 tpGoI (encodeGoIConfig s6 netPass6 cfgPass6))
                    (encodeGoIConfig s6 netPass6 (GoIHalted (maxFin s5)))

        -- Net 3 (n = 8): long reflection [Exit, Wire, Wire, Wire, Wire, Wire, Turn, Exit], starts at 1 moving Right.
        -- Trace: 1->2->3->4->5->6(Turn)->5->4->3->2->1->0(Exit) in 11 steps!
        netLong8 =
            VCons GExit (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GWire (VCons GTurn (VCons GExit VNil)))))))
        cfgLong8 = GoIActive (FS FZ) DirR
        longOk =
            forceRefl (ctGoILong8Stable (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock) lookupGoiIncomingTable lookupGoiUpdateTable)
                && eqGoIConfig (iterGoI n11 s7 netLong8 cfgLong8) (GoIHalted FZ)
                && eqSSeqFin
                    (evalLoopedTP n11 s8 tpGoI (encodeGoIConfig s8 netLong8 cfgLong8))
                    (encodeGoIConfig s8 netLong8 (GoIHalted FZ))
                && eqSSeqFin
                    (evalLoopedDRASP n11 s8 drGoI (encodeGoIConfig s8 netLong8 cfgLong8))
                    (encodeGoIConfig s8 netLong8 (GoIHalted FZ))
     in reflStepsOk
            && reflHaltedAt5
            && reflNotHaltedAt4
            && forceRefl (ctGoIRefl5Stable (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock) lookupGoiIncomingTable lookupGoiUpdateTable)
            && passOk
            && longOk

checkGoICyclicCavityControl :: Bool
checkGoICyclicCavityControl =
    let tpGoI = stdGoILoopTP
        -- Negative control (n = 5): trapped GoI cavity [Exit, Turn, Wire, Turn, Exit].
        -- Token starting at (2, R) oscillates forever:
        --   t=0: (2,R) -> t=1: (3,R) -> t=2: (2,L) -> t=3: (1,L) -> t=4: (2,R) (period 4!)
        netCav5 = VCons GExit (VCons GTurn (VCons GWire (VCons GTurn (VCons GExit VNil))))
        cfgCav0 = GoIActive (FS (FS FZ)) DirR
        sInit = encodeGoIConfig s5 netCav5 cfgCav0
        sAt1 = evalLoopedTP n1 s5 tpGoI sInit
        sAt2 = evalLoopedTP n2 s5 tpGoI sInit
        sAt3 = evalLoopedTP n3 s5 tpGoI sInit
        sAt4 = evalLoopedTP n4 s5 tpGoI sInit
        sAt8 = evalLoopedTP n8 s5 tpGoI sInit
     in forceRefl (ctGoICav5Sim8 (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock) lookupGoiIncomingTable lookupGoiUpdateTable)
            && forceRefl (ctDraspGoICav5Sim8 (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock) lookupGoiIncomingTable lookupGoiUpdateTable)
            && not (eqSSeqFin sAt1 sInit)
            && not (eqSSeqFin sAt2 sAt1)
            && not (eqSSeqFin sAt3 sAt2)
            && eqSSeqFin sAt4 sInit
            && eqSSeqFin sAt8 sInit
            && eqGoIConfig (iterGoI n4 s4 netCav5 cfgCav0) cfgCav0
            && finInts sAt4 == finInts sInit

checkCheckpointExport :: Tuple2 Bool (Tuple2 String String)
checkCheckpointExport =
    let dPar = unLoopedDRASP (decompileLoopedTP s6 (tpLoopParity MkFixedBlock))
        dGoI = unLoopedDRASP (decompileLoopedTP s8 stdGoILoopTP)
        MkDRASPProg lsPar _ = dPar
        MkDRASPProg lsGoI _ = dGoI
        irPar = toEmitProgram s6 VCat dPar
        irGoI = toEmitProgram s8 VCat dGoI
        sexpPar = emitLoopedSExpr "parity-step" irPar
        sexpGoI = emitLoopedSExpr "goi-routing-step" irGoI
        ok =
            forceRefl (emitStmtCountEq lsPar)
                && forceRefl (emitStmtCountEq lsGoI)
                && "(alphabet 6)" `isInfixOf` sexpPar
                && "PosPrev" `isInfixOf` sexpPar
                && "mlp2 tokens v0 6x6" `isInfixOf` sexpPar
                && "(alphabet 8)" `isInfixOf` sexpGoI
                && "PosAntiDiag" `isInfixOf` sexpGoI
                && "mlp2 v0 v3 8x8" `isInfixOf` sexpGoI
                && "mlp2 tokens v4 8x8" `isInfixOf` sexpGoI
     in (ok, (sexpPar, sexpGoI))

runCheck :: String -> Bool -> IO Bool
runCheck label ok = do
    putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
    pure ok

main :: IO Unit
main = do
    let (exportOk, (sexpPar, sexpGoI)) = checkCheckpointExport
    results <-
        sequence
            [ runCheck "compile-time checks (Parity3 Refl, ParityWhole5, GoIReflect5, round-trip ids)" checkCompileTimeChecks
            , runCheck "bidirectional looped compiler/decompiler bridge & early-halting equivalence (n = 0..8)" checkBidirectionalAndHalting
            , runCheck "exhaustive running-XOR & parity across all 127 strings of lengths 0..6 plus n = 8, 10" checkParityExhaustiveAndLong
            , runCheck "constant-weight GoI traced routing machine (reflection, pass-through, long 11-step net)" checkGoITerminatingNets
            , runCheck "negative control: cyclic GoI cavity oscillates with period 4 (never falsely halts)" checkGoICyclicCavityControl
            , runCheck "decompiled looped step block checkpoint export (tpLoopParity & tpLoopGoI)" exportOk
            ]
    putStrLn "--- Sample decompiled looped step blocks ---"
    putStrLn sexpPar
    putStrLn sexpGoI
    let passed = length (filter id results)
        total = length results
    putStrLn ("DepRASPLooped: " ++ show passed ++ "/" ++ show total ++ " passed")
    unless (passed == total) exitFailure
