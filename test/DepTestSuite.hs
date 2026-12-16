-- | Run the tests of the dependent kernel.
module DepTestSuite (depTests) where

import DepAdjointCore (adjointCoreTests)
import DepAdjointDependent (adjointDependentTests)
import DepAdjointDual (adjointDualTests)
import DepAdjointLevelNC (adjointLevelNCTests)
import DepAdjointLogic (adjointLogicTests)
import DepAppendixC (appendixCTests)
import DepAsmLCCC (asmLCCCTests)
import DepAssembly (assemblyTests)
import DepCallByNeed (callByNeedTests)
import DepComb (combTests)
import DepCombMorphism (combMorphismTests)
import DepDeclarationEndpoints (declarationEndpointTests)
import DepDeclarationPositions (positionFormationChecks)
import DepElevated (elevatedTests)
import DepEnv (envTests)
import DepFacades ()
import DepFirstDemand (firstDemandTests)
import DepFixedUnitResult (fixedUnitResultTests)
import DepGeometric (geometricTests)
import DepHilbert (hilbertTests)
import DepIndexedOperations (indexedOperations)
import DepKripke (kripkeTests)
import DepKripkeSubst (kripkeSubstTests)
import DepLexicalFocus (lexicalFocusTests)
import DepLinear (linearTests)
import DepLinearTier (linearTierTests)
import DepLogical (logicalTests)
import DepLogicalRealizability (logicalRealizabilityTests)
import DepMixedTier (mixedTierTests)
import DepModeOkFix ()
import DepOptionA2 (optionA2Tests)
import DepRealizability (realizabilityTests)
import DepScope (scopeTests)
import DepSessionChoreo (sessionChoreoTests)
import DepSized (sizedTests)
import DepSliceRel (sliceRelTests)
import DepSmallTheorems (smallTheoremTests)
import DepSoloResult (soloResultTests)
import DepSuperopt (superoptTests)
import DepSurface (surfaceTests)
import DepSystemDE (systemDETests)
import DepSystemTCompile (systemTCompileTests)
import DepTests (runDepTests)
import DepTopos (toposTests)
import DepTripos (triposTests)
import DepUnitConsumer (unitConsumerTests)
import DepWkCommute (wkCommuteTests)

-- | Run the checks and return their results in suite order.
depTests :: IO [Bool]
depTests =
    runDepTests
        ( ("finite weakening, substitution and reflection", indexedOperations)
            : adjointLogicTests
            ++ adjointDependentTests
            ++ adjointCoreTests
            ++ adjointDualTests
            ++ adjointLevelNCTests
            ++ sessionChoreoTests
            ++ appendixCTests
            ++ optionA2Tests
            ++ soloResultTests
            ++ unitConsumerTests
            ++ fixedUnitResultTests
            ++ logicalTests
            ++ sizedTests
            ++ elevatedTests
            ++ systemDETests
            ++ callByNeedTests
            ++ combTests
            ++ superoptTests
            ++ hilbertTests
            ++ smallTheoremTests
            ++ realizabilityTests
            ++ logicalRealizabilityTests
            ++ combMorphismTests
            ++ assemblyTests
            ++ asmLCCCTests
            ++ toposTests
            ++ triposTests
            ++ geometricTests
            ++ sliceRelTests
            ++ kripkeTests
            ++ kripkeSubstTests
            ++ wkCommuteTests
            ++ systemTCompileTests
            ++ firstDemandTests
            ++ lexicalFocusTests
            ++ linearTests
            ++ linearTierTests
            ++ mixedTierTests
            ++ scopeTests
            ++ envTests
            ++ surfaceTests
            ++ declarationEndpointTests
            ++ positionFormationChecks
        )
