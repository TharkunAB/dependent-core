{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Realizability interpretation of the Dependent Core logical fragment
("DHCore.Dep.Logical") in the Category with Families (CwF) of modest
assemblies over the @{S, K}@ algebra ('skIsCombinatoryAlgebra').

  * Every open Layer-1 'LogicalHasType' derivation with a 'SystemTFragment'
    witness ('interpLogicalOpen') and every open Layer-2 primitive-recursive
    'SystemTExtFragment' derivation ('interpLogicalExtOpen') is interpreted as
    a tracked morphism of modest assemblies ('AsmMor') and a tracked CwF
    section ('AsmSec') over the context assembly 'ctxAssembly'.
  * At the closed case (@g = []@), the open assembly interpretation yields
    'CompiledRealizer' matching 'DHCore.Dep.Comb.Realizability.logicalRealizes'
    ('logicalOpenToRealizer'), and its open @{S, K}@ evaluation agrees
    propositionally with the closed 'tToComb' realizer ('logicalOpenClosedAgrees').
  * Empty enumerations (@TDEnum d Zero []@, such as @Void@) admit no closed
    logical System T inhabitant ('voidCoreInconsistent', 'logicalVoidInconsistent').
  * Logical substitutions ('SubOk' and 'SubLogTerms') carrying System T fragment
    witnesses ('LogicalSubFrag') interpret to tracked context morphisms
    ('interpLogicalSub') satisfying the CwF substitution lemma
    ('logicalSubstSoundness').
  * Level-1 System F polymorphic derivations ('LTyTLamType') realize
    impredicative PER intersections ('IntersectPER') over
    'skIsCombinatoryAlgebra' and instantiate uniformly at any System T type
    ('polyIdInstantiatedAtTTy', 'churchBoolInstantiatedAtTTy').

See Note [Realizability interpretation of the logical fragment].
-}
module DHCore.Dep.Realizability.Logical (
    -- * Open logical derivations in the assembly CwF
    InterpretedLogicalOpen (..),
    interpLogicalOpen,
    interpLogicalExtOpen,

    -- * Closed case bridge to logicalRealizes and consistency
    logicalOpenToRealizer,
    ClosedOpenAgreement (..),
    logicalOpenClosedAgrees,
    voidCoreInconsistent,
    logicalVoidInconsistent,

    -- * Logical substitutions (SubOk / SubLogTerms) in the assembly CwF
    LogicalSubFrag (..),
    CompiledLogicalSub (..),
    interpLogicalSub,
    LogicalSubstResult (..),
    logicalSubstSoundness,

    -- * Level-1 System F polymorphism in IntersectPER
    PolyIdExpr,
    PolyIdTy,
    polyIdLogical,
    polyIdRealizesPER,
    polyIdInstantiatedAtTTy,
    ChurchBoolTy,
    ChurchTrueExpr,
    ChurchFalseExpr,
    churchTrueLogical,
    churchFalseLogical,
    churchTrueRealizesPER,
    churchFalseRealizesPER,
    churchBoolInstantiatedAtTTy,
) where

import DHCore.Dep.Comb.Realizability (CompiledRealizer (..), compiledRealizes)
import DHCore.Dep.EraseThm.Runtime (RTerm)
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Fresh (FreshTy (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTerm (..), TTy (..))
import DHCore.Dep.Hilbert.SystemTCompile (
    CompiledOpen (..),
    CompiledSysT (..),
    EnumAdeq (..),
    EnvOk (..),
    HasTOpen (..),
    ModesForCtx (..),
    RAdeq,
    SysTSigTable,
    SysTTyDesc (..),
    SystemTExtFragment (..),
    SystemTFragment (..),
    SystemTFragmentCore,
    TOpen (..),
    VarMode (..),
    closeR (..),
    closeTO (..),
    closeTOTyped,
    compileOpen,
    descToSkel (..),
    descToTTy (..),
    substTO (..),
    substTOClosedEq,
    varModesToTTys (..),
 )
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.Subst (SubLogTerms (..), SubOk (..))
import DHCore.Dep.Logical.Typing (
    Level (..),
    LogicalHasType (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    LogicalRuntimeTypeH (..),
 )
import DHCore.Dep.Realizability.CwF (
    CtxEl,
    CtxElEq,
    CtxElReal,
    OpenTermGr,
    SubOpen (..),
    SubOpenGr,
    TTyPER (..),
    arrowPERToTTyArr,
    interpClosedPER,
    interpOpenMor,
    interpOpenSec,
    interpSubMor,
    interpSubstLemma,
    interpSubstSecLemma,
    openToCombClosed,
    substOpenTyped,
    ttyAssembly,
    ttyIsPER,
 )
import DHCore.Dep.Realizability.Syntax (openToComb (..), substOpen (..))
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Syntax (Expr (..), KType, MatchFlag (..), TermMode (..), Ty (TAll, TMultMany, TTm, TVar), TypeHeadLifted)
import DHCore.Dep.Syntax qualified as S
import DHCore.Dep.Typing (Entry, HasKind (..), HasType, HasTypeM (..), LookupEntry (..), liftedResult)
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.CwF.Dependent (AsmSec, AsmSecEq, ConstFamEq, ConstFamReal)
import Data.Realizability.Assembly.Dependent (AsmMor, AsmMorEq, compAsmMor)
import Data.Realizability.Assembly.Modest.Dependent (
    ArrowPER (..),
    ChurchBoolBody,
    IntersectPER (..),
    PERDom,
    PERDomEq,
    PERDomReal,
    PolyIdBody,
    churchFalsePER,
    churchTruePER,
    polyIdPER,
 )
import Data.Realizability.SystemT.Dependent (recMhs (..), tToComb (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Realizability interpretation of the logical fragment]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module connects the Dependent Core logical sub-judgment
("DHCore.Dep.Logical.Typing", "DHCore.Dep.Logical.Subst") and its typed System T
compiler ("DHCore.Dep.Hilbert.SystemTCompile") to the realizability CwF of
modest assemblies over 'skIsCombinatoryAlgebra' ("DHCore.Dep.Realizability.CwF"):

  1. Open Layer-1 ('SystemTFragment') and Layer-2 ('SystemTExtFragment')
     derivations compile via 'compileOpen' to an open System T combinator
     @o :: TOpen@ with @HasTOpen (varModesToTTys modes) o (descToTTy desc)@ and
     a runtime adequacy proof 'RAdeq'.
  2. 'interpOpenMor' and 'interpOpenSec' lift @o@ to a tracked morphism
     @CtxEl (varModesToTTys modes) -> PERDom CombTerm (TTyPER (descToTTy desc))@
     and a tracked CwF section over 'skIsCombinatoryAlgebra'.
  3. When @g = []@, 'ModesForCtx' forces @modes = []@, so 'closeTO o' recovers
     the exact 'CompiledSysT' and 'CompiledRealizer' of 'logicalRealizes'
     ('logicalOpenToRealizer'), and 'openToCombClosed' proves propositional
     agreement between the open CwF semantics and the closed @{S, K}@ realizer
     ('logicalOpenClosedAgrees').
  4. Logical substitutions ('SubOk' and 'SubLogTerms') equipped with System T
     fragment witnesses ('LogicalSubFrag') compile to 'SubOpen' and interpret
     via 'interpSubMor' to tracked context morphisms satisfying the CwF
     substitution lemma ('logicalSubstSoundness').
  5. Level-1 System F polymorphism ('LTyTLamType') is interpreted in
     'IntersectPER' over 'skIsCombinatoryAlgebra', which is impredicative over
     all saturated PERs and instantiates directly at every System T type
     'TTyPER ty'.
-}

-- ---------------------------------------------------------------------------
-- Open logical derivations in the assembly CwF
-- ---------------------------------------------------------------------------

{- | Result of interpreting an open Dependent Core logical derivation into
the CwF of modest assemblies over 'skIsCombinatoryAlgebra'.
-}
type InterpretedLogicalOpen :: Sig -> List Entry -> Expr -> Ty -> Type
data InterpretedLogicalOpen sig g e ty where
    MkInterpretedLogicalOpen ::
        foreach (rt :: RoleTable) (modes :: List VarMode) (desc :: SysTTyDesc) (o :: TOpen) ->
        ModesForCtx g modes ->
        descToSkel desc :~: skel0 sig rt ty ->
        HasTOpen (varModesToTTys modes) o (descToTTy desc) ->
        AsmMor
            CombTerm
            CApp
            (CtxEl (varModesToTTys modes))
            (CtxElEq (varModesToTTys modes))
            (CtxElReal (varModesToTTys modes))
            (PERDom CombTerm (TTyPER (descToTTy desc)))
            (PERDomEq CombTerm (TTyPER (descToTTy desc)))
            (PERDomReal CombTerm (TTyPER (descToTTy desc)))
            (OpenTermGr (varModesToTTys modes) o (descToTTy desc)) ->
        AsmSec
            CombTerm
            CApp
            (CtxEl (varModesToTTys modes))
            (CtxElEq (varModesToTTys modes))
            (CtxElReal (varModesToTTys modes))
            (PERDom CombTerm (TTyPER (descToTTy desc)))
            (ConstFamEq (CtxEl (varModesToTTys modes)) (PERDom CombTerm (TTyPER (descToTTy desc))) (PERDomEq CombTerm (TTyPER (descToTTy desc))))
            (ConstFamReal CombTerm (CtxEl (varModesToTTys modes)) (PERDom CombTerm (TTyPER (descToTTy desc))) (PERDomReal CombTerm (TTyPER (descToTTy desc))))
            (OpenTermGr (varModesToTTys modes) o (descToTTy desc)) ->
        ( foreach (us :: List TTerm) (rs :: List RTerm) ->
          EnvOk modes us rs ->
          RAdeq desc (substTO us o) (closeR rs (eraseTerm e))
        ) ->
        InterpretedLogicalOpen sig g e ty

-- | Core open-context assembly interpretation shared by Layer 1 and Layer 2.
interpCoreOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (modes :: List VarMode) (desc :: SysTTyDesc) (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    ModesForCtx g modes ->
    descToSkel desc :~: skel0 sig rt ty ->
    SystemTFragmentCore allowFix sig rt tbl modes g e ty desc ->
    InterpretedLogicalOpen sig g e ty
interpCoreOpen _ rt modes desc _ e _ mfc skel core =
    case compileOpen modes e core of
        MkCompiledOpen o hO adO ->
            MkInterpretedLogicalOpen
                rt
                modes
                desc
                o
                mfc
                skel
                hO
                (interpOpenMor (varModesToTTys modes) o (descToTTy desc) hO)
                (interpOpenSec (varModesToTTys modes) o (descToTTy desc) hO)
                adO

-- | Interpret any open Layer-1 'LogicalHasType' derivation with a 'SystemTFragment' witness into the assembly CwF.
interpLogicalOpen ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig g L0 e ty ->
    SystemTFragment sig g e ty ->
    InterpretedLogicalOpen sig g e ty
interpLogicalOpen sig g e ty _ (MkSystemTFragment rt _ modes desc mfc _ _ _ _ skel core) =
    interpCoreOpen sig rt modes desc g e ty mfc skel core

-- | Interpret any open Layer-2 primitive-recursive 'HasType' derivation with a 'SystemTExtFragment' witness into the assembly CwF.
interpLogicalExtOpen ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    HasType sig g e ty ->
    SystemTExtFragment sig g e ty ->
    InterpretedLogicalOpen sig g e ty
interpLogicalExtOpen sig g e ty _ (MkSystemTExtFragment rt _ modes desc mfc _ _ _ _ skel core) =
    interpCoreOpen sig rt modes desc g e ty mfc skel core

-- ---------------------------------------------------------------------------
-- Closed case bridge to logicalRealizes and consistency
-- ---------------------------------------------------------------------------

{- | At the empty context @g = []@, the open assembly interpretation produces
the exact 'CompiledRealizer' of 'DHCore.Dep.Comb.Realizability.logicalRealizes'.
-}
logicalOpenToRealizer ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    InterpretedLogicalOpen sig [] e ty ->
    CompiledRealizer sig e ty
logicalOpenToRealizer _ _ _ (MkInterpretedLogicalOpen rt _ desc o MFCNil skel hO _ _ adO) =
    case substTOClosedEq hO of
        Refl ->
            compiledRealizes
                (MkCompiledSysT rt desc (closeTO o) skel (closeTOTyped hO) (adO [] [] EnvOkNil))

{- | Proof that the closed specialization of 'InterpretedLogicalOpen' yields
'CompiledRealizer' and agrees propositionally with the open @{S, K}@ CwF value.
-}
type ClosedOpenAgreement :: Sig -> Expr -> Ty -> Type
data ClosedOpenAgreement sig e ty where
    MkClosedOpenAgreement ::
        foreach (desc :: SysTTyDesc) (o :: TOpen) ->
        CompiledRealizer sig e ty ->
        openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) [] o
            :~: tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) (closeTO o) ->
        TTyPER
            (descToTTy desc)
            (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) (closeTO o))
            (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) (closeTO o)) ->
        ClosedOpenAgreement sig e ty

-- | Closed specialization agrees propositionally with both 'tToComb' and 'logicalRealizes'.
logicalOpenClosedAgrees ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    InterpretedLogicalOpen sig [] e ty ->
    ClosedOpenAgreement sig e ty
logicalOpenClosedAgrees sig e ty interp@(MkInterpretedLogicalOpen _ _ desc o MFCNil _ hO _ _ _) =
    MkClosedOpenAgreement
        desc
        o
        (logicalOpenToRealizer sig e ty interp)
        (openToCombClosed (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) o (descToTTy desc) hO)
        (interpClosedPER (closeTO o) (descToTTy desc) (closeTOTyped hO))

-- | No closed System T core derivation can inhabit an empty enumeration @TDEnum d Zero []@.
voidCoreInconsistent ::
    foreach (sig :: Sig) (rt :: RoleTable) (tbl :: SysTSigTable) (e :: Expr) (ty :: Ty) (d :: Nat) ->
    SystemTFragmentCore allowFix sig rt tbl [] [] e ty (TDEnum d Zero []) ->
    Void
voidCoreInconsistent _ _ _ e _ _ core =
    case compileOpen [] e core of
        MkCompiledOpen _ _ adO ->
            case adO [] [] EnvOkNil of
                MkEnumAdeq _ _ _ lk _ _ _ -> case lk of {}

-- | Realizability consistency: no closed Layer-1 logical System T derivation inhabits an empty enumeration @Void@.
logicalVoidInconsistent ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) (d :: Nat) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    (foreach (rt :: RoleTable) (desc :: SysTTyDesc) -> descToSkel desc :~: skel0 sig rt ty -> desc :~: TDEnum d Zero []) ->
    Void
logicalVoidInconsistent sig e ty d _ (MkSystemTFragment rt tbl _ desc MFCNil _ _ _ _ skel core) isVoid =
    case isVoid rt desc skel of
        Refl -> voidCoreInconsistent sig rt tbl e ty d core

-- ---------------------------------------------------------------------------
-- Logical substitutions (SubOk / SubLogTerms) in the assembly CwF
-- ---------------------------------------------------------------------------

{- | System T fragment witnesses aligned with a Dependent Core substitution
list @sl :: SubList@ from context @g@ (modes @modes@) into target context
@gt@ (modes @modesT@).
-}
type LogicalSubFrag :: Bool -> Sig -> RoleTable -> SysTSigTable -> List VarMode -> List Entry -> SubList -> List VarMode -> List Entry -> Type
data LogicalSubFrag allowFix sig rt tbl modesT gt sl modes g where
    LSFNil :: LogicalSubFrag allowFix sig rt tbl modesT gt SLNil [] []
    LSFConsNormal ::
        foreach (e0 :: Expr) (ty0 :: Ty) (desc :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modesT gt e0 ty0 desc ->
        LogicalSubFrag allowFix sig rt tbl modesT gt rest modes g ->
        LogicalSubFrag allowFix sig rt tbl modesT gt (SLCons k0 e0 rest) (VMNormal desc : modes) (en : g)
    LSFConsIrrel ::
        LogicalSubFrag allowFix sig rt tbl modesT gt rest modes g ->
        LogicalSubFrag allowFix sig rt tbl modesT gt (SLCons k0 e0 rest) (VMIrrel : modes) (en : g)

-- | Compiled and assembly-interpreted logical substitution from @modes@ to @modesT@.
type CompiledLogicalSub :: List VarMode -> List VarMode -> Type
data CompiledLogicalSub modesT modes where
    MkCompiledLogicalSub ::
        foreach (os :: List TOpen) ->
        SubOpen (varModesToTTys modesT) os (varModesToTTys modes) ->
        AsmMor
            CombTerm
            CApp
            (CtxEl (varModesToTTys modesT))
            (CtxElEq (varModesToTTys modesT))
            (CtxElReal (varModesToTTys modesT))
            (CtxEl (varModesToTTys modes))
            (CtxElEq (varModesToTTys modes))
            (CtxElReal (varModesToTTys modes))
            (SubOpenGr (varModesToTTys modesT) os (varModesToTTys modes)) ->
        CompiledLogicalSub modesT modes

-- | Compile a 'LogicalSubFrag' to a typed open System T substitution 'SubOpen'.
compileSubFragOpen ::
    foreach (modesT :: List VarMode) (modes :: List VarMode) ->
    LogicalSubFrag allowFix sig rt tbl modesT gt sl modes g ->
    CompiledLogicalSub modesT modes
compileSubFragOpen modesT [] LSFNil =
    MkCompiledLogicalSub [] SubOpenNil (interpSubMor (varModesToTTys modesT) [] [] SubOpenNil)
compileSubFragOpen modesT (VMNormal desc0 : modes) (LSFConsNormal e0 _ _ core rest) =
    case compileOpen modesT e0 core of
        MkCompiledOpen o0 h0 _ ->
            case compileSubFragOpen modesT modes rest of
                MkCompiledLogicalSub os subRest _ ->
                    let sub' = SubOpenCons h0 subRest
                     in MkCompiledLogicalSub
                            (o0 : os)
                            sub'
                            (interpSubMor (varModesToTTys modesT) (o0 : os) (varModesToTTys (VMNormal desc0 : modes)) sub')
compileSubFragOpen modesT (VMIrrel : modes) (LSFConsIrrel rest) =
    case compileSubFragOpen modesT modes rest of
        MkCompiledLogicalSub os subRest _ ->
            let sub' = SubOpenCons HTOZ subRest
             in MkCompiledLogicalSub
                    (TOZ : os)
                    sub'
                    (interpSubMor (varModesToTTys modesT) (TOZ : os) (varModesToTTys (VMIrrel : modes)) sub')
compileSubFragOpen _ (VMForbidden : _) frag = case frag of {}
compileSubFragOpen _ (VMRecResult _ : _) frag = case frag of {}

-- | Interpret a typed logical substitution ('SubOk' + 'SubLogTerms' + 'LogicalSubFrag') as a tracked context morphism.
interpLogicalSub ::
    foreach (modesT :: List VarMode) (modes :: List VarMode) ->
    SubOk sig gt sl g ->
    SubLogTerms sig gt sl g ->
    LogicalSubFrag allowFix sig rt tbl modesT gt sl modes g ->
    CompiledLogicalSub modesT modes
interpLogicalSub modesT modes _ _ frag = compileSubFragOpen modesT modes frag

-- | Soundness witness for composing an interpreted logical substitution with an open term interpretation.
type LogicalSubstResult :: List VarMode -> List VarMode -> List TOpen -> TOpen -> SysTTyDesc -> Type
data LogicalSubstResult modesT modes os o desc where
    MkLogicalSubstResult ::
        HasTOpen (varModesToTTys modesT) (substOpen os o) (descToTTy desc) ->
        AsmMor
            CombTerm
            CApp
            (CtxEl (varModesToTTys modesT))
            (CtxElEq (varModesToTTys modesT))
            (CtxElReal (varModesToTTys modesT))
            (PERDom CombTerm (TTyPER (descToTTy desc)))
            (PERDomEq CombTerm (TTyPER (descToTTy desc)))
            (PERDomReal CombTerm (TTyPER (descToTTy desc)))
            (CompRel (SubOpenGr (varModesToTTys modesT) os (varModesToTTys modes)) (OpenTermGr (varModesToTTys modes) o (descToTTy desc))) ->
        AsmMor
            CombTerm
            CApp
            (CtxEl (varModesToTTys modesT))
            (CtxElEq (varModesToTTys modesT))
            (CtxElReal (varModesToTTys modesT))
            (PERDom CombTerm (TTyPER (descToTTy desc)))
            (PERDomEq CombTerm (TTyPER (descToTTy desc)))
            (PERDomReal CombTerm (TTyPER (descToTTy desc)))
            (OpenTermGr (varModesToTTys modesT) (substOpen os o) (descToTTy desc)) ->
        AsmMorEq
            (CtxEl (varModesToTTys modesT))
            (PERDom CombTerm (TTyPER (descToTTy desc)))
            (PERDomEq CombTerm (TTyPER (descToTTy desc)))
            (CompRel (SubOpenGr (varModesToTTys modesT) os (varModesToTTys modes)) (OpenTermGr (varModesToTTys modes) o (descToTTy desc)))
            (OpenTermGr (varModesToTTys modesT) (substOpen os o) (descToTTy desc)) ->
        AsmSecEq
            (CtxEl (varModesToTTys modesT))
            (PERDom CombTerm (TTyPER (descToTTy desc)))
            (ConstFamEq (CtxEl (varModesToTTys modesT)) (PERDom CombTerm (TTyPER (descToTTy desc))) (PERDomEq CombTerm (TTyPER (descToTTy desc))))
            (CompRel (SubOpenGr (varModesToTTys modesT) os (varModesToTTys modes)) (OpenTermGr (varModesToTTys modes) o (descToTTy desc)))
            (OpenTermGr (varModesToTTys modesT) (substOpen os o) (descToTTy desc)) ->
        LogicalSubstResult modesT modes os o desc

-- | CwF substitution soundness linking logical substitution morphisms with open logical term morphisms.
logicalSubstSoundness ::
    foreach (modesT :: List VarMode) (modes :: List VarMode) (os :: List TOpen) (o :: TOpen) (desc :: SysTTyDesc) ->
    SubOpen (varModesToTTys modesT) os (varModesToTTys modes) ->
    HasTOpen (varModesToTTys modes) o (descToTTy desc) ->
    LogicalSubstResult modesT modes os o desc
logicalSubstSoundness modesT modes os o desc subO hO =
    let subMor = interpSubMor (varModesToTTys modesT) os (varModesToTTys modes) subO
        termMor = interpOpenMor (varModesToTTys modes) o (descToTTy desc) hO
        compMor = compAsmMor (CComb CK) (CComb CS) skIsCombinatoryAlgebra (ttyAssembly (descToTTy desc)) subMor termMor
        hSub = substOpenTyped (varModesToTTys modesT) os (varModesToTTys modes) o (descToTTy desc) subO hO
        subTermMor = interpOpenMor (varModesToTTys modesT) (substOpen os o) (descToTTy desc) hSub
     in MkLogicalSubstResult
            hSub
            compMor
            subTermMor
            (interpSubstLemma (varModesToTTys modesT) os (varModesToTTys modes) o (descToTTy desc) hO)
            (interpSubstSecLemma (varModesToTTys modesT) os (varModesToTTys modes) o (descToTTy desc) hO)

-- ---------------------------------------------------------------------------
-- Level-1 System F polymorphism in IntersectPER over {S, K}
-- ---------------------------------------------------------------------------

-- | Level-1 polymorphic identity expression @/\(a :: Type). \(x :: a). x@.
type PolyIdExpr = ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))

-- | Level-1 polymorphic identity type @forall (a :: Type). a -> a@.
type PolyIdTy =
    TAll
        ModeP
        (TTm (EMatch Unmatchable))
        KType
        (S.TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar Zero) (TVar Zero))

-- | Logical Level-1 derivation of polymorphic identity in any signature and context.
polyIdLogical :: LogicalHasType sig g L1 PolyIdExpr PolyIdTy
polyIdLogical =
    LTyTLamType
        (LK0To1 (LKArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (LKVarT EHere) (LKVarT EHere)))
        ( LTyLam
            KMultMany
            (LKVarT EHere)
            (LTyVar EHere (LLiftedResult (LK0To1 (LKVarT (EThere EHere)))))
            (FreshTyFlag Zero (TVar (Succ Zero)) Refl)
            (LLiftedResultH (LK0To1 (LKVarT EHere)))
        )

-- | The @{S, K}@ identity @S K K@ realizes 'PolyIdTy' in the impredicative PER intersection 'IntersectPER'.
polyIdRealizesPER ::
    IntersectPER
        CombTerm
        SKEq
        (PolyIdBody CombTerm CApp)
        (CApp (CApp (CComb CS) (CComb CK)) (CComb CK))
        (CApp (CApp (CComb CS) (CComb CK)) (CComb CK))
polyIdRealizesPER = polyIdPER (CComb CK) skIsCombinatoryAlgebra

-- | Instantiating 'polyIdRealizesPER' at any System T type @ty@ yields @TTyPER (TArr ty ty) (S K K) (S K K)@.
polyIdInstantiatedAtTTy ::
    foreach (ty :: TTy) ->
    TTyPER
        (TArr ty ty)
        (CApp (CApp (CComb CS) (CComb CK)) (CComb CK))
        (CApp (CApp (CComb CS) (CComb CK)) (CComb CK))
polyIdInstantiatedAtTTy ty =
    case polyIdRealizesPER of
        MkIntersectPER inst -> arrowPERToTTyArr (inst (ttyIsPER ty))

-- | Level-1 Church boolean type @forall (a :: Type). a -> a -> a@.
type ChurchBoolTy =
    TAll
        ModeP
        (TTm (EMatch Unmatchable))
        KType
        ( S.TArr
            ModeP
            (TTm (EMatch Unmatchable))
            TMultMany
            TypeHeadLifted
            TypeHeadLifted
            (TVar Zero)
            (S.TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar Zero) (TVar Zero))
        )

-- | Level-1 Church true expression @/\(a :: Type). \(x :: a). \(y :: a). x@.
type ChurchTrueExpr =
    ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar (Succ Zero))))

-- | Level-1 Church false expression @/\(a :: Type). \(x :: a). \(y :: a). y@.
type ChurchFalseExpr =
    ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero)))

-- | Logical Level-1 derivation of Church true in any signature and context.
churchTrueLogical :: LogicalHasType sig g L1 ChurchTrueExpr ChurchBoolTy
churchTrueLogical =
    LTyTLamType
        ( LK0To1
            ( LKArr
                (KTm TyMatch (liftedResult KMatchability) Refl)
                KMultMany
                (LKVarT EHere)
                (LKArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (LKVarT EHere) (LKVarT EHere))
            )
        )
        ( LTyLam
            KMultMany
            (LKVarT EHere)
            ( LTyLam
                KMultMany
                (LKVarT (EThere EHere))
                (LTyVar (EThere EHere) (LLiftedResult (LK0To1 (LKVarT (EThere (EThere EHere))))))
                (FreshTyFlag Zero (TVar (Succ (Succ Zero))) Refl)
                (LLiftedResultH (LK0To1 (LKVarT (EThere EHere))))
            )
            ( FreshTyFlag
                Zero
                (S.TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar (Succ Zero)) (TVar (Succ Zero)))
                Refl
            )
            (LLiftedResultH (LK0To1 (LKArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (LKVarT EHere) (LKVarT EHere))))
        )

-- | Logical Level-1 derivation of Church false in any signature and context.
churchFalseLogical :: LogicalHasType sig g L1 ChurchFalseExpr ChurchBoolTy
churchFalseLogical =
    LTyTLamType
        ( LK0To1
            ( LKArr
                (KTm TyMatch (liftedResult KMatchability) Refl)
                KMultMany
                (LKVarT EHere)
                (LKArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (LKVarT EHere) (LKVarT EHere))
            )
        )
        ( LTyLam
            KMultMany
            (LKVarT EHere)
            ( LTyLam
                KMultMany
                (LKVarT (EThere EHere))
                (LTyVar EHere (LLiftedResult (LK0To1 (LKVarT (EThere (EThere EHere))))))
                (FreshTyFlag Zero (TVar (Succ (Succ Zero))) Refl)
                (LLiftedResultH (LK0To1 (LKVarT (EThere EHere))))
            )
            ( FreshTyFlag
                Zero
                (S.TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar (Succ Zero)) (TVar (Succ Zero)))
                Refl
            )
            (LLiftedResultH (LK0To1 (LKArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (LKVarT EHere) (LKVarT EHere))))
        )

-- | @K@ realizes Church true in 'IntersectPER' over 'skIsCombinatoryAlgebra'.
churchTrueRealizesPER ::
    IntersectPER CombTerm SKEq (ChurchBoolBody CombTerm CApp) (CComb CK) (CComb CK)
churchTrueRealizesPER = churchTruePER skIsCombinatoryAlgebra

-- | @K (S K K)@ realizes Church false in 'IntersectPER' over 'skIsCombinatoryAlgebra'.
churchFalseRealizesPER ::
    IntersectPER
        CombTerm
        SKEq
        (ChurchBoolBody CombTerm CApp)
        (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
        (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
churchFalseRealizesPER = churchFalsePER (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Instantiating any Church boolean realizer in 'IntersectPER' at a System T type @ty@ yields @TTyPER (TArr ty (TArr ty ty))@.
churchBoolInstantiatedAtTTy ::
    foreach (ty :: TTy) (r :: CombTerm) ->
    IntersectPER CombTerm SKEq (ChurchBoolBody CombTerm CApp) r r ->
    TTyPER (TArr ty (TArr ty ty)) r r
churchBoolInstantiatedAtTTy ty _ (MkIntersectPER inst) =
    case inst (ttyIsPER ty) of
        MkArrowPER f ->
            arrowPERToTTyArr
                (MkArrowPER (\u1 u2 pu -> arrowPERToTTyArr (f u1 u2 pu)))
