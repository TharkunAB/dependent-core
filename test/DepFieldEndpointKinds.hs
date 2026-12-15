{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Endpoint projections for a mixed constructor telescope.
module DepFieldEndpointKinds (fieldEndpointTests) where

import DHCore.Dep.Check
import DHCore.Dep.Check.EndpointKinds
import DHCore.Dep.Check.FieldKinds (repProjection)
import DHCore.Dep.Context (rcoEnds)
import DHCore.Dep.Ends (conPushTy (..), kpushParams (..))
import DHCore.Dep.Force (kindSize)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import GHC.List (List)
import GHC.Tuple (Tuple2)

fieldEndpointTests :: List (Tuple2 String Bool)
fieldEndpointTests =
    let n1 = Succ Zero
        n2 = Succ n1
        n3 = Succ n2
        f = Succ (Succ n2)
        i = Succ (Succ f)
        higher = MkDecl [] [MkCon [SEx (KFun matchableTy kType kType), SField TMultMany (TApp (TVar Zero) TMatchability)]]
        prim = MkDecl [] [MkCon [SEx (kPrim PInt), SField TMultMany (TApp (TCon i) (TVar Zero))]]
        flagFields = [SEx (kVal TMatchability), SField TMultMany TMatchability, SField TMultMany (tArrLifted ModeP (TVar Zero) TMultMany TMatchability TMatchability), SEq kType kType (MkEqn (tArrLifted ModeP (TVar n2) TMultMany TMatchability TMatchability) (tArrLifted ModeP (TVar n2) TMultMany TMatchability TMatchability))]
        param = TVar n2
        dependentField = tArrLifted ModeP (TVar Zero) TMultMany param param
        equationType = tArrLifted ModeP (TVar n2) TMultMany (TVar n3) (TVar n3)
        slots = [SEx (kVal TMatchability), SField TMultMany TMatchability, SField TMultMany dependentField, SEq kType kType (MkEqn equationType equationType)]
        coBindSlots = [SField TMultMany (TVar Zero), SEq kType kType (MkEqn (TVar n1) TMatchability), SField TMultMany (tArrLifted ModeP (TTm (ECast (EVar n1) (CoVar Zero))) TMultMany TMatchability TMatchability)]
     in run
            [MkDecl [kType] [MkCon slots], MkDecl [kType] [], MkDecl [kType, kType, kType] [], MkDecl [kType] [MkCon [SField TMultMany (TVar Zero)]], higher, prim, MkDecl [kPrim PInt] [], MkDecl [kVal TMatchability] [MkCon flagFields], MkDecl [kType] [MkCon coBindSlots]]
            slots
            flagFields
            coBindSlots

run :: foreach (sig :: Sig) -> List Slot -> List Slot -> List Slot -> List (Tuple2 String Bool)
run sig slots flagFields coBindSlots = case wfSig sig of
    Nothing -> [("mixed field schema is well formed", False)]
    Just ws ->
        let roles = checkRolesOf sig ws
            one = Succ Zero
            two = Succ one
            three = Succ two
            t = TVar Zero
            ctx = [EType kType]
            src = CoCon Zero [CoRefl t]
            rsrc = RCoSub src
            field = tArrLifted ModeP unmatchableTy TMultMany t t
            eqt = tArrLifted ModeP matchableTy TMultMany t t
            xs = [matchableTy]
            es = [EMatch Unmatchable, ELam ModeP TMultMany t (EVar Zero)]
            ds = [RANom (CoRefl eqt)]
            k0 = kpushParams [kType] src (CoRefl (substParams [] (conPushTy [kType] slots))) Zero
            kEx = CoKindDom (KCoAllDom (RCoSub k0))
            k1 = CoInst k0 (CoGRefl matchableTy kEx)
            kRet = CoPiDom k1
            k2 = CoInstR k1 (CoGRefl (TTm (EMatch Unmatchable)) kRet)
            kFld = CoPiDom k2
            k3 = CoInstR k2 (CoGRefl (TTm (ELam ModeP TMultMany t (EVar Zero))) kFld)
            kEqL = CoCoArrL (RCoSub k3)
            nrep i = nominal sig ws roles ctx (CoFieldR Zero i xs ds es rsrc)
            rep i = repr sig ws roles ctx (RCoField Zero i xs ds es rsrc)
            full = TAll ModeP unmatchableTy kType TMatchability
            arg = CoAppR (CoApp (CoRefl (TCon one)) (CoRefl full))
            malformed = TApp TMatchability TMatchability
            wrapped = CoTrans (CoCon two [arg, CoRefl malformed]) (CoSym (CoCon two [arg, CoRefl malformed]))
            -- A curried datatype can be projected before its last parameter is applied.
            partial = CoRefl (TApp (TApp (TCon two) t) TMatchability)
            target = TApp (TCon one) TMatchability
            local = [ETerm TMatchability, ECoer TMatchability target]
            varied = CoApp (CoRefl (TCon three)) (CoVar one)
            simple = CoPiDom (kpushParams [kType] varied (CoRefl (substParams [] (conPushTy [kType] [SField TMultMany (TVar Zero)]))) Zero)
            simpleR = RCoField Zero Zero [] [] [EVar Zero] (RCoSub varied)
            nextRetN = tArrLifted ModeP (TTm (ECast (EMatch Unmatchable) kRet)) TMultMany t t
            nextExN = tArrLifted ModeP (TTm (ECast (EMatch Matchable) kEx)) TMultMany t t
            nextRetR = tArrLifted ModeP (TTm (ECastR (EMatch Unmatchable) (RCoField Zero one xs ds es rsrc))) TMultMany t t
            nextExR = tArrLifted ModeP (TTm (ECast (EMatch Matchable) (CoFieldR Zero Zero xs ds es rsrc))) TMultMany t t
            four = Succ three
            five = Succ four
            six = Succ five
            seven = Succ six
            eight = Succ seven
            coBindSrc = CoCon eight [CoRefl TMatchability]
            coBindRSrc = RCoSub coBindSrc
            coBindKs = [RANom (CoRefl TMatchability)]
            coBindFieldL = tArrLifted ModeP (TTm (ECast (EMatch Unmatchable) (CoRefl TMatchability))) TMultMany TMatchability TMatchability
            coBindEs = [EMatch Unmatchable, EFix coBindFieldL (EVar Zero)]
            cb0 = kpushParams [kType] coBindSrc (CoRefl (substParams [] (conPushTy [kType] coBindSlots))) Zero
            cbRet = CoPiDom cb0
            cb1 = CoInstR cb0 (CoGRefl (TTm (EMatch Unmatchable)) cbRet)
            cbEqL = CoCoArrL (RCoSub cb1)
            cbEqR = CoCoArrR (RCoSub cb1)
            cbEq' = CoTrans (CoSym cbEqL) (CoTrans (CoRefl TMatchability) cbEqR)
            cb2 = CoCoInst cb1 (CoRefl TMatchability) cbEq'
            cbFld = CoPiDom cb2
            coBindProjRN n = CoFieldR Zero n [] coBindKs coBindEs coBindRSrc
            coBindProjRR n = RCoField Zero n [] coBindKs coBindEs coBindRSrc
            coBindFieldRN =
                tArrLifted
                    ModeP
                    ( TTm
                        ( ECast
                            (ECast (EMatch Unmatchable) cbRet)
                            cbEq'
                        )
                    )
                    TMultMany
                    TMatchability
                    TMatchability
            coBindFieldRR =
                tArrLifted
                    ModeP
                    ( TTm
                        ( ECast
                            (ECastR (EMatch Unmatchable) (coBindProjRR Zero))
                            (CoTrans (CoSym (coBindProjRN one)) (CoTrans (CoRefl TMatchability) (coBindProjRN two)))
                        )
                    )
                    TMultMany
                    TMatchability
                    TMatchability
            h = TCon one
            hSrc = RCoRefl (TCon four)
            hType = TApp h TMatchability
            hEs = [EFix hType (EVar Zero)]
            hArg = TCast h (KCoAllDom (RCoSub (CoFieldR Zero Zero [h] [] hEs hSrc)))
            hProjection = RCoField Zero one [h] [] hEs hSrc
            lit = ELit (LInt (Nonnegative (B2 BZero)))
            pArg = TTm lit
            pSrc = RCoRefl (TCon five)
            pTy = TApp (TCon six) pArg
            pEs = [EFix pTy (EVar Zero)]
            pCast = TTm (ECast lit (CoFieldR Zero Zero [pArg] [] pEs pSrc))
            pProjection = RCoField Zero one [pArg] [] pEs pSrc
            redex = EApp (ELam ModeP TMultMany TMatchability (EMatch Matchable)) (EMatch Unmatchable)
            change = CoSym (CoStep redex (EMatch Matchable))
            args = [EMatch Unmatchable, ELam ModeP TMultMany TMatchability (EVar Zero)]
            eqs = [RANom (CoRefl (tArrLifted ModeP matchableTy TMultMany TMatchability TMatchability))]
            parent = CoCon (Succ six) [change]
            repParent = RCoSub parent
            p0 = kpushParams [kVal TMatchability] parent (CoRefl (substParams [] (conPushTy [kVal TMatchability] flagFields))) Zero
            pEx = CoKindDom (KCoAllDom (RCoSub p0))
            p1 = CoInst p0 (CoGRefl matchableTy pEx)
            pRet = CoPiDom p1
            p2 = CoInstR p1 (CoGRefl (TTm (EMatch Unmatchable)) pRet)
            pFld = CoPiDom p2
            fldNom i = CoFieldR Zero i xs eqs args repParent
            fldRep i = RCoField Zero i xs eqs args repParent
            liftBox c = CoApp (CoRefl (TCon one)) c
            boxedField c slot = case coSynth sig roles [] (liftBox c) of
                Just (CoSynth _ z _) -> z == TApp (TCon one) (tArrLifted ModeP (TTm slot) TMultMany TMatchability TMatchability)
                _ -> False
            m = Just (TMatchability, kType)
            same x = Just (x, x)
         in [ ("open mixed telescope kinds its retained-dependent source field via build_kpush_co", fmap fst (nominal sig ws roles ctx kFld) == Just (Just (field, kType)))
            , ("representational field projection kinds the same open retained-dependent source", fmap fst (rep two) == Just (Just (field, kType)))
            , ("the nominal field of an existential kind is available at both ends", nrep Zero == same m)
            , ("source equation over an earlier existential recovers its kind", fmap fst (nrep three) == Just (Just (eqt, kType)))
            , ("both sides of a retained field before any dependency have kind Type", rep one == same m)
            , ("build_kpush_co specializes a field scheme to different checked left and right parameters", nominal sig ws roles local simple == Just (m, Just (target, kType)))
            , ("a representational field specializes to the changed parameter", repr sig ws roles local simpleR == Just (m, Just (target, kType)))
            , ("build_kpush_co applies the exact cast of an earlier retained argument", nominal sig ws roles ctx kFld == Just (Just (field, kType), Just (nextRetN, kType)))
            , ("build_kpush_co applies the exact cast of an earlier existential in an equation", nominal sig ws roles ctx kEqL == Just (Just (eqt, kType), Just (nextExN, kType)))
            , ("a representational field types the exact pushed retained value", rep two == Just (Just (field, kType), Just (nextRetR, kType)))
            , ("a nominal equation types an earlier pushed existential under a representational parent", nrep three == Just (Just (eqt, kType), Just (nextExR, kType)))
            , ("a higher-kinded witness uses the symmetric projected kind coercion", repr sig ws roles [] hProjection == Just (Just (hType, kType), Just (TApp hArg TMatchability, kType)))
            , ("a primitive-index witness uses a representation-checked nominal cast", repr sig ws roles [] pProjection == Just (Just (pTy, kType), Just (TApp (TCon six) pCast, kType)))
            , ("finite build_kpush_co demand recovers a CoStep source and pushes the retained argument", boxedField pFld (ECast (EMatch Unmatchable) pRet))
            , ("finite nominal projection of a representational field pushes the existential under CoStep", boxedField (fldNom three) (ECast (EMatch Matchable) (fldNom Zero)))
            , ("finite representational field demand checks the changed constructor parameter", fieldCasted sig (fldRep two) (tArrLifted ModeP (TTm (ECastR (EMatch Unmatchable) (fldRep one))) TMultMany TMatchability TMatchability))
            , ("equal datatype endpoints reuse the right evidence to kind the changed retained argument", reuseRight sig ws roles ctx (RCoField Zero two xs ds es rsrc) nextRetR)
            , ("ill-kinded field projection is rejected by rcoSynth and excluded by SlotsField kinding", malformedField)
            , ("a partial data spine yields the requested argument kind", nominal sig ws roles ctx (CoNth one partial) == same m)
            , ("Nth of a constructor coercion with an ill-kinded sibling is rejected through symmetry and transitivity", nominal sig ws roles [] (CoNth Zero wrapped) == Nothing)
            , ("Nth of a promoted constructor coercion with an ill-kinded sibling is rejected", nominal sig ws roles [] (CoNth Zero (CoPro Zero Zero [] [arg, CoRefl malformed])) == Nothing)
            , ("build_kpush_co past SEq pushes the bound coercion in its right endpoint kind", nomFieldCasted sig coBindFieldL cbFld coBindFieldRN)
            , ("representational field past SEq pushes the bound coercion in its right endpoint kind", repr sig ws roles [] (coBindProjRR three) == Just (Just (coBindFieldL, kType), Just (coBindFieldRR, kType)))
            ]

type Results = Maybe (Tuple2 (Maybe (Tuple2 Ty Kind)) (Maybe (Tuple2 Ty Kind)))

nominal :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig -> foreach (g :: List Entry) (c :: Co) -> Results
nominal sig ws cr g c = case (validatedContext sig cr g, coSynth sig cr g c) of
    (Just wg, Just (CoSynth a b d)) -> Just (pair a (nominalEnd sig lookupEntry (Just ws) g wg c d LeftEnd), pair b (nominalEnd sig lookupEntry (Just ws) g wg c d RightEnd))
    _ -> Nothing

repr :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig -> foreach (g :: List Entry) (c :: RCo) -> Results
repr sig ws cr g c = case (validatedContext sig cr g, rcoSynth sig cr g c) of
    (Just wg, Just (RCoSynth a b d)) -> Just (pair a (repEnd sig lookupEntry (Just ws) g wg c d LeftEnd), pair b (repEnd sig lookupEntry (Just ws) g wg c d RightEnd))
    _ -> Nothing

pair :: Ty -> Maybe (SynthKind sig g t) -> Maybe (Tuple2 Ty Kind)
pair t (Just (SynthKind k d)) | kindSize d > 0 = Just (t, k)
pair _ _ = Nothing

-- | Constructor fields require a well-kinded type in 'SlotsField', excluding ill-kinded raw field projections.
malformedField :: Bool
malformedField =
    let sig = [MkDecl [kType] [MkCon [SField TMultMany (TVar Zero)]]]
        g = [ETerm (TApp TMatchability TMatchability), ECoerR (TApp (TCon Zero) (TApp TMatchability TMatchability)) (TApp (TCon Zero) (TApp TMatchability TMatchability))]
     in case rcoSynth sig NoRoles g (RCoField Zero Zero [] [] [EVar Zero] (RCoVar (Succ Zero))) of
            Nothing -> True
            Just _ -> False

illFieldSlots ::
    SlotsOk
        sig
        g
        [SField TMultMany (TVar Zero)]
        []
        []
        [e]
        [ArgTy (TApp TMatchability TMatchability)] ->
    Void
illFieldSlots (SlotsField hk _ _) = illKind hk

illKind :: HasKind sig g (TApp TMatchability TMatchability) k -> Void
illKind (KApp headKind _ _) = case headKind of {}

-- | A reflexive parent needs one kinding derivation even when the push changes a term.
reuseRight :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig -> foreach (g :: List Entry) (c :: RCo) (want :: Ty) -> Bool
reuseRight sig ws cr g (RCoField j k xs kos es operand) want = case (validatedContext sig cr g, rcoSynth sig cr g (RCoField j k xs kos es operand)) of
    (Just wg, Just (RCoSynth _ actual (RCField d le re ld lc sl1 sl2 sa ok _ _))) -> case rcoEnds sig g operand d of
        Is2 src dst -> case rightField
            sig
            g
            src
            dst
            xs
            kos
            es
            actual
            ws
            le
            re
            ld
            lc
            sa
            ok
            Nothing
            (repEnd sig lookupEntry (Just ws) g wg operand d RightEnd)
            (\(Is slots) (Is as) (Is bs) -> repProjection slots j operand as bs xs kos es d le re ld lc sl1 sl2 ok) of
            Just (SynthKind hkKind hk) | hkKind == kType -> actual == want && kindSize hk > 0
            _ -> False
    _ -> False
reuseRight _ _ _ _ _ _ = False

fieldCasted :: foreach (sig :: Sig) (c :: RCo) -> Ty -> Bool
fieldCasted sig c want = case checkClosed sig (ECastR (ELam ModeP TMultMany TMatchability (EVar Zero)) c) of
    Just (Checked _ z _) -> z == want
    _ -> False

nomFieldCasted :: foreach (sig :: Sig) (src :: Ty) (c :: Co) -> Ty -> Bool
nomFieldCasted sig src c want = case checkClosed sig (ECast (EFix src (EVar Zero)) c) of
    Just (Checked _ z _) -> z == want
    _ -> False
